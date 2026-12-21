use crate::ast::{
    BinaryOp, ByRef, CtorPrintStyle, Dt, Expr, ExprX, FieldOpr, Function, LogicalOp, Mode, Path,
    Pattern, PatternX, Place, PlaceX, StmtX, Typ, TypX, UnaryOp, UnaryOpr, VarAt, VarIdent,
    VariantCheck,
};
use crate::ast_util::undecorate_typ;
use crate::frame_inference::mod_tree::{ModNode, WriteWitness, normalize_referent_path};
use crate::frame_inference::types::{FieldStep, TypeClassifier};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashMap, HashSet};

/// Canonical key for a frame fact:
/// `(formal parameter index, path to &mut slot within parameter, path within referent)`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FrameKey {
    pub param_idx: usize,
    pub slot_path: Vec<FieldStep>,
    pub referent_path: Vec<FieldStep>,
}

impl FrameKey {
    /// Returns true if `self` covers `other` (same parameter & slot, and `self.referent_path`
    /// is a prefix of `other.referent_path`).
    pub fn covers(&self, other: &FrameKey) -> bool {
        self.param_idx == other.param_idx
            && self.slot_path == other.slot_path
            && self.referent_path.len() <= other.referent_path.len()
            && self.referent_path.iter().zip(other.referent_path.iter()).all(|(a, b)| a == b)
    }

    /// Render this frame key as a Verus specification expression using `param_spelling`.
    ///
    /// Examples:
    /// - empty slot_path, empty referent_path: `*final(c) == *old(c)`
    /// - empty slot_path, `[.stats, .limit]`: `final(c).stats.limit == old(c).stats.limit`
    /// - `[.pair, .0]`, `[.limit]`: `final(h.pair.0).limit == old(h.pair.0).limit`
    /// - `[.0]`, empty referent_path: `*final(pair.0) == *old(pair.0)`
    pub fn render_clause(&self, param_spelling: &str) -> String {
        let mut slot_expr = param_spelling.to_string();
        for step in &self.slot_path {
            slot_expr.push('.');
            slot_expr.push_str(&step.field_display());
        }

        if self.referent_path.is_empty() {
            format!("*final({}) == *old({})", slot_expr, slot_expr)
        } else {
            let mut ref_suffix = String::new();
            for step in &self.referent_path {
                ref_suffix.push('.');
                ref_suffix.push_str(&step.field_display());
            }
            format!("final({}){} == old({}){}", slot_expr, ref_suffix, slot_expr, ref_suffix)
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TimePoint {
    Old,
    Final,
}

#[derive(Clone, Debug)]
struct SlotBinding {
    param_idx: usize,
    prefix: Vec<FieldStep>,
    /// True for spec-mode `let` bindings synthesized by Verus from destructured parameter patterns
    /// (where Verus forbids `old(a)` and represents the pre-state as bare `a.field` / `*a`).
    is_destructured: bool,
}

/// Extract all recognized unconditional frame facts from `func.x.ensure.0` (ordinary ensures).
pub fn extract_contract_frames(
    func: &Function,
    classifier: &TypeClassifier<'_>,
) -> Vec<FrameKey> {
    let mut slot_bindings: HashMap<VarIdent, SlotBinding> = HashMap::new();
    for (idx, param) in func.x.params.iter().enumerate() {
        slot_bindings.insert(
            param.x.name.clone(),
            SlotBinding { param_idx: idx, prefix: vec![], is_destructured: false },
        );
    }

    let mut out: BTreeSet<FrameKey> = BTreeSet::new();
    for ensure_expr in func.x.ensure.0.iter() {
        collect_frames_from_expr(ensure_expr, func, &slot_bindings, classifier, &mut out);
    }
    out.into_iter().collect()
}

fn bind_destructure_pattern(
    pat: &Pattern,
    param_idx: usize,
    prefix: &mut Vec<FieldStep>,
    classifier: &TypeClassifier<'_>,
    out: &mut HashMap<VarIdent, SlotBinding>,
) {
    match &pat.x {
        PatternX::Wildcard => {}
        PatternX::Var(binding) => {
            if matches!(binding.by_ref, ByRef::No) {
                out.insert(
                    binding.name.clone(),
                    SlotBinding { param_idx, prefix: prefix.clone(), is_destructured: true },
                );
            }
        }
        PatternX::Constructor(dt, variant, binders) => {
            // Only traverse single-variant structs and tuples (no enums/unions).
            let is_single_variant = match dt {
                Dt::Tuple(_) => true,
                Dt::Path(p) => classifier
                    .datatypes()
                    .get(p)
                    .map(|d| d.x.variants.len() == 1)
                    .unwrap_or(false),
            };
            if !is_single_variant {
                return;
            }
            let is_tuple_style = match dt {
                Dt::Tuple(_) => true,
                Dt::Path(p) => classifier
                    .datatypes()
                    .get(p)
                    .and_then(|d| d.x.variants.iter().find(|v| v.name == *variant))
                    .map(|v| {
                        matches!(v.ctor_style, CtorPrintStyle::Tuple | CtorPrintStyle::Parens)
                    })
                    .unwrap_or(false),
            };
            for b in binders.iter() {
                let step = FieldStep {
                    datatype: dt.clone(),
                    variant: variant.clone(),
                    field: b.name.clone(),
                    is_tuple: is_tuple_style,
                };
                prefix.push(step);
                bind_destructure_pattern(&b.a, param_idx, prefix, classifier, out);
                prefix.pop();
            }
        }
        _ => {}
    }
}

fn collect_frames_from_expr(
    expr: &Expr,
    func: &Function,
    slot_bindings: &HashMap<VarIdent, SlotBinding>,
    classifier: &TypeClassifier<'_>,
    out: &mut BTreeSet<FrameKey>,
) {
    match &expr.x {
        ExprX::Block(stmts, Some(tail)) => {
            // Verus wraps ensures clauses of functions with destructured parameter patterns
            // in `Block([StmtX::Decl { mode: Spec, init: Local(%paramN), .. }], expr)`.
            let mut local_bindings = slot_bindings.clone();
            for stmt in stmts.iter() {
                match &stmt.x {
                    StmtX::Decl {
                        pattern,
                        mode: Some((Mode::Spec, _)),
                        init: Some(init_place),
                        els: None,
                        ..
                    } => {
                        if let Some((param_idx, mut base_slot, _)) =
                            extract_slot_place(init_place, vec![], &local_bindings, classifier)
                        {
                            bind_destructure_pattern(
                                pattern,
                                param_idx,
                                &mut base_slot,
                                classifier,
                                &mut local_bindings,
                            );
                        } else {
                            return;
                        }
                    }
                    _ => return,
                }
            }
            collect_frames_from_expr(tail, func, &local_bindings, classifier, out);
        }
        ExprX::Logical(LogicalOp::And, lhs, rhs)
        | ExprX::Binary(BinaryOp::BoolAndNoSC, lhs, rhs) => {
            collect_frames_from_expr(lhs, func, slot_bindings, classifier, out);
            collect_frames_from_expr(rhs, func, slot_bindings, classifier, out);
        }
        ExprX::Binary(BinaryOp::Eq(_), lhs, rhs) => {
            let Some((tp1, key1)) = extract_state_ref_expr(lhs, func, slot_bindings, classifier) else {
                return;
            };
            let Some((tp2, key2)) = extract_state_ref_expr(rhs, func, slot_bindings, classifier) else {
                return;
            };
            if tp1 != tp2 && key1 == key2 {
                out.insert(key1);
            }
        }
        // Ignore implications, disjunctions, quantifiers, ExtEq, and unrecognized wrappers.
        _ => {}
    }
}

fn field_opr_to_step(f: &FieldOpr, classifier: &TypeClassifier<'_>) -> Option<FieldStep> {
    if f.get_variant || !matches!(f.check, VariantCheck::None) {
        return None;
    }
    let is_tuple = match &f.datatype {
        crate::ast::Dt::Tuple(_) => true,
        crate::ast::Dt::Path(p) => classifier
            .datatypes()
            .get(p)
            .and_then(|dt| dt.x.variants.first())
            .map(|v| {
                matches!(
                    v.ctor_style,
                    crate::ast::CtorPrintStyle::Tuple | crate::ast::CtorPrintStyle::Parens
                )
            })
            .unwrap_or(false),
    };
    Some(FieldStep {
        datatype: f.datatype.clone(),
        variant: f.variant.clone(),
        field: f.field.clone(),
        is_tuple,
    })
}

/// Validates that `(param_idx, slot_path)` leads directly (through structs/tuples only, no Box)
/// to a `TypX::MutRef(referent_typ)` and returns `referent_typ`.
fn resolve_param_slot_referent(
    func: &Function,
    param_idx: usize,
    slot_path: &[FieldStep],
    classifier: &TypeClassifier<'_>,
) -> Option<Typ> {
    let param = func.x.params.get(param_idx)?;
    let mut cur_typ = param.x.typ.clone();
    for step in slot_path {
        let (next_typ, _mode, _vis) = classifier.field_type(&cur_typ, step, false)?;
        cur_typ = next_typ;
    }
    match &*undecorate_typ(&cur_typ) {
        TypX::MutRef(inner) => Some(inner.clone()),
        _ => None,
    }
}

/// Parse an expression representing either `final(slot).ref_path` or `old(slot).ref_path`
/// (or bare `slot.ref_path` for a destructured parameter binding).
fn extract_state_ref_expr(
    expr: &Expr,
    func: &Function,
    slot_bindings: &HashMap<VarIdent, SlotBinding>,
    classifier: &TypeClassifier<'_>,
) -> Option<(TimePoint, FrameKey)> {
    let mut rev_ref_path: Vec<FieldStep> = Vec::new();
    let mut cur_expr = expr;

    loop {
        match &cur_expr.x {
            ExprX::ReadPlace(place, _) => {
                return extract_state_ref_place(
                    place,
                    rev_ref_path,
                    func,
                    slot_bindings,
                    classifier,
                );
            }
            ExprX::UnaryOpr(UnaryOpr::Field(f), inner) => {
                rev_ref_path.push(field_opr_to_step(f, classifier)?);
                cur_expr = inner;
            }
            ExprX::Unary(UnaryOp::MutRefFuture(_), slot_expr) => {
                let (param_idx, slot_path, _) =
                    extract_slot_expr(slot_expr, slot_bindings, classifier)?;
                let referent_typ =
                    resolve_param_slot_referent(func, param_idx, &slot_path, classifier)?;
                rev_ref_path.reverse();
                let norm = normalize_referent_path(&referent_typ, &rev_ref_path, classifier);
                if norm.hit_cutoff {
                    return None;
                }
                return Some((
                    TimePoint::Final,
                    FrameKey { param_idx, slot_path, referent_path: norm.path },
                ));
            }
            ExprX::Unary(UnaryOp::MutRefCurrent, inner) => {
                // e.g. MutRefCurrent(Old(slot)) or bare MutRefCurrent(destructured_slot)
                let slot_res = if let ExprX::Old(slot_expr) = &inner.x {
                    extract_slot_expr(slot_expr, slot_bindings, classifier)
                } else {
                    extract_slot_expr(inner, slot_bindings, classifier)
                        .filter(|(_, _, is_destr)| *is_destr)
                };
                let (param_idx, slot_path, _) = slot_res?;
                let referent_typ =
                    resolve_param_slot_referent(func, param_idx, &slot_path, classifier)?;
                rev_ref_path.reverse();
                let norm = normalize_referent_path(&referent_typ, &rev_ref_path, classifier);
                if norm.hit_cutoff {
                    return None;
                }
                return Some((
                    TimePoint::Old,
                    FrameKey { param_idx, slot_path, referent_path: norm.path },
                ));
            }
            ExprX::Old(inner) => {
                // Handle `old(c.stats.limit)` or `old(*c)` directly inside `Old(...)`
                let (param_idx, slot_path, inner_ref_path) =
                    extract_derefed_slot_expr(inner, slot_bindings, classifier)?;
                let referent_typ =
                    resolve_param_slot_referent(func, param_idx, &slot_path, classifier)?;
                rev_ref_path.reverse();
                let mut full_ref = inner_ref_path;
                full_ref.extend(rev_ref_path);
                let norm = normalize_referent_path(&referent_typ, &full_ref, classifier);
                if norm.hit_cutoff {
                    return None;
                }
                return Some((
                    TimePoint::Old,
                    FrameKey { param_idx, slot_path, referent_path: norm.path },
                ));
            }
            _ => return None,
        }
    }
}

fn extract_state_ref_place(
    place: &Place,
    mut rev_ref_path: Vec<FieldStep>,
    func: &Function,
    slot_bindings: &HashMap<VarIdent, SlotBinding>,
    classifier: &TypeClassifier<'_>,
) -> Option<(TimePoint, FrameKey)> {
    let mut cur_place = place;
    loop {
        match &cur_place.x {
            PlaceX::Field(f, inner) => {
                rev_ref_path.push(field_opr_to_step(f, classifier)?);
                cur_place = inner;
            }
            PlaceX::Temporary(inner_expr) => {
                match &inner_expr.x {
                    ExprX::Unary(UnaryOp::MutRefFuture(_), slot_expr) => {
                        let (param_idx, slot_path, _) =
                            extract_slot_expr(slot_expr, slot_bindings, classifier)?;
                        let referent_typ =
                            resolve_param_slot_referent(func, param_idx, &slot_path, classifier)?;
                        rev_ref_path.reverse();
                        let norm =
                            normalize_referent_path(&referent_typ, &rev_ref_path, classifier);
                        if norm.hit_cutoff {
                            return None;
                        }
                        return Some((
                            TimePoint::Final,
                            FrameKey { param_idx, slot_path, referent_path: norm.path },
                        ));
                    }
                    ExprX::Old(inner) => {
                        // `old(c.stats).limit`
                        let (param_idx, slot_path, inner_ref_path) =
                            extract_derefed_slot_expr(inner, slot_bindings, classifier)?;
                        let referent_typ =
                            resolve_param_slot_referent(func, param_idx, &slot_path, classifier)?;
                        rev_ref_path.reverse();
                        let mut full_ref = inner_ref_path;
                        full_ref.extend(rev_ref_path);
                        let norm = normalize_referent_path(&referent_typ, &full_ref, classifier);
                        if norm.hit_cutoff {
                            return None;
                        }
                        return Some((
                            TimePoint::Old,
                            FrameKey { param_idx, slot_path, referent_path: norm.path },
                        ));
                    }
                    _ => return None,
                }
            }
            PlaceX::DerefMut(inner_place) => {
                // Either:
                // 1. `old(c).stats.limit` -> DerefMut(Temporary(Old(ReadPlace(Local(c)))))
                // 2. `a.limit` / `pair.0.limit` for a destructured parameter binding ->
                //    DerefMut(Local(a)) / DerefMut(Field(0, Local(pair)))
                let (param_idx, slot_path) = match &inner_place.x {
                    PlaceX::Temporary(old_expr) => {
                        let ExprX::Old(slot_expr) = &old_expr.x else {
                            return None;
                        };
                        let (idx, path, _) =
                            extract_slot_expr(slot_expr, slot_bindings, classifier)?;
                        (idx, path)
                    }
                    _ => {
                        let (idx, path, is_destr) =
                            extract_slot_place(inner_place, vec![], slot_bindings, classifier)?;
                        if !is_destr {
                            return None;
                        }
                        (idx, path)
                    }
                };
                let referent_typ =
                    resolve_param_slot_referent(func, param_idx, &slot_path, classifier)?;
                rev_ref_path.reverse();
                let norm = normalize_referent_path(&referent_typ, &rev_ref_path, classifier);
                if norm.hit_cutoff {
                    return None;
                }
                return Some((
                    TimePoint::Old,
                    FrameKey { param_idx, slot_path, referent_path: norm.path },
                ));
            }
            _ => return None,
        }
    }
}

/// Extracts a direct parameter slot path `param.f1.f2` (no `DerefMut`) from an expression.
/// Returns `(param_idx, full_slot_path, is_destructured_binding)`.
fn extract_slot_expr(
    expr: &Expr,
    slot_bindings: &HashMap<VarIdent, SlotBinding>,
    classifier: &TypeClassifier<'_>,
) -> Option<(usize, Vec<FieldStep>, bool)> {
    let mut rev_slot: Vec<FieldStep> = Vec::new();
    let mut cur = expr;
    loop {
        match &cur.x {
            ExprX::ReadPlace(place, _) => {
                return extract_slot_place(place, rev_slot, slot_bindings, classifier);
            }
            ExprX::Var(v) | ExprX::VarAt(v, VarAt::Pre) => {
                let binding = slot_bindings.get(v)?;
                rev_slot.reverse();
                let mut full = binding.prefix.clone();
                full.extend(rev_slot);
                return Some((binding.param_idx, full, binding.is_destructured));
            }
            ExprX::UnaryOpr(UnaryOpr::Field(f), inner) => {
                rev_slot.push(field_opr_to_step(f, classifier)?);
                cur = inner;
            }
            _ => return None,
        }
    }
}

fn extract_slot_place(
    place: &Place,
    mut rev_slot: Vec<FieldStep>,
    slot_bindings: &HashMap<VarIdent, SlotBinding>,
    classifier: &TypeClassifier<'_>,
) -> Option<(usize, Vec<FieldStep>, bool)> {
    let mut cur = place;
    loop {
        match &cur.x {
            PlaceX::Field(f, inner) => {
                rev_slot.push(field_opr_to_step(f, classifier)?);
                cur = inner;
            }
            PlaceX::Local(v) => {
                let binding = slot_bindings.get(v)?;
                rev_slot.reverse();
                let mut full = binding.prefix.clone();
                full.extend(rev_slot);
                return Some((binding.param_idx, full, binding.is_destructured));
            }
            _ => return None,
        }
    }
}

/// Extracts `(*param.slot_path).ref_path` from an expression inside `Old(...)`.
fn extract_derefed_slot_expr(
    expr: &Expr,
    slot_bindings: &HashMap<VarIdent, SlotBinding>,
    classifier: &TypeClassifier<'_>,
) -> Option<(usize, Vec<FieldStep>, Vec<FieldStep>)> {
    let mut rev_ref: Vec<FieldStep> = Vec::new();
    let mut cur = expr;
    loop {
        match &cur.x {
            ExprX::ReadPlace(place, _) => {
                let mut cur_p = place;
                loop {
                    match &cur_p.x {
                        PlaceX::Field(f, inner) => {
                            rev_ref.push(field_opr_to_step(f, classifier)?);
                            cur_p = inner;
                        }
                        PlaceX::DerefMut(slot_place) => {
                            let (idx, slot_path, _) =
                                extract_slot_place(slot_place, vec![], slot_bindings, classifier)?;
                            rev_ref.reverse();
                            return Some((idx, slot_path, rev_ref));
                        }
                        _ => return None,
                    }
                }
            }
            ExprX::UnaryOpr(UnaryOpr::Field(f), inner) => {
                rev_ref.push(field_opr_to_step(f, classifier)?);
                cur = inner;
            }
            ExprX::Unary(UnaryOp::MutRefCurrent, slot_expr) => {
                let (idx, slot_path, _) =
                    extract_slot_expr(slot_expr, slot_bindings, classifier)?;
                rev_ref.reverse();
                return Some((idx, slot_path, rev_ref));
            }
            _ => return None,
        }
    }
}

/// Returns true if `candidate` is already covered by any existing frame fact (identical or ancestor).
pub fn is_covered_by_existing(candidate: &FrameKey, existing: &[FrameKey]) -> bool {
    existing.iter().any(|e| e.covers(candidate))
}

/// Applies a callee's preserved referent paths (relative to one formal slot) to a caller's
/// actual target `(root_typ, base_path)` by marking the **complement** of `preserved_paths`
/// as `Full` in `mod_node`.
///
/// Returns the subset of `preserved_paths` that actually spared at least one path from being
/// marked `Full` (for call dependency reporting).
pub fn apply_preserved_complement(
    mod_node: &mut ModNode,
    root_typ: &Typ,
    base_path: &[FieldStep],
    preserved_paths: &[Vec<FieldStep>],
    witness: &WriteWitness,
    classifier: &TypeClassifier<'_>,
) -> Vec<Vec<FieldStep>> {
    if preserved_paths.is_empty() {
        mod_node.mark_full(base_path, witness.clone());
        return vec![];
    }

    // Track recursive datatypes seen from root_typ down to base_path.
    let mut seen_recursive: HashSet<Path> = HashSet::new();
    if let Some(p) = classifier.named_datatype_path(root_typ) {
        if classifier.is_recursive_datatype(&p) {
            seen_recursive.insert(p);
        }
    }

    let mut base_typ = root_typ.clone();
    for step in base_path {
        let Some((next_typ, _mode, _vis)) = classifier.field_type(&base_typ, step, true) else {
            mod_node.mark_full(base_path, witness.clone());
            return vec![];
        };
        if let Some(p) = classifier.named_datatype_path(&next_typ) {
            if classifier.is_recursive_datatype(&p) {
                if !seen_recursive.insert(p) {
                    // Already at recursive cutoff: cannot preserve proper subpaths here.
                    if preserved_paths.iter().any(|p| p.is_empty()) {
                        return vec![vec![]];
                    }
                    mod_node.mark_full(base_path, witness.clone());
                    return vec![];
                }
            }
        }
        base_typ = next_typ;
    }

    let mut used: BTreeSet<Vec<FieldStep>> = BTreeSet::new();
    let mut full_path = base_path.to_vec();
    let mut rel_path = Vec::new();
    apply_complement_rec(
        mod_node,
        &base_typ,
        &mut full_path,
        &mut rel_path,
        preserved_paths,
        &mut seen_recursive,
        witness,
        classifier,
        &mut used,
    );
    used.into_iter().collect()
}

fn apply_complement_rec(
    mod_node: &mut ModNode,
    cur_typ: &Typ,
    full_path: &mut Vec<FieldStep>,
    rel_path: &mut Vec<FieldStep>,
    preserved_paths: &[Vec<FieldStep>],
    seen_recursive: &mut HashSet<Path>,
    witness: &WriteWitness,
    classifier: &TypeClassifier<'_>,
    used: &mut BTreeSet<Vec<FieldStep>>,
) {
    // Check if `rel_path` itself (or an ancestor) is in `preserved_paths`.
    for p in preserved_paths {
        if p.len() <= rel_path.len() && p.iter().zip(rel_path.iter()).all(|(a, b)| a == b) {
            used.insert(p.clone());
            return;
        }
    }

    // Check if any preserved path has `rel_path` as a strict prefix.
    let has_preserved_descendant = preserved_paths.iter().any(|p| {
        p.len() > rel_path.len() && rel_path.iter().zip(p.iter()).all(|(a, b)| a == b)
    });

    if !has_preserved_descendant {
        mod_node.mark_full(full_path, witness.clone());
        return;
    }

    // Try to expand `cur_typ` into its fields.
    let Some(fields) = classifier.single_variant_fields(cur_typ, true) else {
        // Complement cannot be represented precisely (enum/union/array/opaque): mark whole node Full.
        mod_node.mark_full(full_path, witness.clone());
        return;
    };

    for (step, ftyp, _fmode, _fvis) in fields {
        full_path.push(step.clone());
        rel_path.push(step);

        let mut added_rec = None;
        let hit_rec = if let Some(p) = classifier.named_datatype_path(&ftyp) {
            if classifier.is_recursive_datatype(&p) {
                if seen_recursive.contains(&p) {
                    true
                } else {
                    seen_recursive.insert(p.clone());
                    added_rec = Some(p);
                    false
                }
            } else {
                false
            }
        } else {
            false
        };

        if hit_rec {
            // At recursive cutoff: only preserved if `rel_path` itself is in `preserved_paths`
            // (cannot descend into strict descendants past the cutoff).
            if let Some(p) = preserved_paths
                .iter()
                .find(|p| p.len() <= rel_path.len() && p.iter().zip(rel_path.iter()).all(|(a, b)| a == b))
            {
                used.insert(p.clone());
            } else {
                mod_node.mark_full(full_path, witness.clone());
            }
        } else {
            apply_complement_rec(
                mod_node,
                &ftyp,
                full_path,
                rel_path,
                preserved_paths,
                seen_recursive,
                witness,
                classifier,
                used,
            );
        }

        if let Some(p) = added_rec {
            seen_recursive.remove(&p);
        }
        rel_path.pop();
        full_path.pop();
    }
}
