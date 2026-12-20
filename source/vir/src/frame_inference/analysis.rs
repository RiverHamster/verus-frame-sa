use crate::ast::{
    ByRef, CallTarget, CallTargetKind, Constant, CtorPrintStyle, Dt, Expr, ExprX, FieldOpr, Fun,
    Function, FunctionKind, ItemKind, LoopSource, Mode, Path, Pattern, PatternBinding, PatternX,
    Place, PlaceX, Stmt, StmtX, Typ, TypX, UnaryOpr, VarIdent, VariantCheck,
};
use crate::ast_util::{
    is_visible_to_or_true, path_as_friendly_rust_name, referenced_vars_expr, undecorate_typ,
};
use crate::frame_inference::contracts::{
    FrameKey, apply_preserved_complement, extract_contract_frames, is_covered_by_existing,
};
use crate::frame_inference::mod_tree::{
    ModNode, OmissionNote, WitnessKind, WriteWitness, collect_preserved_paths,
    normalize_referent_path,
};
use crate::frame_inference::types::{FieldStep, TypeClassifier};
use crate::messages::Span;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};

const MAX_LOOP_ITERATIONS: usize = 64;

/// Stable identifier for one incoming mutable-reference leaf of a function.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct RootId {
    pub param_idx: usize,
    pub slot_path: Vec<FieldStep>,
}

/// Metadata for an incoming mutable-reference root.
#[derive(Clone, Debug)]
pub struct RootInfo {
    pub id: RootId,
    pub param_var: VarIdent,
    pub param_spelling: String,
    pub referent_typ: Typ,
}

/// Points-to target for a mutable-reference pointer slot.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Target {
    Root {
        root: RootId,
        path: Vec<FieldStep>,
        collapsed: bool,
    },
    /// Local stack storage created inside the analyzed function (disjoint from all incoming roots).
    Local,
    /// Unknown origin; never treated as empty. Stores through Unknown invalidate all roots.
    Unknown,
}

pub type TargetSet = BTreeSet<Target>;

/// Mapping from relative direct field/tuple paths to origin sets for a value carrying `&mut` slots.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct SlotMap {
    pub slots: BTreeMap<Vec<FieldStep>, TargetSet>,
}

impl SlotMap {
    pub fn empty() -> Self {
        Self { slots: BTreeMap::new() }
    }

    pub fn single_root(targets: TargetSet) -> Self {
        let mut slots = BTreeMap::new();
        slots.insert(vec![], targets);
        Self { slots }
    }

    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    pub fn root_targets(&self) -> Option<&TargetSet> {
        self.slots.get(&vec![])
    }

    pub fn prefix(&self, step: &FieldStep) -> Self {
        let mut out = BTreeMap::new();
        for (path, targets) in &self.slots {
            let mut new_path = Vec::with_capacity(path.len() + 1);
            new_path.push(step.clone());
            new_path.extend(path.iter().cloned());
            out.insert(new_path, targets.clone());
        }
        Self { slots: out }
    }

    pub fn project(&self, step: &FieldStep) -> Self {
        let mut out = BTreeMap::new();
        for (path, targets) in &self.slots {
            if path.first() == Some(step) {
                out.insert(path[1..].to_vec(), targets.clone());
            }
        }
        Self { slots: out }
    }

    pub fn join_from(&mut self, other: &Self) {
        for (path, targets) in &other.slots {
            self.slots.entry(path.clone()).or_default().extend(targets.iter().cloned());
        }
    }

    /// Strong-update: replace all slots under `prefix` with `rhs` prefixed by `prefix`.
    pub fn replace_prefix(&mut self, prefix: &[FieldStep], rhs: &SlotMap) {
        self.slots.retain(|k, _| {
            !(k.len() >= prefix.len() && k.iter().zip(prefix.iter()).all(|(a, b)| a == b))
        });
        for (rel_path, targets) in &rhs.slots {
            let mut full = Vec::with_capacity(prefix.len() + rel_path.len());
            full.extend(prefix.iter().cloned());
            full.extend(rel_path.iter().cloned());
            self.slots.insert(full, targets.clone());
        }
    }

    /// Remove all slots starting with `step`.
    pub fn remove_first_step(&mut self, step: &FieldStep) {
        self.slots.retain(|k, _| k.first() != Some(step));
    }

    /// Collect all targets across all slots.
    pub fn all_targets(&self) -> TargetSet {
        let mut out = TargetSet::new();
        for ts in self.slots.values() {
            out.extend(ts.iter().cloned());
        }
        out
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrecisionNote {
    pub kind: String,
    pub message: String,
    pub span_str: String,
    pub span_id: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct CallDependency {
    pub callee: String,
    pub call_span_str: String,
    pub call_span_id: u64,
    pub used_clauses: Vec<String>,
}

/// Abstract program state at one reachable control-flow point.
#[derive(Clone, Debug)]
struct FlowState {
    env: BTreeMap<VarIdent, SlotMap>,
    mods: BTreeMap<RootId, ModNode>,
}

impl FlowState {
    fn join_from(&mut self, other: &FlowState) {
        for (var, other_slots) in &other.env {
            self.env.entry(var.clone()).or_default().join_from(other_slots);
        }
        for (root, other_mod) in &other.mods {
            self.mods.entry(root.clone()).or_default().merge_from(other_mod);
        }
    }

    fn semantically_eq(&self, other: &FlowState) -> bool {
        if self.env != other.env {
            return false;
        }
        if self.mods.len() != other.mods.len() {
            return false;
        }
        self.mods.iter().zip(other.mods.iter()).all(|((k1, v1), (k2, v2))| {
            k1 == k2 && v1.semantically_eq(v2)
        })
    }

    fn mark_all_roots_full(&mut self, roots: &[RootInfo], witness: WriteWitness) {
        for r in roots {
            self.mods.entry(r.id.clone()).or_default().mark_full(&[], witness.clone());
        }
    }

    fn mark_targets_full(
        &mut self,
        targets: &TargetSet,
        roots: &[RootInfo],
        witness: WriteWitness,
    ) {
        if targets.is_empty() {
            return;
        }
        for t in targets {
            match t {
                Target::Local => {}
                Target::Root { root, path, .. } => {
                    self.mods.entry(root.clone()).or_default().mark_full(path, witness.clone());
                }
                Target::Unknown => {
                    self.mark_all_roots_full(roots, witness.clone());
                }
            }
        }
    }

    fn remove_vars(&mut self, vars: &[VarIdent]) {
        for v in vars {
            self.env.remove(v);
        }
    }
}

#[derive(Clone, Debug)]
struct EvalOutcome {
    normal: Option<(FlowState, SlotMap)>,
    returned: Option<FlowState>,
    breaks: BTreeMap<usize, (FlowState, SlotMap)>,
    continues: BTreeMap<usize, FlowState>,
}

impl EvalOutcome {
    fn normal(state: FlowState, val: SlotMap) -> Self {
        Self {
            normal: Some((state, val)),
            returned: None,
            breaks: BTreeMap::new(),
            continues: BTreeMap::new(),
        }
    }

    fn empty_unreachable() -> Self {
        Self {
            normal: None,
            returned: None,
            breaks: BTreeMap::new(),
            continues: BTreeMap::new(),
        }
    }

    fn merge_exits_from(&mut self, other: &EvalOutcome) {
        if let Some(ref ret) = other.returned {
            match &mut self.returned {
                Some(r) => r.join_from(ret),
                None => self.returned = Some(ret.clone()),
            }
        }
        for (lbl, (st, val)) in &other.breaks {
            match self.breaks.get_mut(lbl) {
                Some((s, v)) => {
                    s.join_from(st);
                    v.join_from(val);
                }
                None => {
                    self.breaks.insert(*lbl, (st.clone(), val.clone()));
                }
            }
        }
        for (lbl, st) in &other.continues {
            match self.continues.get_mut(lbl) {
                Some(s) => s.join_from(st),
                None => {
                    self.continues.insert(*lbl, st.clone());
                }
            }
        }
    }

    fn join_from(&mut self, other: &EvalOutcome) {
        match (&mut self.normal, &other.normal) {
            (Some((s1, v1)), Some((s2, v2))) => {
                s1.join_from(s2);
                v1.join_from(v2);
            }
            (None, Some((s2, v2))) => {
                self.normal = Some((s2.clone(), v2.clone()));
            }
            (_, None) => {}
        }
        self.merge_exits_from(other);
    }
}

#[derive(Clone, Debug)]
enum PlaceResult {
    /// Definite direct pointer slot path starting at a local/param variable (for strong updates).
    LocalSlot {
        var: VarIdent,
        slot_path: Vec<FieldStep>,
        slots: SlotMap,
    },
    /// Computed value holding pointer slots (e.g., from `PlaceX::Temporary(expr)`).
    ComputedSlots {
        slots: SlotMap,
    },
    /// Reference-free data location (or dereferenced pointer slot targets).
    DataTargets {
        targets: TargetSet,
        /// True if path crossed an array `Index` or recursive named-type cutoff (triggers immediate Full mark on BorrowMut).
        hit_cutoff: bool,
        cutoff_kind: Option<WitnessKind>,
    },
}

#[derive(Clone, Debug)]
struct PatSubject {
    slots: SlotMap,
    place_targets: Option<TargetSet>,
    /// Type of the scrutinee at the current pattern position (for enum/recursive detection).
    typ: Typ,
}

#[derive(Clone, Debug)]
pub enum FunctionAnalysisOutcome {
    /// Function is not a target (e.g., spec/proof/const/external_body/trait decl).
    Skipped { reason: String },
    /// Function failed eligibility or encountered a rejectable construct.
    Rejected { reason: String, span: Span },
    /// Eligible function with no incoming mutable references.
    NoMutableRoots,
    /// Eligible function successfully analyzed.
    Analyzed {
        roots: Vec<RootInfo>,
        existing_frames: Vec<FrameKey>,
        inferred_frames: Vec<FrameKey>,
        proposed_frames: Vec<FrameKey>,
        witnesses_by_root: BTreeMap<RootId, Vec<WriteWitness>>,
        omissions: Vec<(RootId, OmissionNote)>,
        precision_notes: Vec<PrecisionNote>,
        call_dependencies: Vec<CallDependency>,
    },
}

struct RejectErr {
    reason: String,
    span: Span,
}

impl RejectErr {
    fn new(reason: impl Into<String>, span: &Span) -> Self {
        Self { reason: reason.into(), span: span.clone() }
    }
}

/// Analyze a single local function.
pub fn analyze_function(
    func: &Function,
    all_funs: &HashMap<Fun, Function>,
    classifier: &mut TypeClassifier<'_>,
) -> FunctionAnalysisOutcome {
    // 1. Scope filter: local synchronous exec functions with bodies.
    if !matches!(func.x.mode, Mode::Exec) {
        return FunctionAnalysisOutcome::Skipped {
            reason: format!("non-exec function (mode: {:?})", func.x.mode),
        };
    }
    if !matches!(func.x.item_kind, ItemKind::Function) {
        return FunctionAnalysisOutcome::Skipped {
            reason: format!("non-function item ({:?})", func.x.item_kind),
        };
    }
    if func.x.attrs.is_async {
        return FunctionAnalysisOutcome::Skipped {
            reason: "async function is outside supported scope".to_string(),
        };
    }
    if !matches!(func.x.kind, FunctionKind::Static) {
        return FunctionAnalysisOutcome::Skipped {
            reason: "trait declaration or trait impl method is outside initial scope".to_string(),
        };
    }
    let Some(body) = &func.x.body else {
        return FunctionAnalysisOutcome::Skipped {
            reason: "function has no analyzable body (external_body or declaration)".to_string(),
        };
    };

    // 2. Eligibility check (BEFORE collecting any candidates).
    if let Err(rej) = check_function_eligibility(func, body, all_funs, classifier) {
        return FunctionAnalysisOutcome::Rejected { reason: rej.reason, span: rej.span };
    }

    // 3. Enumerate incoming mutable-reference roots.
    let roots = match enumerate_roots(func, classifier) {
        Ok(r) => r,
        Err(rej) => {
            return FunctionAnalysisOutcome::Rejected { reason: rej.reason, span: rej.span };
        }
    };

    if roots.is_empty() {
        return FunctionAnalysisOutcome::NoMutableRoots;
    }

    // 4. Seed initial FlowState.
    let mut init_env: BTreeMap<VarIdent, SlotMap> = BTreeMap::new();
    let mut init_mods: BTreeMap<RootId, ModNode> = BTreeMap::new();
    let mut root_typ_map: BTreeMap<RootId, Typ> = BTreeMap::new();

    for root in &roots {
        let mut ts = TargetSet::new();
        ts.insert(Target::Root { root: root.id.clone(), path: vec![], collapsed: false });
        init_env
            .entry(root.param_var.clone())
            .or_default()
            .slots
            .insert(root.id.slot_path.clone(), ts);
        init_mods.insert(root.id.clone(), ModNode::Clean);
        root_typ_map.insert(root.id.clone(), root.referent_typ.clone());
    }

    let init_state = FlowState { env: init_env, mods: init_mods };

    let mut ctx = EvalCtx {
        all_funs,
        classifier,
        roots: &roots,
        root_typ_map,
        precision_notes: Vec::new(),
        call_dependencies: BTreeSet::new(),
    };

    // 5. Run structured forward dataflow analysis over the body.
    let outcome = match ctx.eval_expr(body, init_state) {
        Ok(o) => o,
        Err(rej) => {
            return FunctionAnalysisOutcome::Rejected { reason: rej.reason, span: rej.span };
        }
    };

    // Merge normal fallthrough and explicit returns for the function exit summary.
    let mut exit_state: Option<FlowState> = None;
    if let Some((st, _)) = outcome.normal {
        exit_state = Some(st);
    }
    if let Some(ret_st) = outcome.returned {
        match &mut exit_state {
            Some(s) => s.join_from(&ret_st),
            None => exit_state = Some(ret_st),
        }
    }

    // If neither normal fallthrough nor return is reachable (diverging function like `loop {}` or `panic!()`),
    // all postconditions would be vacuously true; conservatively skip emitting frames for diverging functions.
    let Some(final_state) = exit_state else {
        return FunctionAnalysisOutcome::Skipped {
            reason: "function body has no reachable normal exit".to_string(),
        };
    };

    // 6. Extract existing frames from `ensure.0` and generate new frames from `ModTree`.
    let existing_frames = extract_contract_frames(func, ctx.classifier);

    let mut inferred_frames = Vec::new();
    let mut proposed_frames = Vec::new();
    let mut witnesses_by_root: BTreeMap<RootId, Vec<WriteWitness>> = BTreeMap::new();
    let mut omissions: Vec<(RootId, OmissionNote)> = Vec::new();

    for root in &roots {
        let mod_node = final_state.mods.get(&root.id).cloned().unwrap_or(ModNode::Clean);
        let mut witnesses = Vec::new();
        mod_node.collect_witnesses(&mut witnesses);
        if !witnesses.is_empty() {
            witnesses_by_root.insert(root.id.clone(), witnesses);
        }

        // Verify every step of `root.id.slot_path` is legally expressible at `func.x.visibility`.
        if !root.id.slot_path.is_empty() {
            let mut cur_t = func.x.params[root.id.param_idx].x.typ.clone();
            let mut slot_visible = true;
            for step in &root.id.slot_path {
                if !ctx.classifier.is_transparent_at(&cur_t, &func.x.visibility.restricted_to) {
                    slot_visible = false;
                    break;
                }
                match ctx.classifier.field_type(&cur_t, step, false) {
                    Some((next_t, _, fvis))
                        if crate::ast_util::is_visible_to_opt(
                            &fvis,
                            &func.x.visibility.restricted_to,
                        ) =>
                    {
                        cur_t = next_t;
                    }
                    _ => {
                        slot_visible = false;
                        break;
                    }
                }
            }
            if !slot_visible {
                omissions.push((
                    root.id.clone(),
                    OmissionNote {
                        path: vec![],
                        reason: "omitted root slot whose wrapper struct is opaque at function's ensures visibility".to_string(),
                    },
                ));
                continue;
            }
        }

        let mut preserved_paths = Vec::new();
        let mut root_omissions = Vec::new();
        collect_preserved_paths(
            &mod_node,
            &root.referent_typ,
            &func.x.visibility.restricted_to,
            ctx.classifier,
            &mut preserved_paths,
            &mut root_omissions,
        );
        for om in root_omissions {
            omissions.push((root.id.clone(), om));
        }

        for ref_path in preserved_paths {
            let key = FrameKey {
                param_idx: root.id.param_idx,
                slot_path: root.id.slot_path.clone(),
                referent_path: ref_path,
            };
            inferred_frames.push(key.clone());
            if !is_covered_by_existing(&key, &existing_frames) {
                proposed_frames.push(key);
            }
        }
    }

    inferred_frames.sort();
    inferred_frames.dedup();
    proposed_frames.sort();
    proposed_frames.dedup();

    let precision_notes = ctx.precision_notes;
    let call_dependencies: Vec<CallDependency> = ctx.call_dependencies.into_iter().collect();

    FunctionAnalysisOutcome::Analyzed {
        roots,
        existing_frames,
        inferred_frames,
        proposed_frames,
        witnesses_by_root,
        omissions,
        precision_notes,
        call_dependencies,
    }
}

/// Checks all Section 1 rejection rules across signature and body BEFORE collecting candidates.
fn check_function_eligibility(
    func: &Function,
    body: &Expr,
    all_funs: &HashMap<Fun, Function>,
    classifier: &mut TypeClassifier<'_>,
) -> Result<(), RejectErr> {
    // Rule: Return type contains a mutable reference at any depth -> Reject.
    if classifier.contains_mut(&func.x.outer_ret.x.typ).may_contain_mut() {
        return Err(RejectErr::new(
            format!(
                "return type `{}` contains or may contain a mutable reference",
                crate::ast_util::typ_to_diagnostic_str(&func.x.outer_ret.x.typ)
            ),
            &func.x.outer_ret.span,
        ));
    }
    if classifier.contains_mut(&func.x.inner_ret.x.typ).may_contain_mut() {
        return Err(RejectErr::new(
            format!(
                "inner return type `{}` contains or may contain a mutable reference",
                crate::ast_util::typ_to_diagnostic_str(&func.x.inner_ret.x.typ)
            ),
            &func.x.inner_ret.span,
        ));
    }

    // Rule: Any parameter contains `&mut T` where `T` contains `&mut` -> Reject.
    for param in func.x.params.iter() {
        if let Some(reason) = classifier.forbidden(&param.x.typ) {
            return Err(RejectErr::new(
                format!("parameter `{}`: {}", param.x.name.0, reason),
                &param.span,
            ));
        }
    }

    // Rule: Walk the entire body checking expression, place, pattern, binding types, and calls.
    check_expr_eligibility(body, false, all_funs, classifier)
}

fn check_expr_eligibility(
    expr: &Expr,
    in_spec_or_proof: bool,
    all_funs: &HashMap<Fun, Function>,
    classifier: &mut TypeClassifier<'_>,
) -> Result<(), RejectErr> {
    if !in_spec_or_proof {
        if let Some(reason) = classifier.forbidden(&expr.typ) {
            return Err(RejectErr::new(reason, &expr.span));
        }
    }

    match &expr.x {
        ExprX::Const(_)
        | ExprX::Var(_)
        | ExprX::VarAt(_, _)
        | ExprX::ConstVar(_, _)
        | ExprX::StaticVar(_)
        | ExprX::NullaryOpr(_)
        | ExprX::Fuel(_, _, _)
        | ExprX::RevealString(_)
        | ExprX::RevealByteString(_)
        | ExprX::ExecFnByName(_)
        | ExprX::InvMask(_)
        | ExprX::AtomicUpdateInitDummy
        | ExprX::AirStmt(_)
        | ExprX::Nondeterministic => Ok(()),

        ExprX::Ghost { tracked: _, expr: inner, .. } => {
            check_expr_eligibility(inner, true, all_funs, classifier)
        }
        ExprX::AssertAssume { expr: inner, .. }
        | ExprX::AssertCompute(inner, _)
        | ExprX::ProofInSpec(inner)
        | ExprX::Old(inner)
        | ExprX::ForcePureAndNonProphetic(_, inner)
        | ExprX::WithTriggers { body: inner, .. } => {
            check_expr_eligibility(inner, true, all_funs, classifier)
        }
        ExprX::AssertBy { require, ensure, proof, .. } => {
            check_expr_eligibility(require, true, all_funs, classifier)?;
            check_expr_eligibility(ensure, true, all_funs, classifier)?;
            check_expr_eligibility(proof, true, all_funs, classifier)
        }
        ExprX::AssertQuery { requires, ensures, proof, .. } => {
            for e in requires.iter().chain(ensures.iter()) {
                check_expr_eligibility(e, true, all_funs, classifier)?;
            }
            check_expr_eligibility(proof, true, all_funs, classifier)
        }
        ExprX::Quant(_, _, body) | ExprX::Closure(_, body) => {
            check_expr_eligibility(body, true, all_funs, classifier)
        }
        ExprX::Choose { cond, body, .. } => {
            check_expr_eligibility(cond, true, all_funs, classifier)?;
            check_expr_eligibility(body, true, all_funs, classifier)
        }

        ExprX::Call { target, args, post_args, body } => {
            if !in_spec_or_proof {
                let is_non_exec_callee = match target {
                    CallTarget::Fun(CallTargetKind::Static, fun, ..) => all_funs
                        .get(fun)
                        .map(|f| !matches!(f.x.mode, Mode::Exec))
                        .unwrap_or(false),
                    CallTarget::Fun(
                        CallTargetKind::DynamicResolved { resolved, .. },
                        ..,
                    ) => all_funs
                        .get(resolved)
                        .map(|f| !matches!(f.x.mode, Mode::Exec))
                        .unwrap_or(false),
                    CallTarget::Fun(CallTargetKind::ProofFn(..), ..)
                    | CallTarget::FnSpec(_)
                    | CallTarget::BuiltinSpecFun(..) => true,
                    _ => false,
                };
                if !is_non_exec_callee && classifier.contains_mut(&expr.typ).may_contain_mut() {
                    return Err(RejectErr::new(
                        format!(
                            "executable call returns type `{}` which contains or may contain a mutable reference",
                            crate::ast_util::typ_to_diagnostic_str(&expr.typ)
                        ),
                        &expr.span,
                    ));
                }
            }
            if let CallTarget::FnSpec(e) = target {
                check_expr_eligibility(e, true, all_funs, classifier)?;
            }
            for a in args.iter() {
                check_expr_eligibility(a, in_spec_or_proof, all_funs, classifier)?;
            }
            if let Some(pa) = post_args {
                check_expr_eligibility(pa, in_spec_or_proof, all_funs, classifier)?;
            }
            if let Some(b) = body {
                check_expr_eligibility(b, in_spec_or_proof, all_funs, classifier)?;
            }
            Ok(())
        }

        ExprX::Ctor(_, _, binders, update_tail) => {
            if !in_spec_or_proof && classifier.contains_mut(&expr.typ).may_contain_mut() {
                if classifier.single_variant_fields(&expr.typ, false).is_none() {
                    return Err(RejectErr::new(
                        format!(
                            "mutable reference stored inside unsupported aggregate `{}`",
                            crate::ast_util::typ_to_diagnostic_str(&expr.typ)
                        ),
                        &expr.span,
                    ));
                }
            }
            for b in binders.iter() {
                check_expr_eligibility(&b.a, in_spec_or_proof, all_funs, classifier)?;
            }
            if let Some(tail) = update_tail {
                check_place_eligibility(&tail.place, in_spec_or_proof, all_funs, classifier)?;
            }
            Ok(())
        }

        ExprX::ArrayLiteral(exprs) => {
            if !in_spec_or_proof && classifier.contains_mut(&expr.typ).may_contain_mut() {
                return Err(RejectErr::new(
                    "mutable reference stored inside array literal is outside supported pointer slots",
                    &expr.span,
                ));
            }
            for e in exprs.iter() {
                check_expr_eligibility(e, in_spec_or_proof, all_funs, classifier)?;
            }
            Ok(())
        }

        ExprX::Unary(_, e)
        | ExprX::UnaryOpr(_, e)
        | ExprX::AssertAssumeUserDefinedTypeInvariant { expr: e, .. }
        | ExprX::NeverToAny(e)
        | ExprX::Update(e)
        | ExprX::Await(e)
        | ExprX::Atomically(_, _, e) => {
            check_expr_eligibility(e, in_spec_or_proof, all_funs, classifier)
        }

        ExprX::Logical(_, l, r)
        | ExprX::Binary(_, l, r)
        | ExprX::BinaryOpr(_, l, r)
        | ExprX::EvalAndResolve(l, r) => {
            check_expr_eligibility(l, in_spec_or_proof, all_funs, classifier)?;
            check_expr_eligibility(r, in_spec_or_proof, all_funs, classifier)
        }

        ExprX::Multi(_, exprs) => {
            for e in exprs.iter() {
                check_expr_eligibility(e, in_spec_or_proof, all_funs, classifier)?;
            }
            Ok(())
        }

        ExprX::Assign { place, rhs, .. } => {
            check_expr_eligibility(rhs, in_spec_or_proof, all_funs, classifier)?;
            check_place_eligibility(place, in_spec_or_proof, all_funs, classifier)
        }

        ExprX::If(c, t, e) => {
            check_expr_eligibility(c, in_spec_or_proof, all_funs, classifier)?;
            check_expr_eligibility(t, in_spec_or_proof, all_funs, classifier)?;
            if let Some(el) = e {
                check_expr_eligibility(el, in_spec_or_proof, all_funs, classifier)?;
            }
            Ok(())
        }

        ExprX::Match(scrutinee, arms, _) => {
            check_place_eligibility(scrutinee, in_spec_or_proof, all_funs, classifier)?;
            for arm in arms.iter() {
                check_pattern_eligibility(&arm.x.pattern, in_spec_or_proof, all_funs, classifier)?;
                check_expr_eligibility(&arm.x.guard, in_spec_or_proof, all_funs, classifier)?;
                check_expr_eligibility(&arm.x.body, in_spec_or_proof, all_funs, classifier)?;
            }
            Ok(())
        }

        ExprX::Loop { cond, body, invs, decrease, .. } => {
            if let Some(c) = cond {
                check_expr_eligibility(c, in_spec_or_proof, all_funs, classifier)?;
            }
            check_expr_eligibility(body, in_spec_or_proof, all_funs, classifier)?;
            for inv in invs.iter() {
                check_expr_eligibility(&inv.inv, true, all_funs, classifier)?;
            }
            for d in decrease.iter() {
                check_expr_eligibility(d, true, all_funs, classifier)?;
            }
            Ok(())
        }

        ExprX::OpenInvariant(inv, binder_e, _, body, _) => {
            check_expr_eligibility(inv, in_spec_or_proof, all_funs, classifier)?;
            check_expr_eligibility(binder_e, in_spec_or_proof, all_funs, classifier)?;
            check_expr_eligibility(body, in_spec_or_proof, all_funs, classifier)
        }
        ExprX::TryOpenAtomicUpdate(e1, _, body) => {
            check_expr_eligibility(e1, in_spec_or_proof, all_funs, classifier)?;
            check_expr_eligibility(body, in_spec_or_proof, all_funs, classifier)
        }
        ExprX::Return(opt_e) | ExprX::BreakOrContinue { value: opt_e, .. } => {
            if let Some(e) = opt_e {
                check_expr_eligibility(e, in_spec_or_proof, all_funs, classifier)?;
            }
            Ok(())
        }
        ExprX::Block(stmts, tail) => {
            for stmt in stmts.iter() {
                check_stmt_eligibility(stmt, in_spec_or_proof, all_funs, classifier)?;
            }
            if let Some(t) = tail {
                check_expr_eligibility(t, in_spec_or_proof, all_funs, classifier)?;
            }
            Ok(())
        }
        ExprX::BorrowMut(p)
        | ExprX::TwoPhaseBorrowMut(p)
        | ExprX::BorrowMutTracked(p)
        | ExprX::ImplicitReborrowOrSpecRead(p, _, _)
        | ExprX::ReadPlace(p, _) => {
            check_place_eligibility(p, in_spec_or_proof, all_funs, classifier)
        }
        ExprX::MatchGuardFreeze(p, e) => {
            check_place_eligibility(p, in_spec_or_proof, all_funs, classifier)?;
            check_expr_eligibility(e, in_spec_or_proof, all_funs, classifier)
        }
        ExprX::ShrRefStructWrap(e1, e2, ..) => {
            check_expr_eligibility(e1, in_spec_or_proof, all_funs, classifier)?;
            check_expr_eligibility(e2, in_spec_or_proof, all_funs, classifier)
        }
        ExprX::NonSpecClosure { params, body, ret, .. } => {
            if !in_spec_or_proof {
                for p in params.iter() {
                    if let Some(reason) = classifier.forbidden(&p.a) {
                        return Err(RejectErr::new(reason, &expr.span));
                    }
                }
                if let Some(reason) = classifier.forbidden(&ret.a) {
                    return Err(RejectErr::new(reason, &expr.span));
                }
            }
            check_expr_eligibility(body, in_spec_or_proof, all_funs, classifier)
        }
        ExprX::Header(_) => Ok(()),
    }
}

fn check_stmt_eligibility(
    stmt: &Stmt,
    in_spec_or_proof: bool,
    all_funs: &HashMap<Fun, Function>,
    classifier: &mut TypeClassifier<'_>,
) -> Result<(), RejectErr> {
    match &stmt.x {
        StmtX::Expr(e) => check_expr_eligibility(e, in_spec_or_proof, all_funs, classifier),
        StmtX::Decl { pattern, mode, init, els, .. } => {
            let decl_spec =
                in_spec_or_proof || matches!(mode, Some((Mode::Spec | Mode::Proof, _)));
            check_pattern_eligibility(pattern, decl_spec, all_funs, classifier)?;
            if let Some(p) = init {
                check_place_eligibility(p, decl_spec, all_funs, classifier)?;
            }
            if let Some(el) = els {
                check_expr_eligibility(el, decl_spec, all_funs, classifier)?;
            }
            Ok(())
        }
    }
}

fn check_place_eligibility(
    place: &Place,
    in_spec_or_proof: bool,
    all_funs: &HashMap<Fun, Function>,
    classifier: &mut TypeClassifier<'_>,
) -> Result<(), RejectErr> {
    if !in_spec_or_proof {
        if let Some(reason) = classifier.forbidden(&place.typ) {
            return Err(RejectErr::new(reason, &place.span));
        }
    }
    match &place.x {
        PlaceX::Local(_) => Ok(()),
        PlaceX::Field(_, base)
        | PlaceX::DerefMut(base)
        | PlaceX::ModeUnwrap(base, _)
        | PlaceX::UserDefinedTypInvariantObligation(base, _) => {
            check_place_eligibility(base, in_spec_or_proof, all_funs, classifier)
        }
        PlaceX::Index(base, idx, ..) => {
            check_place_eligibility(base, in_spec_or_proof, all_funs, classifier)?;
            check_expr_eligibility(idx, in_spec_or_proof, all_funs, classifier)
        }
        PlaceX::Temporary(e) => check_expr_eligibility(e, in_spec_or_proof, all_funs, classifier),
        PlaceX::WithExpr(e, p) => {
            check_expr_eligibility(e, in_spec_or_proof, all_funs, classifier)?;
            check_place_eligibility(p, in_spec_or_proof, all_funs, classifier)
        }
    }
}

fn check_pattern_eligibility(
    pat: &Pattern,
    in_spec_or_proof: bool,
    all_funs: &HashMap<Fun, Function>,
    classifier: &mut TypeClassifier<'_>,
) -> Result<(), RejectErr> {
    if !in_spec_or_proof {
        if let Some(reason) = classifier.forbidden(&pat.typ) {
            return Err(RejectErr::new(reason, &pat.span));
        }
    }
    match &pat.x {
        PatternX::Wildcard => Ok(()),
        PatternX::Var(binding) => {
            if !in_spec_or_proof {
                if let Some(reason) = classifier.forbidden(&binding.typ) {
                    return Err(RejectErr::new(reason, &pat.span));
                }
            }
            Ok(())
        }
        PatternX::Binding { binding, sub_pat } => {
            if !in_spec_or_proof {
                if let Some(reason) = classifier.forbidden(&binding.typ) {
                    return Err(RejectErr::new(reason, &pat.span));
                }
            }
            check_pattern_eligibility(sub_pat, in_spec_or_proof, all_funs, classifier)
        }
        PatternX::Constructor(_, _, binders) => {
            for b in binders.iter() {
                check_pattern_eligibility(&b.a, in_spec_or_proof, all_funs, classifier)?;
            }
            Ok(())
        }
        PatternX::Or(p1, p2) => {
            check_pattern_eligibility(p1, in_spec_or_proof, all_funs, classifier)?;
            check_pattern_eligibility(p2, in_spec_or_proof, all_funs, classifier)
        }
        PatternX::MutRef(sub) | PatternX::ImmutRef(sub) => {
            check_pattern_eligibility(sub, in_spec_or_proof, all_funs, classifier)
        }
        PatternX::Slice(pats) => {
            for p in pats.iter() {
                check_pattern_eligibility(p, in_spec_or_proof, all_funs, classifier)?;
            }
            Ok(())
        }
        PatternX::Expr(e) => check_expr_eligibility(e, true, all_funs, classifier),
        PatternX::Range(lo, hi) => {
            if let Some(e) = lo {
                check_expr_eligibility(e, true, all_funs, classifier)?;
            }
            if let Some((e, _)) = hi {
                check_expr_eligibility(e, true, all_funs, classifier)?;
            }
            Ok(())
        }
    }
}

/// Enumerates all incoming mutable-reference leaves across the function's `exec` parameters.
/// Rejects if a parameter carries a mutable reference inside an unsupported container
/// (enum, union, array, slice, Box, Ref, opaque, private field, etc.).
fn enumerate_roots(
    func: &Function,
    classifier: &mut TypeClassifier<'_>,
) -> Result<Vec<RootInfo>, RejectErr> {
    let mut roots = Vec::new();
    for (param_idx, param) in func.x.params.iter().enumerate() {
        if !matches!(param.x.mode, Mode::Exec) {
            continue;
        }
        let mut slot_path = Vec::new();
        enumerate_param_roots_rec(
            param_idx,
            &param.x.name,
            &param.x.typ,
            &param.span,
            &func.x.owning_module,
            classifier,
            &mut slot_path,
            &mut roots,
        )?;
    }
    Ok(roots)
}

fn enumerate_param_roots_rec(
    param_idx: usize,
    param_var: &VarIdent,
    cur_typ: &Typ,
    span: &Span,
    owning_module: &Option<Path>,
    classifier: &mut TypeClassifier<'_>,
    slot_path: &mut Vec<FieldStep>,
    out: &mut Vec<RootInfo>,
) -> Result<(), RejectErr> {
    if !classifier.contains_mut(cur_typ).may_contain_mut() {
        return Ok(());
    }

    match &**cur_typ {
        TypX::MutRef(referent) => {
            out.push(RootInfo {
                id: RootId { param_idx, slot_path: slot_path.clone() },
                param_var: param_var.clone(),
                param_spelling: param_var.0.to_string(),
                referent_typ: referent.clone(),
            });
            Ok(())
        }
        _ => {
            // Only direct structs/tuples without Box indirection are valid pointer slots.
            let Some(fields) = classifier.single_variant_fields(cur_typ, false) else {
                return Err(RejectErr::new(
                    format!(
                        "parameter `{}` carries a mutable reference inside unsupported container `{}`",
                        param_var.0,
                        crate::ast_util::typ_to_diagnostic_str(cur_typ)
                    ),
                    span,
                ));
            };
            for (step, ftyp, fmode, fvis) in fields {
                if !classifier.contains_mut(&ftyp).may_contain_mut() {
                    continue;
                }
                if !matches!(fmode, Mode::Exec) {
                    return Err(RejectErr::new(
                        format!(
                            "parameter `{}` carries a mutable reference in non-exec field `{}`",
                            param_var.0, step.field
                        ),
                        span,
                    ));
                }
                if !is_visible_to_or_true(&fvis, owning_module) {
                    return Err(RejectErr::new(
                        format!(
                            "parameter `{}` carries a mutable reference in inaccessible private field `{}`",
                            param_var.0, step.field
                        ),
                        span,
                    ));
                }
                slot_path.push(step);
                enumerate_param_roots_rec(
                    param_idx,
                    param_var,
                    &ftyp,
                    span,
                    owning_module,
                    classifier,
                    slot_path,
                    out,
                )?;
                slot_path.pop();
            }
            Ok(())
        }
    }
}

struct EvalCtx<'a, 'b> {
    all_funs: &'a HashMap<Fun, Function>,
    classifier: &'a mut TypeClassifier<'b>,
    roots: &'a [RootInfo],
    root_typ_map: BTreeMap<RootId, Typ>,
    precision_notes: Vec<PrecisionNote>,
    call_dependencies: BTreeSet<CallDependency>,
}

impl<'a, 'b> EvalCtx<'a, 'b> {
    fn note(&mut self, kind: &str, message: impl Into<String>, span: &Span) {
        let note = PrecisionNote {
            kind: kind.to_string(),
            message: message.into(),
            span_str: span.as_string.to_string(),
            span_id: span.id,
        };
        if !self.precision_notes.contains(&note) {
            self.precision_notes.push(note);
        }
    }

    fn field_opr_to_step(&self, f: &FieldOpr) -> FieldStep {
        let is_tuple = match &f.datatype {
            Dt::Tuple(_) => true,
            Dt::Path(p) => self
                .classifier
                .datatypes()
                .get(p)
                .and_then(|dt| dt.x.variants.first())
                .map(|v| matches!(v.ctor_style, CtorPrintStyle::Tuple | CtorPrintStyle::Parens))
                .unwrap_or(false),
        };
        FieldStep {
            datatype: f.datatype.clone(),
            variant: f.variant.clone(),
            field: f.field.clone(),
            is_tuple,
        }
    }

    fn unknown_slot_map(&self, typ: &Typ) -> SlotMap {
        let mut out = SlotMap::empty();
        let mut path = Vec::new();
        self.fill_unknown_slots_rec(typ, &mut path, &mut out);
        out
    }

    fn fill_unknown_slots_rec(&self, typ: &Typ, path: &mut Vec<FieldStep>, out: &mut SlotMap) {
        match &**typ {
            TypX::MutRef(_) => {
                let mut ts = TargetSet::new();
                ts.insert(Target::Unknown);
                out.slots.insert(path.clone(), ts);
            }
            _ => {
                if let Some(fields) = self.classifier.single_variant_fields(typ, false) {
                    for (step, ftyp, _, _) in fields {
                        path.push(step);
                        self.fill_unknown_slots_rec(&ftyp, path, out);
                        path.pop();
                    }
                } else {
                    let mut ts = TargetSet::new();
                    ts.insert(Target::Unknown);
                    out.slots.insert(path.clone(), ts);
                }
            }
        }
    }

    fn eval_expr(&mut self, expr: &Expr, state: FlowState) -> Result<EvalOutcome, RejectErr> {
        match &expr.x {
            // Pure / spec / proof expressions: no effect on exec roots.
            ExprX::Const(_)
            | ExprX::NullaryOpr(_)
            | ExprX::Fuel(_, _, _)
            | ExprX::RevealString(_)
            | ExprX::RevealByteString(_)
            | ExprX::ExecFnByName(_)
            | ExprX::InvMask(_)
            | ExprX::AtomicUpdateInitDummy
            | ExprX::Nondeterministic
            | ExprX::AssertAssume { .. }
            | ExprX::AssertBy { .. }
            | ExprX::AssertQuery { .. }
            | ExprX::AssertCompute(_, _)
            | ExprX::Quant(_, _, _)
            | ExprX::Closure(_, _)
            | ExprX::Choose { .. }
            | ExprX::Ghost { .. }
            | ExprX::ProofInSpec(_)
            | ExprX::Header(_) => Ok(EvalOutcome::normal(state, SlotMap::empty())),

            ExprX::ConstVar(_, _) | ExprX::StaticVar(_) => {
                if self.classifier.contains_mut(&expr.typ).may_contain_mut() {
                    return Err(RejectErr::new(
                        "const/static containing mutable reference is unsupported",
                        &expr.span,
                    ));
                }
                Ok(EvalOutcome::normal(state, SlotMap::empty()))
            }

            ExprX::Var(v) | ExprX::VarAt(v, _) => {
                let val = if self.classifier.contains_mut(&expr.typ).may_contain_mut() {
                    state
                        .env
                        .get(v)
                        .cloned()
                        .unwrap_or_else(|| self.unknown_slot_map(&expr.typ))
                } else {
                    SlotMap::empty()
                };
                Ok(EvalOutcome::normal(state, val))
            }

            ExprX::ReadPlace(place, _) => {
                let (mut out, res_opt) = self.eval_place(place, state)?;
                if let Some((st, _)) = &mut out.normal {
                    let val = if self.classifier.contains_mut(&expr.typ).may_contain_mut() {
                        match res_opt {
                            Some(PlaceResult::LocalSlot { slots, .. })
                            | Some(PlaceResult::ComputedSlots { slots }) => {
                                if slots.is_empty() {
                                    self.unknown_slot_map(&expr.typ)
                                } else {
                                    slots
                                }
                            }
                            _ => self.unknown_slot_map(&expr.typ),
                        }
                    } else {
                        SlotMap::empty()
                    };
                    let st_owned = st.clone();
                    out.normal = Some((st_owned, val));
                }
                Ok(out)
            }

            ExprX::BorrowMut(place) | ExprX::TwoPhaseBorrowMut(place) => {
                let (mut out, res_opt) = self.eval_place(place, state)?;
                if let Some((st, _)) = &mut out.normal {
                    let (targets, hit_cutoff, cutoff_kind) = match res_opt {
                        Some(PlaceResult::DataTargets { targets, hit_cutoff, cutoff_kind }) => {
                            (targets, hit_cutoff, cutoff_kind)
                        }
                        Some(PlaceResult::LocalSlot { .. })
                        | Some(PlaceResult::ComputedSlots { .. }) => {
                            // Borrowing a pointer slot itself would produce `&mut (&mut T)` or `&mut Handle`,
                            // already rejected by eligibility; reject defensively here too.
                            return Err(RejectErr::new(
                                "mutable borrow of a pointer slot is forbidden",
                                &expr.span,
                            ));
                        }
                        None => (TargetSet::new(), false, None),
                    };

                    if hit_cutoff {
                        let kind = cutoff_kind.unwrap_or(WitnessKind::RecursiveCutoff);
                        let witness = WriteWitness::from_span(
                            kind.clone(),
                            match kind {
                                WitnessKind::ArrayCollapse => {
                                    "mutable element borrow collapsed to containing array"
                                }
                                _ => "mutable borrow at recursive type cutoff marked full",
                            },
                            &expr.span,
                        );
                        st.mark_targets_full(&targets, self.roots, witness);
                    }
                    let st_owned = st.clone();
                    out.normal = Some((st_owned, SlotMap::single_root(targets)));
                }
                Ok(out)
            }

            ExprX::BorrowMutTracked(place) => {
                let (mut out, _) = self.eval_place(place, state)?;
                if let Some((st, _)) = out.normal {
                    out.normal = Some((st, SlotMap::empty()));
                }
                Ok(out)
            }

            ExprX::ImplicitReborrowOrSpecRead(..) => Err(RejectErr::new(
                "unexpected unresolved ImplicitReborrowOrSpecRead in checked VIR",
                &expr.span,
            )),

            ExprX::Assign { place, rhs, op, .. } => {
                // Evaluate RHS first (matches Rust evaluation order).
                let mut out = self.eval_expr(rhs, state)?;
                let Some((st1, rhs_slots)) = out.normal.take() else {
                    return Ok(out);
                };

                if self.classifier.contains_mut(&place.typ).may_contain_mut() {
                    if op.is_some() {
                        return Err(RejectErr::new(
                            "compound assignment on a mutable reference slot is unsupported",
                            &expr.span,
                        ));
                    }
                    let (p_out, p_res) = self.eval_place(place, st1)?;
                    out.merge_exits_from(&p_out);
                    let Some((mut st2, _)) = p_out.normal else {
                        return Ok(out);
                    };
                    match p_res {
                        Some(PlaceResult::LocalSlot { var, slot_path, .. }) => {
                            // Strong update on definite direct pointer slot! Never erase mods.
                            let val_to_store = if rhs_slots.is_empty() {
                                self.unknown_slot_map(&place.typ)
                            } else {
                                rhs_slots
                            };
                            st2.env
                                .entry(var)
                                .or_default()
                                .replace_prefix(&slot_path, &val_to_store);
                            out.normal = Some((st2, SlotMap::empty()));
                            Ok(out)
                        }
                        _ => Err(RejectErr::new(
                            "indirect assignment to a mutable reference slot is rejected",
                            &expr.span,
                        )),
                    }
                } else {
                    let (p_out, p_res) = self.eval_place(place, st1)?;
                    out.merge_exits_from(&p_out);
                    let Some((mut st2, _)) = p_out.normal else {
                        return Ok(out);
                    };
                    if let Some(PlaceResult::DataTargets { targets, hit_cutoff, cutoff_kind }) =
                        p_res
                    {
                        let kind = if hit_cutoff {
                            cutoff_kind.unwrap_or(WitnessKind::DirectWrite)
                        } else {
                            WitnessKind::DirectWrite
                        };
                        let witness =
                            WriteWitness::from_span(kind, "direct assignment", &expr.span);
                        st2.mark_targets_full(&targets, self.roots, witness);
                    }
                    out.normal = Some((st2, SlotMap::empty()));
                    Ok(out)
                }
            }

            ExprX::Ctor(dt, variant, binders, update_tail) => {
                let mut acc_out = EvalOutcome::empty_unreachable();
                let mut cur_state = state;
                let mut evaluated_fields: Vec<(FieldStep, SlotMap)> =
                    Vec::with_capacity(binders.len());

                let is_tuple_style = match dt {
                    Dt::Tuple(_) => true,
                    Dt::Path(p) => self
                        .classifier
                        .datatypes()
                        .get(p)
                        .and_then(|d| d.x.variants.iter().find(|v| v.name == *variant))
                        .map(|v| {
                            matches!(v.ctor_style, CtorPrintStyle::Tuple | CtorPrintStyle::Parens)
                        })
                        .unwrap_or(false),
                };

                for b in binders.iter() {
                    let mut f_out = self.eval_expr(&b.a, cur_state)?;
                    acc_out.merge_exits_from(&f_out);
                    let Some((next_st, f_slots)) = f_out.normal.take() else {
                        return Ok(acc_out);
                    };
                    let step = FieldStep {
                        datatype: dt.clone(),
                        variant: variant.clone(),
                        field: b.name.clone(),
                        is_tuple: is_tuple_style,
                    };
                    evaluated_fields.push((step, f_slots));
                    cur_state = next_st;
                }

                let mut result_slots = if let Some(tail) = update_tail {
                    let (t_out, t_res) = self.eval_place(&tail.place, cur_state)?;
                    acc_out.merge_exits_from(&t_out);
                    let Some((next_st, _)) = t_out.normal else {
                        return Ok(acc_out);
                    };
                    cur_state = next_st;
                    match t_res {
                        Some(PlaceResult::LocalSlot { slots, .. })
                        | Some(PlaceResult::ComputedSlots { slots }) => slots,
                        _ => SlotMap::empty(),
                    }
                } else {
                    SlotMap::empty()
                };

                for (step, f_slots) in evaluated_fields {
                    result_slots.remove_first_step(&step);
                    if !f_slots.is_empty() {
                        result_slots.join_from(&f_slots.prefix(&step));
                    }
                }

                acc_out.normal = Some((cur_state, result_slots));
                Ok(acc_out)
            }

            ExprX::Unary(_, e)
            | ExprX::Old(e)
            | ExprX::ForcePureAndNonProphetic(_, e)
            | ExprX::WithTriggers { body: e, .. }
            | ExprX::AssertAssumeUserDefinedTypeInvariant { expr: e, .. } => {
                let mut out = self.eval_expr(e, state)?;
                if let Some((st, val)) = out.normal {
                    let keep = if self.classifier.contains_mut(&expr.typ).may_contain_mut() {
                        val
                    } else {
                        SlotMap::empty()
                    };
                    out.normal = Some((st, keep));
                }
                Ok(out)
            }

            ExprX::UnaryOpr(opr, e) => {
                let mut out = self.eval_expr(e, state)?;
                if let Some((st, val)) = out.normal {
                    let next_val = match opr {
                        UnaryOpr::Field(f)
                            if self.classifier.contains_mut(&expr.typ).may_contain_mut() =>
                        {
                            let step = self.field_opr_to_step(f);
                            val.project(&step)
                        }
                        _ if self.classifier.contains_mut(&expr.typ).may_contain_mut() => val,
                        _ => SlotMap::empty(),
                    };
                    out.normal = Some((st, next_val));
                }
                Ok(out)
            }

            ExprX::NeverToAny(e) => {
                let mut out = self.eval_expr(e, state)?;
                out.normal = None;
                Ok(out)
            }

            ExprX::Logical(_, lhs, rhs) => {
                let mut out_l = self.eval_expr(lhs, state)?;
                let Some((st_l, _)) = out_l.normal.take() else {
                    return Ok(out_l);
                };
                let out_r = self.eval_expr(rhs, st_l.clone())?;
                out_l.merge_exits_from(&out_r);
                // Short-circuit: either stopped after `lhs` (st_l) or also executed `rhs` (out_r.normal).
                let mut final_st = st_l;
                if let Some((st_r, _)) = out_r.normal {
                    final_st.join_from(&st_r);
                }
                out_l.normal = Some((final_st, SlotMap::empty()));
                Ok(out_l)
            }

            ExprX::Binary(_, lhs, rhs) | ExprX::BinaryOpr(_, lhs, rhs) => {
                let mut out_l = self.eval_expr(lhs, state)?;
                let Some((st_l, _)) = out_l.normal.take() else {
                    return Ok(out_l);
                };
                let mut out_r = self.eval_expr(rhs, st_l)?;
                out_l.merge_exits_from(&out_r);
                out_l.normal = out_r.normal.take().map(|(s, _)| (s, SlotMap::empty()));
                Ok(out_l)
            }

            ExprX::Multi(_, exprs) | ExprX::ArrayLiteral(exprs) => {
                let mut acc = EvalOutcome::empty_unreachable();
                let mut cur_st = state;
                for e in exprs.iter() {
                    let mut e_out = self.eval_expr(e, cur_st)?;
                    acc.merge_exits_from(&e_out);
                    let Some((next_st, _)) = e_out.normal.take() else {
                        return Ok(acc);
                    };
                    cur_st = next_st;
                }
                acc.normal = Some((cur_st, SlotMap::empty()));
                Ok(acc)
            }

            ExprX::If(cond, then_e, else_e) => {
                let mut out_c = self.eval_expr(cond, state)?;
                let Some((st_c, _)) = out_c.normal.take() else {
                    return Ok(out_c);
                };
                let out_t = self.eval_expr(then_e, st_c.clone())?;
                let out_e = match else_e {
                    Some(el) => self.eval_expr(el, st_c)?,
                    None => EvalOutcome::normal(st_c, SlotMap::empty()),
                };
                let mut combined = out_t;
                combined.join_from(&out_e);
                combined.merge_exits_from(&out_c);
                Ok(combined)
            }

            ExprX::Block(stmts, tail) => {
                let mut acc = EvalOutcome::empty_unreachable();
                let mut cur_st = state;
                let mut block_locals: Vec<VarIdent> = Vec::new();

                for stmt in stmts.iter() {
                    let mut s_out = self.eval_stmt(stmt, cur_st, &mut block_locals)?;
                    acc.merge_exits_from(&s_out);
                    let Some((next_st, _)) = s_out.normal.take() else {
                        return Ok(acc);
                    };
                    cur_st = next_st;
                }

                let tail_out = match tail {
                    Some(t) => self.eval_expr(t, cur_st)?,
                    None => EvalOutcome::normal(cur_st, SlotMap::empty()),
                };
                acc.merge_exits_from(&tail_out);
                if let Some((mut final_st, tail_val)) = tail_out.normal {
                    // Export `tail_val` BEFORE dropping block locals from `env`.
                    final_st.remove_vars(&block_locals);
                    acc.normal = Some((final_st, tail_val));
                }
                // Also clean block locals from any loop continues/breaks escaping this block.
                for (_, st) in acc.continues.iter_mut() {
                    st.remove_vars(&block_locals);
                }
                for (_, (st, _)) in acc.breaks.iter_mut() {
                    st.remove_vars(&block_locals);
                }
                Ok(acc)
            }

            ExprX::Match(scrutinee, arms, _) => {
                let (mut out_s, res_opt) = self.eval_place(scrutinee, state)?;
                let Some((st_s, _)) = out_s.normal.take() else {
                    return Ok(out_s);
                };
                let subj = self.place_result_to_pat_subject(res_opt, &scrutinee.typ);

                let mut combined = EvalOutcome::empty_unreachable();
                combined.merge_exits_from(&out_s);

                // `fallthrough` tracks state reaching subsequent arms (including effects of failed guards!).
                let mut fallthrough = st_s;

                for arm in arms.iter() {
                    let mut arm_state = fallthrough.clone();
                    let mut arm_vars = Vec::new();
                    self.bind_pattern(&arm.x.pattern, &subj, &mut arm_state, &mut arm_vars)?;

                    let guard_is_trivially_true =
                        matches!(&arm.x.guard.x, ExprX::Const(Constant::Bool(true)));
                    let mut guard_out = if guard_is_trivially_true {
                        EvalOutcome::normal(arm_state, SlotMap::empty())
                    } else {
                        self.eval_expr(&arm.x.guard, arm_state)?
                    };
                    combined.merge_exits_from(&guard_out);

                    if let Some((guard_st, _)) = guard_out.normal.take() {
                        // If guard is nontrivial, a failed guard still leaves its side effects
                        // visible to subsequent arms!
                        if !guard_is_trivially_true {
                            let mut failed_guard_st = guard_st.clone();
                            failed_guard_st.remove_vars(&arm_vars);
                            fallthrough.join_from(&failed_guard_st);
                        }

                        let mut body_out = self.eval_expr(&arm.x.body, guard_st)?;
                        if let Some((ref mut st, _)) = body_out.normal {
                            st.remove_vars(&arm_vars);
                        }
                        for (_, st) in body_out.continues.iter_mut() {
                            st.remove_vars(&arm_vars);
                        }
                        for (_, (st, _)) in body_out.breaks.iter_mut() {
                            st.remove_vars(&arm_vars);
                        }
                        combined.join_from(&body_out);
                    }
                }

                Ok(combined)
            }

            ExprX::Loop { label, cond, body, source, .. } => {
                match source {
                    LoopSource::BreakableBlock => {
                        let mut body_out = self.eval_expr(body, state)?;
                        let break_exit = body_out.breaks.remove(&label.id);
                        let _ = body_out.continues.remove(&label.id);
                        if let Some((b_st, b_val)) = break_exit {
                            match &mut body_out.normal {
                                Some((s, v)) => {
                                    s.join_from(&b_st);
                                    v.join_from(&b_val);
                                }
                                None => {
                                    body_out.normal = Some((b_st, b_val));
                                }
                            }
                        }
                        Ok(body_out)
                    }
                    LoopSource::Loop => {
                        let entry_state = state;
                        let mut header_state = entry_state.clone();

                        for _iter in 0..MAX_LOOP_ITERATIONS {
                            let mut iter_exits = EvalOutcome::empty_unreachable();

                            // Evaluate loop condition if present (`while cond { body }`).
                            let (body_entry, cond_false_exit) = if let Some(c) = cond {
                                let mut c_out = self.eval_expr(c, header_state.clone())?;
                                iter_exits.merge_exits_from(&c_out);
                                let c_norm = c_out.normal.take().map(|(s, _)| s);
                                (c_norm.clone(), c_norm)
                            } else {
                                (Some(header_state.clone()), None)
                            };

                            let mut back_edge: Option<FlowState> = None;
                            let mut break_exit: Option<(FlowState, SlotMap)> = None;

                            if let Some(b_in) = body_entry {
                                let mut b_out = self.eval_expr(body, b_in)?;
                                break_exit = b_out.breaks.remove(&label.id);
                                let cont_st = b_out.continues.remove(&label.id);
                                iter_exits.merge_exits_from(&b_out);

                                if let Some((st, _)) = b_out.normal {
                                    back_edge = Some(st);
                                }
                                if let Some(cs) = cont_st {
                                    match &mut back_edge {
                                        Some(be) => be.join_from(&cs),
                                        None => back_edge = Some(cs),
                                    }
                                }
                            }

                            let mut next_header = entry_state.clone();
                            if let Some(be) = back_edge {
                                next_header.join_from(&be);
                            }

                            if next_header.semantically_eq(&header_state) {
                                // Fixed point reached! Assemble loop exit outcome.
                                let mut loop_out = EvalOutcome::empty_unreachable();
                                loop_out.merge_exits_from(&iter_exits);
                                if let Some(c_st) = cond_false_exit {
                                    loop_out.normal = Some((c_st, SlotMap::empty()));
                                }
                                if let Some((b_st, b_val)) = break_exit {
                                    match &mut loop_out.normal {
                                        Some((s, v)) => {
                                            s.join_from(&b_st);
                                            v.join_from(&b_val);
                                        }
                                        None => {
                                            loop_out.normal = Some((b_st, b_val));
                                        }
                                    }
                                }
                                return Ok(loop_out);
                            }

                            header_state = next_header;
                        }

                        // Never emit frames from an unfinished loop solution!
                        Err(RejectErr::new(
                            "loop fixed-point analysis did not stabilize within iteration budget",
                            &expr.span,
                        ))
                    }
                }
            }

            ExprX::Return(opt_e) => {
                let mut out = match opt_e {
                    Some(e) => self.eval_expr(e, state)?,
                    None => EvalOutcome::normal(state, SlotMap::empty()),
                };
                if let Some((st, _)) = out.normal.take() {
                    match &mut out.returned {
                        Some(r) => r.join_from(&st),
                        None => out.returned = Some(st),
                    }
                }
                Ok(out)
            }

            ExprX::BreakOrContinue { label, is_break, value } => {
                let mut out = match value {
                    Some(e) => self.eval_expr(e, state)?,
                    None => EvalOutcome::normal(state, SlotMap::empty()),
                };
                if let Some((st, val)) = out.normal.take() {
                    if *is_break {
                        match out.breaks.get_mut(&label.id) {
                            Some((s, v)) => {
                                s.join_from(&st);
                                v.join_from(&val);
                            }
                            None => {
                                out.breaks.insert(label.id, (st, val));
                            }
                        }
                    } else {
                        match out.continues.get_mut(&label.id) {
                            Some(s) => s.join_from(&st),
                            None => {
                                out.continues.insert(label.id, st);
                            }
                        }
                    }
                }
                Ok(out)
            }

            ExprX::EvalAndResolve(e, _res) => self.eval_expr(e, state),

            ExprX::MatchGuardFreeze(_, e) => self.eval_expr(e, state),

            ExprX::Call { target, args, post_args, body } => {
                self.eval_call(expr, target, args, post_args, body, state)
            }

            ExprX::NonSpecClosure { body: closure_body, .. } => {
                // Check if the closure captures any live mutable-reference variable from `state.env`.
                let free_vars = referenced_vars_expr(closure_body);
                let mut st = state;
                let mut captured_any = false;
                for v in &free_vars {
                    if let Some(slots) = st.env.get(v).cloned() {
                        captured_any = true;
                        let witness = WriteWitness::from_span(
                            WitnessKind::UnmodeledEffect,
                            format!("closure captures mutable-reference binding `{}`", v.0),
                            &expr.span,
                        );
                        st.mark_targets_full(&slots.all_targets(), self.roots, witness);
                    }
                }
                if captured_any {
                    self.note(
                        "closure_capture",
                        "conservatively invalidated mutable references captured by closure",
                        &expr.span,
                    );
                }
                Ok(EvalOutcome::normal(st, SlotMap::empty()))
            }

            ExprX::OpenInvariant(_, _, _, _, _)
            | ExprX::TryOpenAtomicUpdate(_, _, _)
            | ExprX::Atomically(_, _, _)
            | ExprX::Update(_)
            | ExprX::AirStmt(_)
            | ExprX::Await(_)
            | ExprX::ShrRefStructWrap(..) => {
                let mut st = state;
                let witness = WriteWitness::from_span(
                    WitnessKind::UnmodeledEffect,
                    "unmodeled atomic/invariant/async effect invalidated all roots",
                    &expr.span,
                );
                st.mark_all_roots_full(self.roots, witness);
                self.note(
                    "unmodeled_effect",
                    "encountered unmodeled atomic/invariant/air/async construct; invalidated all roots",
                    &expr.span,
                );
                Ok(EvalOutcome::normal(st, SlotMap::empty()))
            }
        }
    }

    fn eval_call(
        &mut self,
        call_expr: &Expr,
        target: &CallTarget,
        args: &[Expr],
        post_args: &Option<Expr>,
        body: &Option<Expr>,
        state: FlowState,
    ) -> Result<EvalOutcome, RejectErr> {
        // 1. Evaluate all arguments in left-to-right order.
        let mut acc = EvalOutcome::empty_unreachable();
        let mut cur_st = state;
        let mut arg_slots: Vec<SlotMap> = Vec::with_capacity(args.len());

        for arg in args.iter() {
            let mut a_out = self.eval_expr(arg, cur_st)?;
            acc.merge_exits_from(&a_out);
            let Some((next_st, a_slots)) = a_out.normal.take() else {
                return Ok(acc);
            };
            arg_slots.push(a_slots);
            cur_st = next_st;
        }

        if let Some(pa) = post_args {
            let mut pa_out = self.eval_expr(pa, cur_st)?;
            acc.merge_exits_from(&pa_out);
            let Some((next_st, _)) = pa_out.normal.take() else {
                return Ok(acc);
            };
            cur_st = next_st;
        }

        // Atomic call body (`atomically |update| { ... }`): unmodeled effect.
        if body.is_some() {
            let witness = WriteWitness::from_span(
                WitnessKind::UnmodeledEffect,
                "atomic call body invalidated all roots",
                &call_expr.span,
            );
            cur_st.mark_all_roots_full(self.roots, witness);
            self.note(
                "atomic_call",
                "atomic call body is unmodeled; invalidated all roots",
                &call_expr.span,
            );
            acc.normal = Some((cur_st, SlotMap::empty()));
            return Ok(acc);
        }

        // 2. Determine resolved callee.
        let resolved_fun: Option<&Fun> = match target {
            CallTarget::Fun(CallTargetKind::Static, fun, ..) => Some(fun),
            CallTarget::Fun(CallTargetKind::DynamicResolved { resolved, .. }, ..) => {
                Some(resolved)
            }
            CallTarget::Fun(CallTargetKind::ProofFn(..), ..)
            | CallTarget::FnSpec(_)
            | CallTarget::BuiltinSpecFun(..) => {
                // Spec/proof call cannot mutate exec roots.
                acc.normal = Some((cur_st, SlotMap::empty()));
                return Ok(acc);
            }
            CallTarget::Fun(
                CallTargetKind::Dynamic | CallTargetKind::ExternalTraitDefault,
                ..,
            )
            | CallTarget::AssumeExternal => None,
        };

        // 3. Apply callee contract if resolved, otherwise conservatively invalidate mutable actuals.
        if let Some(callee_fun) = resolved_fun {
            if let Some(callee) = self.all_funs.get(callee_fun) {
                if !matches!(callee.x.mode, Mode::Exec) {
                    acc.normal = Some((cur_st, SlotMap::empty()));
                    return Ok(acc);
                }

                // Special case: diverging call (returns `!`): control never continues after call.
                let diverges = matches!(
                    &*callee.x.outer_ret.x.typ,
                    TypX::Decorate(crate::ast::TypDecoration::Never, _, _)
                );

                let callee_frames = extract_contract_frames(callee, self.classifier);
                let callee_name = path_as_friendly_rust_name(&callee_fun.path);
                let mut used_clause_strs: BTreeSet<String> = BTreeSet::new();

                for (arg_idx, (arg_expr, slots)) in args.iter().zip(arg_slots.iter()).enumerate() {
                    if !self.classifier.contains_mut(&arg_expr.typ).may_contain_mut() {
                        continue;
                    }
                    if slots.is_empty() {
                        let witness = WriteWitness::from_span(
                            WitnessKind::UnknownOrigin,
                            format!(
                                "call `{}` received mutable argument {} with unknown origin",
                                callee_name, arg_idx
                            ),
                            &call_expr.span,
                        );
                        cur_st.mark_all_roots_full(self.roots, witness);
                        continue;
                    }

                    let param_spelling = callee
                        .x
                        .params
                        .get(arg_idx)
                        .map(|p| p.x.name.0.to_string())
                        .unwrap_or_else(|| format!("arg{}", arg_idx));

                    for (slot_path, targets) in &slots.slots {
                        let preserved_for_slot: Vec<Vec<FieldStep>> = callee_frames
                            .iter()
                            .filter(|fk| fk.param_idx == arg_idx && fk.slot_path == *slot_path)
                            .map(|fk| fk.referent_path.clone())
                            .collect();

                        let witness = WriteWitness::from_span(
                            WitnessKind::CallUnconstrained,
                            format!("unconstrained by call to `{}`", callee_name),
                            &call_expr.span,
                        );

                        for target in targets {
                            match target {
                                Target::Local => {}
                                Target::Unknown => {
                                    cur_st.mark_all_roots_full(self.roots, witness.clone());
                                }
                                Target::Root { root, path, collapsed } => {
                                    if *collapsed {
                                        cur_st
                                            .mods
                                            .entry(root.clone())
                                            .or_default()
                                            .mark_full(path, witness.clone());
                                    } else {
                                        let root_typ = self.root_typ_map[root].clone();
                                        let mod_node = cur_st.mods.entry(root.clone()).or_default();
                                        let used = apply_preserved_complement(
                                            mod_node,
                                            &root_typ,
                                            path,
                                            &preserved_for_slot,
                                            &witness,
                                            self.classifier,
                                        );
                                        for u_ref in used {
                                            let fk = FrameKey {
                                                param_idx: arg_idx,
                                                slot_path: slot_path.clone(),
                                                referent_path: u_ref,
                                            };
                                            used_clause_strs
                                                .insert(fk.render_clause(&param_spelling));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }

                if !used_clause_strs.is_empty() {
                    self.call_dependencies.insert(CallDependency {
                        callee: callee_name,
                        call_span_str: call_expr.span.as_string.to_string(),
                        call_span_id: call_expr.span.id,
                        used_clauses: used_clause_strs.into_iter().collect(),
                    });
                }

                if diverges {
                    acc.normal = None;
                } else {
                    acc.normal = Some((cur_st, SlotMap::empty()));
                }
                return Ok(acc);
            }
        }

        // Unresolved / external / dynamic / closure call:
        let target_desc = match target {
            CallTarget::Fun(_, fun, ..) => path_as_friendly_rust_name(&fun.path),
            _ => "<unresolved>".to_string(),
        };
        let witness = WriteWitness::from_span(
            WitnessKind::UnresolvedCall,
            format!("unresolved or external call `{}`", target_desc),
            &call_expr.span,
        );

        // Check if any argument is an opaque callback/closure/trait object that could hold hidden captures.
        let has_opaque_callback = args.iter().any(|a| {
            matches!(
                &*undecorate_typ(&a.typ),
                TypX::AnonymousClosure(..) | TypX::Dyn(..) | TypX::TypParam(_)
            )
        });
        if has_opaque_callback {
            cur_st.mark_all_roots_full(self.roots, witness);
            self.note(
                "opaque_callback",
                format!(
                    "unresolved call `{}` may invoke an opaque callback; invalidated all roots",
                    target_desc
                ),
                &call_expr.span,
            );
        } else {
            let mut invalidated_any = false;
            for (arg_expr, slots) in args.iter().zip(arg_slots.iter()) {
                if self.classifier.contains_mut(&arg_expr.typ).may_contain_mut() {
                    invalidated_any = true;
                    if slots.is_empty() {
                        cur_st.mark_all_roots_full(self.roots, witness.clone());
                    } else {
                        cur_st.mark_targets_full(&slots.all_targets(), self.roots, witness.clone());
                    }
                }
            }
            if invalidated_any {
                self.note(
                    "unresolved_call",
                    format!(
                        "no usable contract for call `{}`; invalidated its mutable arguments",
                        target_desc
                    ),
                    &call_expr.span,
                );
            }
        }

        acc.normal = Some((cur_st, SlotMap::empty()));
        Ok(acc)
    }

    fn eval_stmt(
        &mut self,
        stmt: &Stmt,
        state: FlowState,
        block_locals: &mut Vec<VarIdent>,
    ) -> Result<EvalOutcome, RejectErr> {
        match &stmt.x {
            StmtX::Expr(e) => self.eval_expr(e, state),
            StmtX::Decl { pattern, mode, init, els, .. } => {
                if matches!(mode, Some((Mode::Spec | Mode::Proof, _))) {
                    return Ok(EvalOutcome::normal(state, SlotMap::empty()));
                }

                let mut out = EvalOutcome::empty_unreachable();
                let (mut cur_st, subj_opt) = if let Some(init_place) = init {
                    let (mut p_out, p_res) = self.eval_place(init_place, state)?;
                    out.merge_exits_from(&p_out);
                    let Some((st, _)) = p_out.normal.take() else {
                        return Ok(out);
                    };
                    let subj = self.place_result_to_pat_subject(p_res, &init_place.typ);
                    (st, Some(subj))
                } else {
                    (state, None)
                };

                if let Some(else_expr) = els {
                    let e_out = self.eval_expr(else_expr, cur_st.clone())?;
                    out.merge_exits_from(&e_out);
                }

                if let Some(subj) = subj_opt {
                    self.bind_pattern(pattern, &subj, &mut cur_st, block_locals)?;
                } else {
                    // Uninitialized declaration (`let mut r;`): just record local names for scope cleanup.
                    collect_pattern_vars(pattern, block_locals);
                }

                out.normal = Some((cur_st, SlotMap::empty()));
                Ok(out)
            }
        }
    }

    fn eval_place(
        &mut self,
        place: &Place,
        state: FlowState,
    ) -> Result<(EvalOutcome, Option<PlaceResult>), RejectErr> {
        match &place.x {
            PlaceX::Local(var) => {
                let res = if self.classifier.contains_mut(&place.typ).may_contain_mut() {
                    let slots = state.env.get(var).cloned().unwrap_or_default();
                    PlaceResult::LocalSlot { var: var.clone(), slot_path: vec![], slots }
                } else {
                    let mut targets = TargetSet::new();
                    targets.insert(Target::Local);
                    PlaceResult::DataTargets { targets, hit_cutoff: false, cutoff_kind: None }
                };
                Ok((EvalOutcome::normal(state, SlotMap::empty()), Some(res)))
            }

            PlaceX::Temporary(e) => {
                let mut out = self.eval_expr(e, state)?;
                let Some((st, val_slots)) = out.normal.take() else {
                    return Ok((out, None));
                };
                let res = if self.classifier.contains_mut(&place.typ).may_contain_mut() {
                    PlaceResult::ComputedSlots { slots: val_slots }
                } else {
                    let mut targets = TargetSet::new();
                    targets.insert(Target::Local);
                    PlaceResult::DataTargets { targets, hit_cutoff: false, cutoff_kind: None }
                };
                out.normal = Some((st, SlotMap::empty()));
                Ok((out, Some(res)))
            }

            PlaceX::WithExpr(e, inner_place) => {
                let mut e_out = self.eval_expr(e, state)?;
                let Some((st1, _)) = e_out.normal.take() else {
                    return Ok((e_out, None));
                };
                let (mut p_out, p_res) = self.eval_place(inner_place, st1)?;
                e_out.merge_exits_from(&p_out);
                e_out.normal = p_out.normal.take();
                Ok((e_out, p_res))
            }

            PlaceX::ModeUnwrap(inner_place, _) => {
                let (out, _) = self.eval_place(inner_place, state)?;
                let mut targets = TargetSet::new();
                targets.insert(Target::Local);
                Ok((
                    out,
                    Some(PlaceResult::DataTargets {
                        targets,
                        hit_cutoff: false,
                        cutoff_kind: None,
                    }),
                ))
            }

            PlaceX::UserDefinedTypInvariantObligation(inner_place, _) => {
                self.eval_place(inner_place, state)
            }

            PlaceX::DerefMut(inner_place) => {
                let (out, inner_res) = self.eval_place(inner_place, state)?;
                if out.normal.is_none() {
                    return Ok((out, None));
                }
                let targets = match inner_res {
                    Some(PlaceResult::LocalSlot { slots, .. })
                    | Some(PlaceResult::ComputedSlots { slots }) => match slots.root_targets() {
                        Some(ts) if !ts.is_empty() => ts.clone(),
                        _ => {
                            let mut ts = TargetSet::new();
                            ts.insert(Target::Unknown);
                            ts
                        }
                    },
                    _ => {
                        let mut ts = TargetSet::new();
                        ts.insert(Target::Unknown);
                        ts
                    }
                };
                Ok((
                    out,
                    Some(PlaceResult::DataTargets {
                        targets,
                        hit_cutoff: false,
                        cutoff_kind: None,
                    }),
                ))
            }

            PlaceX::Field(field_opr, base_place) => {
                let (out, base_res) = self.eval_place(base_place, state)?;
                if out.normal.is_none() {
                    return Ok((out, None));
                }
                let step = self.field_opr_to_step(field_opr);
                let field_has_mut = self.classifier.contains_mut(&place.typ).may_contain_mut();
                let is_variant_or_union =
                    field_opr.get_variant || !matches!(field_opr.check, VariantCheck::None);

                match base_res {
                    Some(PlaceResult::LocalSlot { var, mut slot_path, slots }) => {
                        if is_variant_or_union {
                            if field_has_mut {
                                return Err(RejectErr::new(
                                    "mutable reference inside enum/union field is unsupported",
                                    &place.span,
                                ));
                            }
                            let mut targets = TargetSet::new();
                            targets.insert(Target::Local);
                            return Ok((
                                out,
                                Some(PlaceResult::DataTargets {
                                    targets,
                                    hit_cutoff: false,
                                    cutoff_kind: None,
                                }),
                            ));
                        }
                        if field_has_mut {
                            slot_path.push(step.clone());
                            Ok((
                                out,
                                Some(PlaceResult::LocalSlot {
                                    var,
                                    slot_path,
                                    slots: slots.project(&step),
                                }),
                            ))
                        } else {
                            let mut targets = TargetSet::new();
                            targets.insert(Target::Local);
                            Ok((
                                out,
                                Some(PlaceResult::DataTargets {
                                    targets,
                                    hit_cutoff: false,
                                    cutoff_kind: None,
                                }),
                            ))
                        }
                    }
                    Some(PlaceResult::ComputedSlots { slots }) => {
                        if is_variant_or_union && field_has_mut {
                            return Err(RejectErr::new(
                                "mutable reference inside enum/union field is unsupported",
                                &place.span,
                            ));
                        }
                        if field_has_mut {
                            Ok((out, Some(PlaceResult::ComputedSlots { slots: slots.project(&step) })))
                        } else {
                            let mut targets = TargetSet::new();
                            targets.insert(Target::Local);
                            Ok((
                                out,
                                Some(PlaceResult::DataTargets {
                                    targets,
                                    hit_cutoff: false,
                                    cutoff_kind: None,
                                }),
                            ))
                        }
                    }
                    Some(PlaceResult::DataTargets { targets, hit_cutoff, cutoff_kind }) => {
                        let mut new_targets = TargetSet::new();
                        let mut new_cutoff = hit_cutoff;
                        let mut new_kind = cutoff_kind;

                        for t in targets {
                            match t {
                                Target::Local => {
                                    new_targets.insert(Target::Local);
                                }
                                Target::Unknown => {
                                    new_targets.insert(Target::Unknown);
                                }
                                Target::Root { root, path, collapsed } => {
                                    if collapsed {
                                        new_targets.insert(Target::Root {
                                            root,
                                            path,
                                            collapsed: true,
                                        });
                                    } else if is_variant_or_union {
                                        // Union or enum variant projection: collapse to containing enum/union.
                                        let is_rec = self
                                            .classifier
                                            .named_datatype_path(&place.typ)
                                            .map(|p| self.classifier.is_recursive_datatype(&p))
                                            .unwrap_or(false);
                                        if is_rec {
                                            new_cutoff = true;
                                            new_kind.get_or_insert(WitnessKind::RecursiveCutoff);
                                        }
                                        new_targets.insert(Target::Root {
                                            root,
                                            path,
                                            collapsed: true,
                                        });
                                    } else {
                                        let root_typ = &self.root_typ_map[&root];
                                        let mut ext = path;
                                        ext.push(step.clone());
                                        let norm =
                                            normalize_referent_path(root_typ, &ext, self.classifier);
                                        if norm.hit_cutoff {
                                            new_cutoff = true;
                                            new_kind.get_or_insert(WitnessKind::RecursiveCutoff);
                                        }
                                        new_targets.insert(Target::Root {
                                            root,
                                            path: norm.path,
                                            collapsed: norm.hit_cutoff,
                                        });
                                    }
                                }
                            }
                        }

                        Ok((
                            out,
                            Some(PlaceResult::DataTargets {
                                targets: new_targets,
                                hit_cutoff: new_cutoff,
                                cutoff_kind: new_kind,
                            }),
                        ))
                    }
                    None => Ok((out, None)),
                }
            }

            PlaceX::Index(base_place, idx_expr, ..) => {
                if self.classifier.contains_mut(&place.typ).may_contain_mut() {
                    return Err(RejectErr::new(
                        "indexing into array/slice of mutable references is outside supported pointer slots",
                        &place.span,
                    ));
                }
                let (mut b_out, b_res) = self.eval_place(base_place, state)?;
                let Some((st1, _)) = b_out.normal.take() else {
                    return Ok((b_out, None));
                };
                let mut i_out = self.eval_expr(idx_expr, st1)?;
                b_out.merge_exits_from(&i_out);
                let Some((st2, _)) = i_out.normal.take() else {
                    return Ok((b_out, None));
                };
                b_out.normal = Some((st2, SlotMap::empty()));

                // Collapse indexed access to the containing array/slice!
                let collapsed_targets = match b_res {
                    Some(PlaceResult::DataTargets { targets, .. }) => targets
                        .into_iter()
                        .map(|t| match t {
                            Target::Root { root, path, .. } => {
                                Target::Root { root, path, collapsed: true }
                            }
                            other => other,
                        })
                        .collect(),
                    _ => {
                        let mut ts = TargetSet::new();
                        ts.insert(Target::Local);
                        ts
                    }
                };
                Ok((
                    b_out,
                    Some(PlaceResult::DataTargets {
                        targets: collapsed_targets,
                        hit_cutoff: true,
                        cutoff_kind: Some(WitnessKind::ArrayCollapse),
                    }),
                ))
            }
        }
    }

    fn place_result_to_pat_subject(&self, res: Option<PlaceResult>, typ: &Typ) -> PatSubject {
        match res {
            Some(PlaceResult::LocalSlot { slots, .. })
            | Some(PlaceResult::ComputedSlots { slots }) => {
                PatSubject { slots, place_targets: None, typ: typ.clone() }
            }
            Some(PlaceResult::DataTargets { targets, .. }) => PatSubject {
                slots: SlotMap::empty(),
                place_targets: Some(targets),
                typ: typ.clone(),
            },
            None => PatSubject { slots: SlotMap::empty(), place_targets: None, typ: typ.clone() },
        }
    }

    /// Shared pattern binder for `StmtX::Decl` and `ExprX::Match`.
    fn bind_pattern(
        &mut self,
        pat: &Pattern,
        subj: &PatSubject,
        state: &mut FlowState,
        bound_vars: &mut Vec<VarIdent>,
    ) -> Result<(), RejectErr> {
        match &pat.x {
            PatternX::Wildcard | PatternX::Expr(_) | PatternX::Range(_, _) => Ok(()),

            PatternX::Var(binding) => self.bind_var(binding, subj, state, bound_vars, &pat.span),

            PatternX::Binding { binding, sub_pat } => {
                self.bind_var(binding, subj, state, bound_vars, &pat.span)?;
                self.bind_pattern(sub_pat, subj, state, bound_vars)
            }

            PatternX::MutRef(sub_pat) => {
                // Matching `&mut T` against `MutRef(sub_pat)` dereferences the mutable reference!
                let targets = match subj.slots.root_targets() {
                    Some(ts) if !ts.is_empty() => ts.clone(),
                    _ => {
                        let mut ts = TargetSet::new();
                        ts.insert(Target::Unknown);
                        ts
                    }
                };
                let deref_typ = match &*undecorate_typ(&subj.typ) {
                    TypX::MutRef(inner) => inner.clone(),
                    _ => sub_pat.typ.clone(),
                };
                let sub_subj = PatSubject {
                    slots: SlotMap::empty(),
                    place_targets: Some(targets),
                    typ: deref_typ,
                };
                self.bind_pattern(sub_pat, &sub_subj, state, bound_vars)
            }

            PatternX::ImmutRef(sub_pat) => {
                // Shared ref cannot bind `ByRef::MutRef` or move out `&mut` slots.
                if self.classifier.contains_mut(&sub_pat.typ).may_contain_mut() {
                    return Err(RejectErr::new(
                        "pattern matching mutable reference behind shared reference is unsupported",
                        &pat.span,
                    ));
                }
                let sub_subj = PatSubject {
                    slots: SlotMap::empty(),
                    place_targets: None,
                    typ: sub_pat.typ.clone(),
                };
                self.bind_pattern(sub_pat, &sub_subj, state, bound_vars)
            }

            PatternX::Constructor(dt, variant, binders) => {
                let is_single_variant_struct_or_tuple =
                    self.classifier.single_variant_fields(&subj.typ, true).is_some();
                let is_tuple_style = match dt {
                    Dt::Tuple(_) => true,
                    Dt::Path(p) => self
                        .classifier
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

                    if !is_single_variant_struct_or_tuple {
                        // Enum/union pattern:
                        // If matching an enum that contains `&mut` by value, reject!
                        if !subj.slots.is_empty()
                            && self.classifier.contains_mut(&b.a.typ).may_contain_mut()
                        {
                            return Err(RejectErr::new(
                                "destructuring mutable reference stored inside enum/union is unsupported",
                                &b.a.span,
                            ));
                        }
                        // For reference-free enum data matched via `&mut` (e.g., `Some(ref mut x)`),
                        // keep `place_targets` at the containing enum (collapsed if recursive!).
                        let next_targets = subj.place_targets.as_ref().map(|ts| {
                            let is_rec_child = self
                                .classifier
                                .named_datatype_path(&b.a.typ)
                                .map(|p| self.classifier.is_recursive_datatype(&p))
                                .unwrap_or(false);
                            if is_rec_child {
                                // Mutable borrow into a recursive enum child hits cutoff!
                                let witness = WriteWitness::from_span(
                                    WitnessKind::RecursiveCutoff,
                                    "mutable pattern binding into recursive enum child",
                                    &b.a.span,
                                );
                                if pattern_has_mut_ref_binding(&b.a) {
                                    state.mark_targets_full(ts, self.roots, witness);
                                }
                            }
                            ts.iter()
                                .map(|t| match t {
                                    Target::Root { root, path, .. } => {
                                        Target::Root { root: root.clone(), path: path.clone(), collapsed: true }
                                    }
                                    other => other.clone(),
                                })
                                .collect()
                        });
                        let sub_subj = PatSubject {
                            slots: SlotMap::empty(),
                            place_targets: next_targets,
                            typ: b.a.typ.clone(),
                        };
                        self.bind_pattern(&b.a, &sub_subj, state, bound_vars)?;
                    } else {
                        // Single-variant struct or tuple!
                        let next_slots = subj.slots.project(&step);
                        let field_typ = self
                            .classifier
                            .field_type(&subj.typ, &step, true)
                            .map(|(t, _, _)| t)
                            .unwrap_or_else(|| b.a.typ.clone());
                        let next_targets = subj.place_targets.as_ref().map(|ts| {
                            let mut projected = TargetSet::new();
                            let mut hit_rec = false;
                            for t in ts {
                                match t {
                                    Target::Local => {
                                        projected.insert(Target::Local);
                                    }
                                    Target::Unknown => {
                                        projected.insert(Target::Unknown);
                                    }
                                    Target::Root { root, path, collapsed } => {
                                        if *collapsed {
                                            projected.insert(Target::Root {
                                                root: root.clone(),
                                                path: path.clone(),
                                                collapsed: true,
                                            });
                                        } else {
                                            let root_typ = &self.root_typ_map[root];
                                            let mut ext = path.clone();
                                            ext.push(step.clone());
                                            let norm = normalize_referent_path(
                                                root_typ,
                                                &ext,
                                                self.classifier,
                                            );
                                            if norm.hit_cutoff {
                                                hit_rec = true;
                                            }
                                            projected.insert(Target::Root {
                                                root: root.clone(),
                                                path: norm.path,
                                                collapsed: norm.hit_cutoff,
                                            });
                                        }
                                    }
                                }
                            }
                            if hit_rec && pattern_has_mut_ref_binding(&b.a) {
                                let witness = WriteWitness::from_span(
                                    WitnessKind::RecursiveCutoff,
                                    "mutable pattern binding at recursive type cutoff",
                                    &b.a.span,
                                );
                                state.mark_targets_full(&projected, self.roots, witness);
                            }
                            projected
                        });

                        let sub_subj = PatSubject {
                            slots: next_slots,
                            place_targets: next_targets,
                            typ: field_typ,
                        };
                        self.bind_pattern(&b.a, &sub_subj, state, bound_vars)?;
                    }
                }
                Ok(())
            }

            PatternX::Slice(pats) => {
                if !subj.slots.is_empty() {
                    return Err(RejectErr::new(
                        "slice/array pattern over mutable-reference slots is unsupported",
                        &pat.span,
                    ));
                }
                let collapsed_targets = subj.place_targets.as_ref().map(|ts| {
                    let collapsed: TargetSet = ts
                        .iter()
                        .map(|t| match t {
                            Target::Root { root, path, .. } => {
                                Target::Root { root: root.clone(), path: path.clone(), collapsed: true }
                            }
                            other => other.clone(),
                        })
                        .collect();
                    if pats.iter().any(pattern_has_mut_ref_binding) {
                        let witness = WriteWitness::from_span(
                            WitnessKind::ArrayCollapse,
                            "mutable binding in slice/array pattern collapsed to array",
                            &pat.span,
                        );
                        state.mark_targets_full(&collapsed, self.roots, witness);
                    }
                    collapsed
                });
                for p in pats.iter() {
                    let sub_subj = PatSubject {
                        slots: SlotMap::empty(),
                        place_targets: collapsed_targets.clone(),
                        typ: p.typ.clone(),
                    };
                    self.bind_pattern(p, &sub_subj, state, bound_vars)?;
                }
                Ok(())
            }

            PatternX::Or(p1, p2) => {
                // Join origins from BOTH alternatives of an or-pattern!
                let mut st1 = state.clone();
                let mut st2 = state.clone();
                let mut vars1 = Vec::new();
                let mut vars2 = Vec::new();
                self.bind_pattern(p1, subj, &mut st1, &mut vars1)?;
                self.bind_pattern(p2, subj, &mut st2, &mut vars2)?;
                st1.join_from(&st2);
                *state = st1;
                bound_vars.extend(vars1);
                for v in vars2 {
                    if !bound_vars.contains(&v) {
                        bound_vars.push(v);
                    }
                }
                Ok(())
            }
        }
    }

    fn bind_var(
        &mut self,
        binding: &PatternBinding,
        subj: &PatSubject,
        state: &mut FlowState,
        bound_vars: &mut Vec<VarIdent>,
        span: &Span,
    ) -> Result<(), RejectErr> {
        bound_vars.push(binding.name.clone());
        match binding.by_ref {
            ByRef::No => {
                if self.classifier.contains_mut(&binding.typ).may_contain_mut() {
                    let slots = if subj.slots.is_empty() {
                        // Cannot bound origins of a mutable-reference binding -> reject!
                        return Err(RejectErr::new(
                            format!(
                                "cannot bound origins of mutable-reference pattern binding `{}`",
                                binding.name.0
                            ),
                            span,
                        ));
                    } else {
                        subj.slots.clone()
                    };
                    state.env.insert(binding.name.clone(), slots);
                }
                Ok(())
            }
            ByRef::MutRef => {
                // `ref mut x`: creates `&mut` pointing to `subj.place_targets`!
                let targets = match &subj.place_targets {
                    Some(ts) if !ts.is_empty() => ts.clone(),
                    _ => {
                        return Err(RejectErr::new(
                            format!(
                                "cannot bound target place of `ref mut` binding `{}`",
                                binding.name.0
                            ),
                            span,
                        ));
                    }
                };
                state.env.insert(binding.name.clone(), SlotMap::single_root(targets));
                Ok(())
            }
            ByRef::ImmutRef => {
                // Shared reference cannot mutate through `binding`.
                Ok(())
            }
        }
    }
}

fn collect_pattern_vars(pat: &Pattern, out: &mut Vec<VarIdent>) {
    match &pat.x {
        PatternX::Wildcard | PatternX::Expr(_) | PatternX::Range(_, _) => {}
        PatternX::Var(b) => out.push(b.name.clone()),
        PatternX::Binding { binding, sub_pat } => {
            out.push(binding.name.clone());
            collect_pattern_vars(sub_pat, out);
        }
        PatternX::Constructor(_, _, binders) => {
            for b in binders.iter() {
                collect_pattern_vars(&b.a, out);
            }
        }
        PatternX::Or(p1, p2) => {
            collect_pattern_vars(p1, out);
            collect_pattern_vars(p2, out);
        }
        PatternX::MutRef(p) | PatternX::ImmutRef(p) => collect_pattern_vars(p, out),
        PatternX::Slice(ps) => {
            for p in ps.iter() {
                collect_pattern_vars(p, out);
            }
        }
    }
}

fn pattern_has_mut_ref_binding(pat: &Pattern) -> bool {
    match &pat.x {
        PatternX::Wildcard | PatternX::Expr(_) | PatternX::Range(_, _) => false,
        PatternX::Var(b) => matches!(b.by_ref, ByRef::MutRef),
        PatternX::Binding { binding, sub_pat } => {
            matches!(binding.by_ref, ByRef::MutRef) || pattern_has_mut_ref_binding(sub_pat)
        }
        PatternX::Constructor(_, _, binders) => {
            binders.iter().any(|b| pattern_has_mut_ref_binding(&b.a))
        }
        PatternX::Or(p1, p2) => {
            pattern_has_mut_ref_binding(p1) || pattern_has_mut_ref_binding(p2)
        }
        PatternX::MutRef(p) | PatternX::ImmutRef(p) => pattern_has_mut_ref_binding(p),
        PatternX::Slice(ps) => ps.iter().any(pattern_has_mut_ref_binding),
    }
}
