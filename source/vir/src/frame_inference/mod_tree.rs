use crate::ast::{Mode, Path, Typ, TypX};
use crate::ast_util::is_visible_to_opt;
use crate::frame_inference::types::{FieldStep, TypeClassifier, is_unit_typ};
use crate::messages::Span;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashSet};

/// Diagnostic witness recording why a path was marked modified.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct WriteWitness {
    pub kind: WitnessKind,
    pub detail: String,
    pub span_str: String,
    pub span_id: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum WitnessKind {
    DirectWrite,
    CallUnconstrained,
    UnresolvedCall,
    ArrayCollapse,
    RecursiveCutoff,
    UnknownOrigin,
    UnmodeledEffect,
}

impl WriteWitness {
    pub fn from_span(kind: WitnessKind, detail: impl Into<String>, span: &Span) -> Self {
        Self {
            kind,
            detail: detail.into(),
            span_str: span.as_string.to_string(),
            span_id: span.id,
        }
    }
}

/// Modification tree for one original incoming mutable-reference root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModNode {
    /// Entire subtree is untouched (logical value preserved).
    Clean,
    /// Entire subtree is potentially modified.
    Full { witnesses: BTreeSet<WriteWitness> },
    /// Some children are modified; every value in `children` is non-`Clean`.
    Partial { children: BTreeMap<FieldStep, ModNode> },
}

impl Default for ModNode {
    fn default() -> Self {
        ModNode::Clean
    }
}

impl ModNode {
    pub fn full(witness: WriteWitness) -> Self {
        let mut witnesses = BTreeSet::new();
        witnesses.insert(witness);
        ModNode::Full { witnesses }
    }

    pub fn is_clean(&self) -> bool {
        matches!(self, ModNode::Clean)
    }

    pub fn is_full(&self) -> bool {
        matches!(self, ModNode::Full { .. })
    }

    /// Structural equality ignoring diagnostic witness sets (used for loop fixed-point stability).
    pub fn semantically_eq(&self, other: &Self) -> bool {
        match (self, other) {
            (ModNode::Clean, ModNode::Clean) => true,
            (ModNode::Full { .. }, ModNode::Full { .. }) => true,
            (ModNode::Partial { children: c1 }, ModNode::Partial { children: c2 }) => {
                c1.len() == c2.len()
                    && c1
                        .iter()
                        .zip(c2.iter())
                        .all(|((k1, v1), (k2, v2))| k1 == k2 && v1.semantically_eq(v2))
            }
            _ => false,
        }
    }

    /// Mark `path` as `Full`, with prefix absorption:
    /// - If an ancestor is already `Full`, this is a no-op (except recording the witness if desired;
    ///   we keep the ancestor `Full` without descending).
    /// - Marking a prefix `Full` subsumes any existing `Partial` descendants.
    pub fn mark_full(&mut self, path: &[FieldStep], witness: WriteWitness) {
        match self {
            ModNode::Full { witnesses } => {
                if path.is_empty() {
                    witnesses.insert(witness);
                }
                // Ancestor already Full: subsumes all descendants.
            }
            ModNode::Clean => {
                if path.is_empty() {
                    *self = ModNode::full(witness);
                } else {
                    let mut children = BTreeMap::new();
                    let mut child = ModNode::Clean;
                    child.mark_full(&path[1..], witness);
                    children.insert(path[0].clone(), child);
                    *self = ModNode::Partial { children };
                }
            }
            ModNode::Partial { children } => {
                if path.is_empty() {
                    // Collect any existing witnesses so diagnostics stay informative, then collapse to Full.
                    let mut witnesses = BTreeSet::new();
                    witnesses.insert(witness);
                    *self = ModNode::Full { witnesses };
                } else {
                    let entry = children.entry(path[0].clone()).or_insert(ModNode::Clean);
                    entry.mark_full(&path[1..], witness);
                }
            }
        }
    }

    /// Pointwise order-independent join with `Full` dominating.
    pub fn merge_from(&mut self, other: &ModNode) {
        match (self, other) {
            (_, ModNode::Clean) => {}
            (this @ ModNode::Clean, other) => {
                *this = other.clone();
            }
            (ModNode::Full { witnesses: w1 }, ModNode::Full { witnesses: w2 }) => {
                w1.extend(w2.iter().cloned());
            }
            (ModNode::Full { .. }, ModNode::Partial { .. }) => {
                // Full dominates Partial.
            }
            (this @ ModNode::Partial { .. }, ModNode::Full { witnesses: w2 }) => {
                *this = ModNode::Full { witnesses: w2.clone() };
            }
            (ModNode::Partial { children: c1 }, ModNode::Partial { children: c2 }) => {
                for (k, v2) in c2 {
                    match c1.get_mut(k) {
                        Some(v1) => v1.merge_from(v2),
                        None => {
                            c1.insert(k.clone(), v2.clone());
                        }
                    }
                }
            }
        }
    }

    /// Collect all witnesses stored anywhere in this tree.
    pub fn collect_witnesses(&self, out: &mut Vec<WriteWitness>) {
        match self {
            ModNode::Clean => {}
            ModNode::Full { witnesses } => {
                for w in witnesses {
                    out.push(w.clone());
                }
            }
            ModNode::Partial { children } => {
                for child in children.values() {
                    child.collect_witnesses(out);
                }
            }
        }
    }
}

/// Result of normalizing a referent projection path against recursive named-type cutoffs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormalizedPath {
    pub path: Vec<FieldStep>,
    /// True if the path hit a second occurrence of a recursive named datatype (or an
    /// unprojectable step like an enum/union/array), so the caller must treat this node as collapsed.
    pub hit_cutoff: bool,
}

/// Normalizes `raw_path` starting from `root_typ`, stopping at the **second occurrence**
/// of any recursive named datatype along the path.
///
/// Tuple arity alone never triggers a cycle, and siblings of the same type on separate
/// paths do not count as repetition.
pub fn normalize_referent_path(
    root_typ: &Typ,
    raw_path: &[FieldStep],
    classifier: &TypeClassifier<'_>,
) -> NormalizedPath {
    let mut seen_recursive: HashSet<Path> = HashSet::new();
    if let Some(p) = classifier.named_datatype_path(root_typ) {
        if classifier.is_recursive_datatype(&p) {
            seen_recursive.insert(p);
        }
    }

    let mut cur_typ = root_typ.clone();
    let mut normalized = Vec::with_capacity(raw_path.len());

    for step in raw_path {
        let Some((next_typ, _mode, _vis)) = classifier.field_type(&cur_typ, step, true) else {
            // Cannot project further (e.g., enum variant / union / opaque / array).
            return NormalizedPath { path: normalized, hit_cutoff: true };
        };
        normalized.push(step.clone());
        if let Some(p) = classifier.named_datatype_path(&next_typ) {
            if classifier.is_recursive_datatype(&p) {
                if !seen_recursive.insert(p) {
                    // Second occurrence of a recursive named type: stop at this child!
                    return NormalizedPath { path: normalized, hit_cutoff: true };
                }
            }
        }
        cur_typ = next_typ;
    }

    NormalizedPath { path: normalized, hit_cutoff: false }
}

/// One diagnostic note produced during preserved-subtree traversal.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmissionNote {
    pub path: Vec<FieldStep>,
    pub reason: String,
}

/// Walks `node` on demand starting from `root_typ`, emitting the largest expressible
/// untouched subtrees and descending only into `Partial` nodes.
///
/// `ensures_vis_scope` is `func.x.visibility.restricted_to` (`None` for `pub fn`).
pub fn collect_preserved_paths(
    node: &ModNode,
    root_typ: &Typ,
    ensures_vis_scope: &Option<Path>,
    classifier: &mut TypeClassifier<'_>,
    out_paths: &mut Vec<Vec<FieldStep>>,
    out_omissions: &mut Vec<OmissionNote>,
) {
    let mut seen_recursive: HashSet<Path> = HashSet::new();
    if let Some(p) = classifier.named_datatype_path(root_typ) {
        if classifier.is_recursive_datatype(&p) {
            seen_recursive.insert(p);
        }
    }
    let mut cur_path = Vec::new();
    collect_preserved_rec(
        node,
        root_typ,
        ensures_vis_scope,
        classifier,
        &mut seen_recursive,
        &mut cur_path,
        out_paths,
        out_omissions,
    );
}

fn collect_preserved_rec(
    node: &ModNode,
    cur_typ: &Typ,
    ensures_vis_scope: &Option<Path>,
    classifier: &mut TypeClassifier<'_>,
    seen_recursive: &mut HashSet<Path>,
    cur_path: &mut Vec<FieldStep>,
    out_paths: &mut Vec<Vec<FieldStep>>,
    out_omissions: &mut Vec<OmissionNote>,
) {
    match node {
        ModNode::Full { .. } => {}
        ModNode::Clean => {
            if is_unit_typ(cur_typ) {
                return;
            }
            if classifier.is_direct_interior_mut(cur_typ) {
                out_omissions.push(OmissionNote {
                    path: cur_path.clone(),
                    reason: "omitted interior-mutability field (equality only compares cell identity, not contents)".to_string(),
                });
                return;
            }
            if classifier.contains_interior_mut(cur_typ) {
                // Descend into structs/tuples containing interior-mutability fields so sibling
                // ordinary fields get frames while the cell field itself is omitted.
                if classifier.is_transparent_at(cur_typ, ensures_vis_scope) {
                if let Some(fields) = classifier.single_variant_fields(cur_typ, true) {
                    if fields.is_empty() {
                        return;
                    }
                    for (step, ftyp, fmode, fvis) in fields {
                        if !matches!(fmode, Mode::Exec) {
                            continue;
                        }
                        if !is_visible_to_opt(&fvis, ensures_vis_scope) {
                            let mut p = cur_path.clone();
                            p.push(step);
                            out_omissions.push(OmissionNote {
                                path: p,
                                reason: "omitted field not visible at function's ensures visibility"
                                    .to_string(),
                            });
                            continue;
                        }
                        cur_path.push(step);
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
                        if !hit_rec {
                            collect_preserved_rec(
                                &ModNode::Clean,
                                &ftyp,
                                ensures_vis_scope,
                                classifier,
                                seen_recursive,
                                cur_path,
                                out_paths,
                                out_omissions,
                            );
                        } else {
                            out_omissions.push(OmissionNote {
                                path: cur_path.clone(),
                                reason: "omitted recursive field containing interior mutability"
                                    .to_string(),
                            });
                        }
                        if let Some(p) = added_rec {
                            seen_recursive.remove(&p);
                        }
                        cur_path.pop();
                    }
                    return;
                }
                }
                out_omissions.push(OmissionNote {
                    path: cur_path.clone(),
                    reason: "omitted composite value containing interior-mutability state"
                        .to_string(),
                });
                return;
            }
            // Check if cur_typ is a slice or unsized type that cannot appear directly in `==`
            // (slices are fine via `final(s) == old(s)` only if Sized; avoid unsized whole-slice eq if needed).
            if matches!(&**cur_typ, TypX::Primitive(crate::ast::Primitive::Slice | crate::ast::Primitive::StrSlice, _)) {
                // Actually in Verus `*final(s) == *old(s)` on `&mut [T]` or `&mut str` may not compile in Rust/Verus spec!
                // Wait: Verus spec supports `@` (`final(s)@ == old(s)@`) for slices, not `*final(s) == *old(s)` because `[T]` is `!Sized`.
                out_omissions.push(OmissionNote {
                    path: cur_path.clone(),
                    reason: "omitted unsized slice/str referent (not directly expressible with `==`)"
                        .to_string(),
                });
                return;
            }
            out_paths.push(cur_path.clone());
        }
        ModNode::Partial { children } => {
            if !classifier.is_transparent_at(cur_typ, ensures_vis_scope) {
                out_omissions.push(OmissionNote {
                    path: cur_path.clone(),
                    reason: "omitted partially modified datatype that is opaque at function's ensures visibility"
                        .to_string(),
                });
                return;
            }
            let Some(fields) = classifier.single_variant_fields(cur_typ, true) else {
                out_omissions.push(OmissionNote {
                    path: cur_path.clone(),
                    reason: "omitted partially modified enum, union, array, or opaque value without safe unconditional field projections".to_string(),
                });
                return;
            };
            for (step, ftyp, fmode, fvis) in fields {
                if !matches!(fmode, Mode::Exec) {
                    continue;
                }
                let child_node = children.get(&step).unwrap_or(&ModNode::Clean);
                if child_node.is_full() {
                    continue;
                }
                if !is_visible_to_opt(&fvis, ensures_vis_scope) {
                    let mut p = cur_path.clone();
                    p.push(step);
                    out_omissions.push(OmissionNote {
                        path: p,
                        reason: "omitted field not visible at function's ensures visibility"
                            .to_string(),
                    });
                    continue;
                }
                cur_path.push(step);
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
                    // At recursive cutoff child:
                    // If Clean, we can emit the whole child (`final(c).next == old(c).next`),
                    // because it was untouched! If Partial, we cannot descend further.
                    if child_node.is_clean() {
                        if !classifier.contains_interior_mut(&ftyp) && !is_unit_typ(&ftyp) {
                            out_paths.push(cur_path.clone());
                        }
                    } else {
                        out_omissions.push(OmissionNote {
                            path: cur_path.clone(),
                            reason: "stopped path expansion at recursive type cutoff".to_string(),
                        });
                    }
                } else {
                    collect_preserved_rec(
                        child_node,
                        &ftyp,
                        ensures_vis_scope,
                        classifier,
                        seen_recursive,
                        cur_path,
                        out_paths,
                        out_omissions,
                    );
                }

                if let Some(p) = added_rec {
                    seen_recursive.remove(&p);
                }
                cur_path.pop();
            }
        }
    }
}
