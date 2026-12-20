pub mod analysis;
pub mod contracts;
pub mod mod_tree;
pub mod types;

use crate::ast::{Datatype, Fun, Function, Krate, Path};
use crate::ast_util::path_as_friendly_rust_name;
use crate::frame_inference::analysis::{
    CallDependency, FunctionAnalysisOutcome, PrecisionNote, RootId, analyze_function,
};
use crate::frame_inference::contracts::FrameKey;
use crate::frame_inference::mod_tree::{OmissionNote, WriteWitness};
use crate::frame_inference::types::{FieldStep, TypeClassifier};
use crate::messages::Span;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

/// Raw VIR-level report for a crate (before rustc `SourceMap` byte-offset resolution).
#[derive(Clone, Debug)]
pub struct VirCrateFrameReport {
    pub functions: Vec<VirFunctionFrameReport>,
}

#[derive(Clone, Debug)]
pub struct VirFunctionFrameReport {
    pub fun: Fun,
    pub friendly_name: String,
    pub owning_module: Option<String>,
    pub span: Span,
    pub param_spellings: Vec<String>,
    pub status: VirFunctionStatus,
}

#[derive(Clone, Debug)]
pub enum VirFunctionStatus {
    Skipped {
        reason: String,
    },
    Rejected {
        reason: String,
        reject_span: Span,
    },
    NoMutableRoots,
    Analyzed {
        roots: Vec<VirRootSummary>,
        existing_clauses: Vec<VirClause>,
        inferred_clauses: Vec<VirClause>,
        proposed_clauses: Vec<VirClause>,
        omissions: Vec<VirOmission>,
        precision_notes: Vec<PrecisionNote>,
        call_dependencies: Vec<CallDependency>,
    },
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirRootSummary {
    pub param_idx: usize,
    pub param_spelling: String,
    pub slot_path: Vec<FieldStep>,
    pub witnesses: Vec<WriteWitness>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirClause {
    pub key: FrameKey,
    pub param_spelling: String,
    pub rendered: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VirOmission {
    pub root: RootId,
    pub note: OmissionNote,
}

/// Entry point called from `rust_verify` right after `query.get_exportable_crate()`.
///
/// Analyzes every function in `local_crate` (read-only), using `datatypes` for type lookup
/// and `external_funs` (when provided) to inspect explicit `ensures` contracts of imported callees.
pub fn analyze_crate(
    local_crate: &Krate,
    datatypes: &HashMap<Path, Datatype>,
    external_funs: &HashMap<Fun, Function>,
) -> VirCrateFrameReport {
    let mut all_funs: HashMap<Fun, Function> = external_funs.clone();
    for f in &local_crate.functions {
        all_funs.insert(f.x.name.clone(), f.clone());
    }

    let mut classifier = TypeClassifier::new(datatypes);
    let mut reports = Vec::with_capacity(local_crate.functions.len());

    // Deterministic order by friendly name + span string.
    let mut sorted_funs: Vec<&Function> = local_crate.functions.iter().collect();
    sorted_funs.sort_by(|a, b| {
        let na = path_as_friendly_rust_name(&a.x.name.path);
        let nb = path_as_friendly_rust_name(&b.x.name.path);
        na.cmp(&nb).then_with(|| a.span.as_string.cmp(&b.span.as_string))
    });

    for func in sorted_funs {
        let friendly_name = path_as_friendly_rust_name(&func.x.name.path);
        let owning_module = func.x.owning_module.as_ref().map(path_as_friendly_rust_name);
        let param_spellings: Vec<String> =
            func.x.params.iter().map(|p| p.x.name.0.to_string()).collect();

        let outcome = analyze_function(func, &all_funs, &mut classifier);
        let status = match outcome {
            FunctionAnalysisOutcome::Skipped { reason } => VirFunctionStatus::Skipped { reason },
            FunctionAnalysisOutcome::Rejected { reason, span } => {
                VirFunctionStatus::Rejected { reason, reject_span: span }
            }
            FunctionAnalysisOutcome::NoMutableRoots => VirFunctionStatus::NoMutableRoots,
            FunctionAnalysisOutcome::Analyzed {
                roots,
                existing_frames,
                inferred_frames,
                proposed_frames,
                witnesses_by_root,
                omissions,
                precision_notes,
                call_dependencies,
            } => {
                let render_vec = |keys: Vec<FrameKey>| -> Vec<VirClause> {
                    keys.into_iter()
                        .map(|key| {
                            let spelling = param_spellings
                                .get(key.param_idx)
                                .cloned()
                                .unwrap_or_else(|| format!("arg{}", key.param_idx));
                            let rendered = key.render_clause(&spelling);
                            VirClause { key, param_spelling: spelling, rendered }
                        })
                        .collect()
                };

                let root_summaries = roots
                    .into_iter()
                    .map(|r| {
                        let witnesses =
                            witnesses_by_root.get(&r.id).cloned().unwrap_or_default();
                        VirRootSummary {
                            param_idx: r.id.param_idx,
                            param_spelling: r.param_spelling,
                            slot_path: r.id.slot_path,
                            witnesses,
                        }
                    })
                    .collect();

                let vir_omissions = omissions
                    .into_iter()
                    .map(|(root, note)| VirOmission { root, note })
                    .collect();

                VirFunctionStatus::Analyzed {
                    roots: root_summaries,
                    existing_clauses: render_vec(existing_frames),
                    inferred_clauses: render_vec(inferred_frames),
                    proposed_clauses: render_vec(proposed_frames),
                    omissions: vir_omissions,
                    precision_notes,
                    call_dependencies,
                }
            }
        };

        reports.push(VirFunctionFrameReport {
            fun: func.x.name.clone(),
            friendly_name,
            owning_module,
            span: func.span.clone(),
            param_spellings,
            status,
        });
    }

    VirCrateFrameReport { functions: reports }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{
        AcceptRecursiveType, CtorPrintStyle, DatatypeTransparency, DatatypeX, Dt, IntRange, Mode,
        PathX, Primitive, Segment, TypDecoration, TypDecorationArg, TypX, Variant, Visibility,
    };
    use crate::def::Spanned;
    use crate::ast_util::{ident_binder, str_ident};
    use crate::frame_inference::contracts::apply_preserved_complement;
    use crate::frame_inference::mod_tree::{
        ModNode, WitnessKind, WriteWitness, collect_preserved_paths, normalize_referent_path,
    };
    use crate::frame_inference::types::{ContainsMut, FieldStep, TypeClassifier};
    use crate::messages::Span;
    use std::sync::Arc;

    fn dummy_span() -> Span {
        Span {
            raw_span: Arc::new(()),
            id: 1,
            data: vec![].into(),
            as_string: "test.rs:1:1".into(),
        }
    }

    fn mk_path(name: &str) -> Path {
        Arc::new(PathX {
            krate: crate::ast::CrateId::Core,
            segments: Arc::new(vec![Segment::T(str_ident(name), 0)]),
        })
    }

    fn u32_typ() -> crate::ast::Typ {
        Arc::new(TypX::Int(IntRange::U(32)))
    }

    fn bool_typ() -> crate::ast::Typ {
        Arc::new(TypX::Bool)
    }

    fn mut_ref(t: crate::ast::Typ) -> crate::ast::Typ {
        Arc::new(TypX::MutRef(t))
    }

    fn box_typ(t: crate::ast::Typ) -> crate::ast::Typ {
        Arc::new(TypX::Decorate(
            TypDecoration::Box,
            Some(TypDecorationArg {
                allocator_typ: Arc::new(TypX::Primitive(Primitive::Global, Arc::new(vec![]))),
            }),
            t,
        ))
    }

    fn dt_typ(path: &Path, args: Vec<crate::ast::Typ>) -> crate::ast::Typ {
        Arc::new(TypX::Datatype(Dt::Path(path.clone()), Arc::new(args), Arc::new(vec![])))
    }

    fn tuple_typ(args: Vec<crate::ast::Typ>) -> crate::ast::Typ {
        Arc::new(TypX::Datatype(Dt::Tuple(args.len()), Arc::new(args), Arc::new(vec![])))
    }

    fn mk_struct(
        path: &Path,
        typ_params: Vec<&str>,
        fields: Vec<(&str, crate::ast::Typ)>,
    ) -> Datatype {
        let pub_vis = Visibility { restricted_to: None };
        let variant = Variant {
            name: str_ident(&path.segments.last().unwrap().friendly_name()),
            fields: Arc::new(
                fields
                    .into_iter()
                    .map(|(fname, ftyp)| ident_binder(&str_ident(fname), &(ftyp, Mode::Exec, pub_vis.clone())))
                    .collect(),
            ),
            ctor_style: CtorPrintStyle::Braces,
        };
        Spanned::new(
            dummy_span(),
            DatatypeX {
                name: Dt::Path(path.clone()),
                proxy: None,
                owning_module: None,
                visibility: pub_vis.clone(),
                transparency: DatatypeTransparency::WhenVisible(pub_vis),
                typ_params: Arc::new(
                    typ_params
                        .into_iter()
                        .map(|p| (str_ident(p), AcceptRecursiveType::Accept))
                        .collect(),
                ),
                typ_bounds: Arc::new(vec![]),
                variants: Arc::new(vec![variant]),
                mode: Mode::Exec,
                ext_equal: false,
                user_defined_invariant_fn: None,
                sized_constraint: None,
                destructor: false,
            },
        )
    }

    fn mk_option(path: &Path) -> Datatype {
        let pub_vis = Visibility { restricted_to: None };
        let t_param = Arc::new(TypX::TypParam(str_ident("T")));
        let none_v = Variant {
            name: str_ident("None"),
            fields: Arc::new(vec![]),
            ctor_style: CtorPrintStyle::Const,
        };
        let some_v = Variant {
            name: str_ident("Some"),
            fields: Arc::new(vec![ident_binder(
                &str_ident("0"),
                &(t_param, Mode::Exec, pub_vis.clone()),
            )]),
            ctor_style: CtorPrintStyle::Parens,
        };
        Spanned::new(
            dummy_span(),
            DatatypeX {
                name: Dt::Path(path.clone()),
                proxy: None,
                owning_module: None,
                visibility: pub_vis.clone(),
                transparency: DatatypeTransparency::WhenVisible(pub_vis),
                typ_params: Arc::new(vec![(str_ident("T"), AcceptRecursiveType::Accept)]),
                typ_bounds: Arc::new(vec![]),
                variants: Arc::new(vec![none_v, some_v]),
                mode: Mode::Exec,
                ext_equal: false,
                user_defined_invariant_fn: None,
                sized_constraint: None,
                destructor: false,
            },
        )
    }

    fn step(dt: Dt, variant: &str, field: &str, is_tuple: bool) -> FieldStep {
        FieldStep {
            datatype: dt,
            variant: str_ident(variant),
            field: str_ident(field),
            is_tuple,
        }
    }

    fn witness(msg: &str) -> WriteWitness {
        WriteWitness::from_span(WitnessKind::DirectWrite, msg, &dummy_span())
    }

    #[test]
    fn test_type_classifier_contains_mut_and_forbidden() {
        let stats_p = mk_path("Stats");
        let handle_p = mk_path("Handle");
        let opt_p = mk_path("Option");
        let node_p = mk_path("Node");
        let bad_rec_p = mk_path("BadRec");

        let mut dts = HashMap::new();
        dts.insert(stats_p.clone(), mk_struct(&stats_p, vec![], vec![("count", u32_typ()), ("limit", u32_typ())]));
        dts.insert(handle_p.clone(), mk_struct(&handle_p, vec![], vec![("r", mut_ref(dt_typ(&stats_p, vec![])))]));
        dts.insert(opt_p.clone(), mk_option(&opt_p));
        // Recursive without &mut: Node { val: u32, next: Option<Box<Node>> }
        dts.insert(
            node_p.clone(),
            mk_struct(
                &node_p,
                vec![],
                vec![("val", u32_typ()), ("next", dt_typ(&opt_p, vec![box_typ(dt_typ(&node_p, vec![]))]))],
            ),
        );
        // Recursive WITH &mut: BadRec { next: Option<Box<BadRec>>, r: &mut u32 }
        dts.insert(
            bad_rec_p.clone(),
            mk_struct(
                &bad_rec_p,
                vec![],
                vec![
                    ("next", dt_typ(&opt_p, vec![box_typ(dt_typ(&bad_rec_p, vec![]))])),
                    ("r", mut_ref(u32_typ())),
                ],
            ),
        );

        let mut cls = TypeClassifier::new(&dts);

        // Plain Stats & &mut Stats: allowed
        assert_eq!(cls.contains_mut(&dt_typ(&stats_p, vec![])), ContainsMut::No);
        assert_eq!(cls.contains_mut(&mut_ref(dt_typ(&stats_p, vec![]))), ContainsMut::Yes);
        assert!(cls.forbidden(&mut_ref(dt_typ(&stats_p, vec![]))).is_none());

        // Handle { r: &mut Stats }: contains_mut = Yes, forbidden = None!
        assert_eq!(cls.contains_mut(&dt_typ(&handle_p, vec![])), ContainsMut::Yes);
        assert!(cls.forbidden(&dt_typ(&handle_p, vec![])).is_none());

        // &mut Handle: forbidden!
        assert!(cls.forbidden(&mut_ref(dt_typ(&handle_p, vec![]))).is_some());

        // &mut &mut u32: forbidden!
        assert!(cls.forbidden(&mut_ref(mut_ref(u32_typ()))).is_some());

        // &mut Option<&mut Stats>: forbidden!
        assert!(cls.forbidden(&mut_ref(dt_typ(&opt_p, vec![mut_ref(dt_typ(&stats_p, vec![]))]))).is_some());

        // Owned recursive Node without &mut: contains_mut = No, &mut Node is NOT forbidden!
        assert_eq!(cls.contains_mut(&dt_typ(&node_p, vec![])), ContainsMut::No);
        assert!(cls.forbidden(&mut_ref(dt_typ(&node_p, vec![]))).is_none());
        assert!(cls.is_recursive_datatype(&node_p));
        assert!(!cls.is_recursive_datatype(&stats_p));

        // Recursive BadRec WITH &mut: contains_mut = Yes, &mut BadRec is forbidden!
        assert_eq!(cls.contains_mut(&dt_typ(&bad_rec_p, vec![])), ContainsMut::Yes);
        assert!(cls.forbidden(&mut_ref(dt_typ(&bad_rec_p, vec![]))).is_some());
    }

    #[test]
    fn test_mod_tree_prefix_absorption_and_order_independent_merge() {
        let stats_p = mk_path("Stats");
        let ctx_p = mk_path("Ctx");
        let s_stats = step(Dt::Path(ctx_p.clone()), "Ctx", "stats", false);
        let s_dirty = step(Dt::Path(ctx_p.clone()), "Ctx", "dirty", false);
        let s_count = step(Dt::Path(stats_p.clone()), "Stats", "count", false);
        let s_limit = step(Dt::Path(stats_p.clone()), "Stats", "limit", false);

        let mut a = ModNode::Clean;
        a.mark_full(&[s_stats.clone(), s_count.clone()], witness("w1"));

        let mut b = ModNode::Clean;
        b.mark_full(&[s_stats.clone(), s_limit.clone()], witness("w2"));

        // Order-independent join
        let mut ab = a.clone();
        ab.merge_from(&b);
        let mut ba = b.clone();
        ba.merge_from(&a);
        assert!(ab.semantically_eq(&ba));

        // Prefix absorption: marking `.stats` Full subsumes `.stats.count` and `.stats.limit`.
        ab.mark_full(&[s_stats.clone()], witness("w3"));
        let mut direct = ModNode::Clean;
        direct.mark_full(&[s_stats.clone()], witness("w3"));
        assert!(ab.semantically_eq(&direct));

        // Ancestor Full ignores descendant writes.
        let mut full = ModNode::Clean;
        full.mark_full(&[], witness("whole"));
        full.mark_full(&[s_dirty], witness("ignored"));
        assert!(full.is_full());
    }

    #[test]
    fn test_nested_tuples_no_false_cycle_and_recursive_cutoff() {
        // Test 1: ((u32, u32), u32) — both pairs use Dt::Tuple(2), must NOT trigger cycle cutoff!
        let dts = HashMap::new();
        let mut cls = TypeClassifier::new(&dts);
        let nested_tup = tuple_typ(vec![tuple_typ(vec![u32_typ(), u32_typ()]), u32_typ()]);
        let t0 = FieldStep::tuple_step(2, 0);
        let t1 = FieldStep::tuple_step(2, 1);

        let norm = normalize_referent_path(&nested_tup, &[t0.clone(), t0.clone()], &cls);
        assert!(!norm.hit_cutoff);
        assert_eq!(norm.path, vec![t0.clone(), t0.clone()]);

        // Writing t.0.0 preserves t.0.1 and t.1!
        let mut tree = ModNode::Clean;
        tree.mark_full(&[t0.clone(), t0.clone()], witness("t.0.0 = 1"));
        let mut preserved = Vec::new();
        let mut omissions = Vec::new();
        collect_preserved_paths(&tree, &nested_tup, &None, &mut cls, &mut preserved, &mut omissions);
        assert_eq!(preserved, vec![vec![t0.clone(), t1.clone()], vec![t1.clone()]]);

        // Test 2: Recursive Chain { val: u32, next: Box<Chain> } stops at 2nd occurrence of Chain!
        let chain_p = mk_path("Chain");
        let mut dts2 = HashMap::new();
        dts2.insert(
            chain_p.clone(),
            mk_struct(&chain_p, vec![], vec![("val", u32_typ()), ("next", box_typ(dt_typ(&chain_p, vec![])))]),
        );
        let cls2 = TypeClassifier::new(&dts2);
        let s_next = step(Dt::Path(chain_p.clone()), "Chain", "next", false);
        let s_val = step(Dt::Path(chain_p.clone()), "Chain", "val", false);

        // Path `.val` -> no cutoff
        let n_val = normalize_referent_path(&dt_typ(&chain_p, vec![]), &[s_val.clone()], &cls2);
        assert!(!n_val.hit_cutoff);
        assert_eq!(n_val.path, vec![s_val.clone()]);

        // Path `.next` -> 2nd occurrence of Chain! Stops at `.next` with hit_cutoff = true!
        let n_next = normalize_referent_path(&dt_typ(&chain_p, vec![]), &[s_next.clone()], &cls2);
        assert!(n_next.hit_cutoff);
        assert_eq!(n_next.path, vec![s_next.clone()]);

        // Path `.next.val` -> also collapses to `.next` with hit_cutoff = true!
        let n_deep = normalize_referent_path(&dt_typ(&chain_p, vec![]), &[s_next.clone(), s_val], &cls2);
        assert!(n_deep.hit_cutoff);
        assert_eq!(n_deep.path, vec![s_next]);
    }

    #[test]
    fn test_preserved_complement_application() {
        let stats_p = mk_path("Stats");
        let ctx_p = mk_path("Ctx");
        let mut dts = HashMap::new();
        dts.insert(stats_p.clone(), mk_struct(&stats_p, vec![], vec![("count", u32_typ()), ("limit", u32_typ())]));
        dts.insert(
            ctx_p.clone(),
            mk_struct(&ctx_p, vec![], vec![("stats", dt_typ(&stats_p, vec![])), ("dirty", bool_typ())]),
        );
        let mut cls = TypeClassifier::new(&dts);

        let s_stats = step(Dt::Path(ctx_p.clone()), "Ctx", "stats", false);
        let s_dirty = step(Dt::Path(ctx_p.clone()), "Ctx", "dirty", false);
        let s_limit = step(Dt::Path(stats_p.clone()), "Stats", "limit", false);

        let mut tree = ModNode::Clean;
        let used = apply_preserved_complement(
            &mut tree,
            &dt_typ(&ctx_p, vec![]),
            &[s_stats.clone()],
            &[vec![s_limit.clone()]],
            &witness("call tick"),
            &cls,
        );
        assert_eq!(used, vec![vec![s_limit.clone()]]);

        let mut preserved = Vec::new();
        let mut omissions = Vec::new();
        collect_preserved_paths(&tree, &dt_typ(&ctx_p, vec![]), &None, &mut cls, &mut preserved, &mut omissions);
        assert_eq!(preserved, vec![vec![s_stats, s_limit], vec![s_dirty]]);
    }

    #[test]
    fn test_frame_key_rendering_and_coverage() {
        let stats_p = mk_path("Stats");
        let handle_p = mk_path("Handle");
        let s_pair = step(Dt::Path(handle_p), "Handle", "pair", false);
        let s_0 = FieldStep::tuple_step(2, 0);
        let s_limit = step(Dt::Path(stats_p), "Stats", "limit", false);

        let k1 = FrameKey {
            param_idx: 0,
            slot_path: vec![s_pair.clone(), s_0.clone()],
            referent_path: vec![s_limit.clone()],
        };
        assert_eq!(k1.render_clause("h"), "final(h.pair.0).limit == old(h.pair.0).limit");

        let k_whole = FrameKey {
            param_idx: 0,
            slot_path: vec![s_pair, s_0],
            referent_path: vec![],
        };
        assert_eq!(k_whole.render_clause("h"), "*final(h.pair.0) == *old(h.pair.0)");
        assert!(k_whole.covers(&k1));
        assert!(!k1.covers(&k_whole));
    }
}
