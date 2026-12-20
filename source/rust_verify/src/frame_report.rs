use crate::spans::SpanContext;
use rustc_middle::ty::TyCtxt;
use rustc_span::source_map::SourceMap;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::sync::Arc;
use std::time::Instant;
use vir::ast::{Datatype, Fun, Function, Krate, Path};
use vir::frame_inference::types::FieldStep;
use vir::frame_inference::{VirClause, VirFunctionStatus, analyze_crate};
use vir::ast::VirErr;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JsonFrameReport {
    pub schema_version: u32,
    pub analysis_time_ms: u64,
    pub functions: Vec<JsonFunctionReport>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JsonSpan {
    pub file: String,
    pub byte_start: u32,
    pub byte_end: u32,
    pub line_start: usize,
    pub col_start: usize,
    pub line_end: usize,
    pub col_end: usize,
    pub from_expansion: bool,
    pub raw: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JsonFieldStep {
    pub field: String,
    pub is_tuple: bool,
}

impl From<&FieldStep> for JsonFieldStep {
    fn from(s: &FieldStep) -> Self {
        Self { field: s.field_display(), is_tuple: s.is_tuple }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JsonClause {
    pub param_idx: usize,
    pub param_spelling: String,
    pub slot_path: Vec<JsonFieldStep>,
    pub referent_path: Vec<JsonFieldStep>,
    pub rendered: String,
}

impl From<&VirClause> for JsonClause {
    fn from(c: &VirClause) -> Self {
        Self {
            param_idx: c.key.param_idx,
            param_spelling: c.param_spelling.clone(),
            slot_path: c.key.slot_path.iter().map(JsonFieldStep::from).collect(),
            referent_path: c.key.referent_path.iter().map(JsonFieldStep::from).collect(),
            rendered: c.rendered.clone(),
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JsonWitness {
    pub kind: String,
    pub detail: String,
    pub span: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JsonRoot {
    pub param_idx: usize,
    pub param_spelling: String,
    pub slot_path: Vec<JsonFieldStep>,
    pub witnesses: Vec<JsonWitness>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JsonOmission {
    pub param_idx: usize,
    pub slot_path: Vec<JsonFieldStep>,
    pub referent_path: Vec<JsonFieldStep>,
    pub reason: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JsonPrecisionNote {
    pub kind: String,
    pub message: String,
    pub span: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JsonCallDependency {
    pub callee: String,
    pub call_span: String,
    pub used_clauses: Vec<String>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JsonFunctionReport {
    pub fun_path: String,
    pub def_path: Option<String>,
    pub item_name: String,
    pub owning_module: Option<String>,
    pub span: Option<JsonSpan>,
    pub param_spellings: Vec<String>,
    pub status: String,
    pub reason: Option<String>,
    pub reject_span: Option<JsonSpan>,
    pub roots: Vec<JsonRoot>,
    pub existing_clauses: Vec<JsonClause>,
    pub inferred_clauses: Vec<JsonClause>,
    pub proposed_clauses: Vec<JsonClause>,
    pub omissions: Vec<JsonOmission>,
    pub precision_notes: Vec<JsonPrecisionNote>,
    pub call_dependencies: Vec<JsonCallDependency>,
}

fn resolve_span(
    air_span: &vir::messages::Span,
    spans: &SpanContext,
    source_map: &SourceMap,
) -> Option<JsonSpan> {
    let sp = spans.from_air_span(air_span, Some(source_map))?;
    let lo_byte = source_map.lookup_byte_offset(sp.lo());
    let hi_byte = source_map.lookup_byte_offset(sp.hi());
    if !Arc::ptr_eq(&lo_byte.sf, &hi_byte.sf) {
        return None;
    }
    let lo_char = source_map.lookup_char_pos(sp.lo());
    let hi_char = source_map.lookup_char_pos(sp.hi());
    let file = match &lo_byte.sf.name {
        rustc_span::FileName::Real(real) => real
            .local_path()
            .map(|p| p.to_string_lossy().into_owned())
            .unwrap_or_else(|| lo_byte.sf.name.prefer_local_unconditionally().to_string()),
        other => other.prefer_local_unconditionally().to_string(),
    };
    Some(JsonSpan {
        file,
        byte_start: lo_byte.pos.0,
        byte_end: hi_byte.pos.0,
        line_start: lo_char.line,
        col_start: lo_char.col_display,
        line_end: hi_char.line,
        col_end: hi_char.col_display,
        from_expansion: sp.from_expansion(),
        raw: air_span.as_string.to_string(),
    })
}

pub fn run_frame_inference<'tcx>(
    tcx: TyCtxt<'tcx>,
    spans: &SpanContext,
    local_crate: &Krate,
    datatypes: &HashMap<Path, Datatype>,
    other_vir_crates: &[Krate],
    name_def_id_map: &HashMap<Path, rustc_span::def_id::DefId>,
) -> JsonFrameReport {
    let start = Instant::now();

    let mut external_funs: HashMap<Fun, Function> = HashMap::new();
    for k in other_vir_crates {
        for f in &k.functions {
            external_funs.insert(f.x.name.clone(), f.clone());
        }
    }

    let vir_report = analyze_crate(local_crate, datatypes, &external_funs);
    let source_map = tcx.sess.source_map();

    let mut functions = Vec::with_capacity(vir_report.functions.len());
    for f in vir_report.functions {
        let def_path = name_def_id_map
            .get(&f.fun.path)
            .filter(|d| d.is_local())
            .map(|d| tcx.def_path_str(*d));
        let item_name = f
            .fun
            .path
            .segments
            .last()
            .map(|s| s.friendly_name())
            .unwrap_or_else(|| f.friendly_name.clone());
        let span = resolve_span(&f.span, spans, source_map);

        let (
            status,
            reason,
            reject_span,
            roots,
            existing_clauses,
            inferred_clauses,
            proposed_clauses,
            omissions,
            precision_notes,
            call_dependencies,
        ) = match f.status {
            VirFunctionStatus::Skipped { reason } => (
                "skipped".to_string(),
                Some(reason),
                None,
                vec![],
                vec![],
                vec![],
                vec![],
                vec![],
                vec![],
                vec![],
            ),
            VirFunctionStatus::Rejected { reason, reject_span } => (
                "rejected".to_string(),
                Some(reason),
                resolve_span(&reject_span, spans, source_map),
                vec![],
                vec![],
                vec![],
                vec![],
                vec![],
                vec![],
                vec![],
            ),
            VirFunctionStatus::NoMutableRoots => (
                "no_mutable_roots".to_string(),
                None,
                None,
                vec![],
                vec![],
                vec![],
                vec![],
                vec![],
                vec![],
                vec![],
            ),
            VirFunctionStatus::Analyzed {
                roots,
                existing_clauses,
                inferred_clauses,
                proposed_clauses,
                omissions,
                precision_notes,
                call_dependencies,
            } => (
                "analyzed".to_string(),
                None,
                None,
                roots
                    .iter()
                    .map(|r| JsonRoot {
                        param_idx: r.param_idx,
                        param_spelling: r.param_spelling.clone(),
                        slot_path: r.slot_path.iter().map(JsonFieldStep::from).collect(),
                        witnesses: r
                            .witnesses
                            .iter()
                            .map(|w| JsonWitness {
                                kind: format!("{:?}", w.kind),
                                detail: w.detail.clone(),
                                span: w.span_str.clone(),
                            })
                            .collect(),
                    })
                    .collect(),
                existing_clauses.iter().map(JsonClause::from).collect(),
                inferred_clauses.iter().map(JsonClause::from).collect(),
                proposed_clauses.iter().map(JsonClause::from).collect(),
                omissions
                    .iter()
                    .map(|o| JsonOmission {
                        param_idx: o.root.param_idx,
                        slot_path: o.root.slot_path.iter().map(JsonFieldStep::from).collect(),
                        referent_path: o.note.path.iter().map(JsonFieldStep::from).collect(),
                        reason: o.note.reason.clone(),
                    })
                    .collect(),
                precision_notes
                    .iter()
                    .map(|n| JsonPrecisionNote {
                        kind: n.kind.clone(),
                        message: n.message.clone(),
                        span: n.span_str.clone(),
                    })
                    .collect(),
                call_dependencies
                    .iter()
                    .map(|d| JsonCallDependency {
                        callee: d.callee.clone(),
                        call_span: d.call_span_str.clone(),
                        used_clauses: d.used_clauses.clone(),
                    })
                    .collect(),
            ),
        };

        functions.push(JsonFunctionReport {
            fun_path: f.friendly_name,
            def_path,
            item_name,
            owning_module: f.owning_module,
            span,
            param_spellings: f.param_spellings,
            status,
            reason,
            reject_span,
            roots,
            existing_clauses,
            inferred_clauses,
            proposed_clauses,
            omissions,
            precision_notes,
            call_dependencies,
        });
    }

    JsonFrameReport {
        schema_version: 1,
        analysis_time_ms: start.elapsed().as_millis() as u64,
        functions,
    }
}

pub fn write_frame_report(path: &str, report: &JsonFrameReport) -> Result<(), VirErr> {
    let json = serde_json::to_string_pretty(report).map_err(|e| {
        vir::messages::error_bare(format!("failed to serialize frame inference report: {e}"))
    })?;
    if let Some(parent) = std::path::Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent).map_err(|e| {
                vir::messages::error_bare(format!(
                    "failed to create parent directory for `{path}`: {e}"
                ))
            })?;
        }
    }
    std::fs::write(path, json).map_err(|e| {
        vir::messages::error_bare(format!("failed to write frame inference report `{path}`: {e}"))
    })
}
