use serde::{Deserialize, Serialize};

/// Schema emitted by `verus --no-verify --infer-frames <report.json>`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AnalyzerReport {
    pub schema_version: u32,
    pub analysis_time_ms: u64,
    pub functions: Vec<AnalyzerFunctionReport>,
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

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct JsonClause {
    pub param_idx: usize,
    pub param_spelling: String,
    pub slot_path: Vec<JsonFieldStep>,
    pub referent_path: Vec<JsonFieldStep>,
    pub rendered: String,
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
pub struct AnalyzerFunctionReport {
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

/// Top-level structured report written by `frame-annotate`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DriverReport {
    pub input_file: String,
    pub output_file: Option<String>,
    pub max_rounds: usize,
    pub rounds_executed: usize,
    pub convergence_status: ConvergenceStatus,
    pub eligibility_summary: EligibilitySummary,
    pub verification_status: VerificationStatus,
    pub baseline_verification: Option<VerusRunSummary>,
    pub final_verification: Option<VerusRunSummary>,
    pub total_clauses_added: usize,
    pub total_analyzer_wall_ms: u64,
    pub total_vir_analysis_ms: u64,
    pub final_verify_wall_ms: Option<u64>,
    pub rounds: Vec<RoundSummary>,
    pub uneditable_proposals: Vec<UneditableProposal>,
    pub final_functions: Vec<AnalyzerFunctionReport>,
    pub unified_diff: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConvergenceStatus {
    Converged,
    BudgetExhausted,
    NoEditsNeeded,
    AnalyzerFailed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum VerificationStatus {
    Verified,
    Failed,
    Skipped,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct EligibilitySummary {
    pub analyzed: usize,
    pub rejected: usize,
    pub skipped: usize,
    pub no_mutable_roots: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct VerusRunSummary {
    pub exit_code: i32,
    pub success: bool,
    pub verified: Option<u64>,
    pub errors: Option<u64>,
    pub wall_time_ms: u64,
    pub stdout: String,
    pub stderr: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct AppliedFunctionEdit {
    pub fun_path: String,
    pub clauses_added: Vec<String>,
    pub dependencies: Vec<JsonCallDependency>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct UneditableProposal {
    pub round: usize,
    pub fun_path: String,
    pub clauses: Vec<String>,
    pub reason: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RoundSummary {
    pub round: usize,
    pub analyzer_wall_ms: u64,
    pub vir_analysis_ms: u64,
    pub clauses_added: usize,
    pub applied_edits: Vec<AppliedFunctionEdit>,
    pub skipped_proposals: Vec<UneditableProposal>,
}
