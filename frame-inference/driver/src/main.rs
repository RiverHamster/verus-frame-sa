mod diff;
mod rewrite;
mod schema;

use clap::Parser;
use schema::{
    AnalyzerReport, ConvergenceStatus, DriverReport, EligibilitySummary, RoundSummary,
    UneditableProposal, VerificationStatus, VerusRunSummary,
};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

#[derive(Parser, Debug)]
#[command(
    name = "frame-annotate",
    about = "Iteratively infer Verus mutable-reference frame postconditions and verify with stock Verus"
)]
struct Cli {
    /// Input Verus source file (left untouched)
    input: PathBuf,

    /// Path to patched `verus` binary supporting `--infer-frames`
    #[arg(long)]
    analyzer: PathBuf,

    /// Path to stock `verus` binary for baseline and independent final verification
    /// (defaults to `--analyzer` if omitted)
    #[arg(long)]
    verus: Option<PathBuf>,

    /// Maximum propagation rounds
    #[arg(long, default_value_t = 8)]
    max_rounds: usize,

    /// Output path for the annotated source file
    #[arg(long)]
    out: Option<PathBuf>,

    /// Optional output path for unified diff
    #[arg(long)]
    diff: Option<PathBuf>,

    /// Optional output path for structured JSON report
    #[arg(long)]
    report: Option<PathBuf>,

    /// Optional path to Z3 binary (sets VERUS_Z3_PATH)
    #[arg(long)]
    z3: Option<PathBuf>,

    /// Skip running stock Verus on the unannotated baseline
    #[arg(long)]
    no_baseline: bool,

    /// Skip final stock Verus verification of the annotated output
    #[arg(long)]
    no_verify: bool,

    /// Extra arguments forwarded to Verus (e.g. `--crate-type=lib`)
    #[arg(long = "verus-arg")]
    verus_args: Vec<String>,

    /// Suppress human-readable summary on stdout
    #[arg(long)]
    quiet: bool,
}

fn parse_verus_counts(stdout: &str) -> (Option<u64>, Option<u64>) {
    for line in stdout.lines().rev() {
        if let Some(rest) = line.strip_prefix("verification results::") {
            // Format: ` 6 verified, 0 errors` (optionally followed by ` (...)`)
            let parts: Vec<&str> = rest.split(',').collect();
            if parts.len() >= 2 {
                let verified = parts[0]
                    .split_whitespace()
                    .next()
                    .and_then(|s| s.parse::<u64>().ok());
                let errors = parts[1]
                    .split_whitespace()
                    .next()
                    .and_then(|s| s.parse::<u64>().ok());
                if verified.is_some() && errors.is_some() {
                    return (verified, errors);
                }
            }
        }
    }
    (None, None)
}

fn run_verus_verify(
    verus_bin: &Path,
    source_path: &Path,
    z3: Option<&Path>,
    extra_args: &[String],
) -> Result<VerusRunSummary, String> {
    let mut cmd = Command::new(verus_bin);
    if let Some(z3_path) = z3 {
        cmd.env("VERUS_Z3_PATH", z3_path);
    }
    for arg in extra_args {
        // Never allow function/module filters on verification of the annotated copy.
        if arg.starts_with("--verify-function")
            || arg.starts_with("--verify-only-module")
            || arg.starts_with("--verify-module")
            || arg == "--verify-root"
        {
            return Err(format!(
                "refusing to run verification with partial filter argument `{arg}`"
            ));
        }
        cmd.arg(arg);
    }
    let has_crate_name = extra_args.iter().any(|a| a == "--crate-name" || a.starts_with("--crate-name="));
    if !has_crate_name {
        if let Some(stem) = source_path.file_stem().and_then(|s| s.to_str()) {
            if !stem.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                let sanitized: String = stem
                    .chars()
                    .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
                    .collect();
                cmd.arg("--crate-name").arg(sanitized);
            }
        }
    }
    cmd.arg(source_path);

    let start = Instant::now();
    let output = cmd
        .output()
        .map_err(|e| format!("failed to launch `{}`: {e}", verus_bin.display()))?;
    let wall_time_ms = start.elapsed().as_millis() as u64;
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let (verified, errors) = parse_verus_counts(&stdout);
    let exit_code = output.status.code().unwrap_or(-1);
    let success = output.status.success() && errors == Some(0);

    Ok(VerusRunSummary { exit_code, success, verified, errors, wall_time_ms, stdout, stderr })
}

fn run_analyzer_round(
    analyzer_bin: &Path,
    source_path: &Path,
    report_path: &Path,
    z3: Option<&Path>,
    extra_args: &[String],
) -> Result<(AnalyzerReport, u64), String> {
    if report_path.exists() {
        let _ = std::fs::remove_file(report_path);
    }

    let mut cmd = Command::new(analyzer_bin);
    if let Some(z3_path) = z3 {
        cmd.env("VERUS_Z3_PATH", z3_path);
    }
    cmd.arg("--no-verify");
    cmd.arg("--infer-frames");
    cmd.arg(report_path);
    for arg in extra_args {
        cmd.arg(arg);
    }
    let has_crate_name = extra_args.iter().any(|a| a == "--crate-name" || a.starts_with("--crate-name="));
    if !has_crate_name {
        if let Some(stem) = source_path.file_stem().and_then(|s| s.to_str()) {
            if !stem.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                let sanitized: String = stem
                    .chars()
                    .map(|c| if c.is_ascii_alphanumeric() || c == '_' { c } else { '_' })
                    .collect();
                cmd.arg("--crate-name").arg(sanitized);
            }
        }
    }
    cmd.arg(source_path);

    let start = Instant::now();
    let output = cmd
        .output()
        .map_err(|e| format!("failed to launch analyzer `{}`: {e}", analyzer_bin.display()))?;
    let wall_ms = start.elapsed().as_millis() as u64;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        return Err(format!(
            "analyzer failed with exit code {}:\n{}{}",
            output.status.code().unwrap_or(-1),
            stderr,
            stdout
        ));
    }

    if !report_path.is_file() {
        return Err(format!(
            "analyzer exited cleanly but did not produce report `{}`",
            report_path.display()
        ));
    }

    let raw = std::fs::read_to_string(report_path)
        .map_err(|e| format!("failed to read analyzer report `{}`: {e}", report_path.display()))?;
    let report: AnalyzerReport = serde_json::from_str(&raw)
        .map_err(|e| format!("failed to parse analyzer JSON report: {e}"))?;
    if report.schema_version != 1 {
        return Err(format!("unsupported analyzer report schema version {}", report.schema_version));
    }

    Ok((report, wall_ms))
}

fn summarize_eligibility(report: &AnalyzerReport) -> EligibilitySummary {
    let mut summary = EligibilitySummary::default();
    for f in &report.functions {
        match f.status.as_str() {
            "analyzed" => summary.analyzed += 1,
            "rejected" => summary.rejected += 1,
            "skipped" => summary.skipped += 1,
            "no_mutable_roots" => summary.no_mutable_roots += 1,
            _ => {}
        }
    }
    summary
}

fn write_optional_file(path: &Path, content: &str) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("failed to create directory `{}`: {e}", parent.display()))?;
        }
    }
    std::fs::write(path, content)
        .map_err(|e| format!("failed to write `{}`: {e}", path.display()))
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match run(cli) {
        Ok(exit_ok) => {
            if exit_ok {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        Err(err) => {
            eprintln!("frame-annotate error: {err}");
            ExitCode::from(2)
        }
    }
}

fn run(cli: Cli) -> Result<bool, String> {
    let original_source = std::fs::read_to_string(&cli.input)
        .map_err(|e| format!("failed to read input `{}`: {e}", cli.input.display()))?;
    let verus_bin = cli.verus.as_deref().unwrap_or(&cli.analyzer);
    let z3 = cli.z3.as_deref();

    let stem = cli
        .input
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("input");

    let temp_dir = tempfile::tempdir().map_err(|e| format!("failed to create tempdir: {e}"))?;
    let work_rs = temp_dir.path().join(format!("{stem}.rs"));

    // 1. Optional baseline verification on untouched original input.
    let baseline_verification = if cli.no_baseline {
        None
    } else {
        Some(run_verus_verify(verus_bin, &cli.input, z3, &cli.verus_args)?)
    };

    // 2. Iterative inference + rewriting rounds.
    let mut current_source = original_source.clone();
    let mut rounds: Vec<RoundSummary> = Vec::new();
    let mut all_uneditable: Vec<UneditableProposal> = Vec::new();
    let mut total_clauses_added = 0usize;
    let mut total_analyzer_wall_ms = 0u64;
    let mut total_vir_analysis_ms = 0u64;
    let mut last_report: Option<AnalyzerReport> = None;
    let mut convergence_status = ConvergenceStatus::NoEditsNeeded;

    for round in 1..=cli.max_rounds {
        std::fs::write(&work_rs, &current_source)
            .map_err(|e| format!("failed to write round source: {e}"))?;
        let report_path = temp_dir.path().join(format!("round_{round}.json"));

        let (analyzer_report, wall_ms) =
            run_analyzer_round(&cli.analyzer, &work_rs, &report_path, z3, &cli.verus_args)?;
        total_analyzer_wall_ms += wall_ms;
        total_vir_analysis_ms += analyzer_report.analysis_time_ms;

        let batch = rewrite::apply_round_edits(
            &current_source,
            &work_rs,
            round,
            &analyzer_report.functions,
        )?;

        let added_this_round: usize =
            batch.applied_edits.iter().map(|e| e.clauses_added.len()).sum();
        total_clauses_added += added_this_round;

        all_uneditable.extend(batch.skipped_proposals.iter().cloned());

        rounds.push(RoundSummary {
            round,
            analyzer_wall_ms: wall_ms,
            vir_analysis_ms: analyzer_report.analysis_time_ms,
            clauses_added: added_this_round,
            applied_edits: batch.applied_edits,
            skipped_proposals: batch.skipped_proposals,
        });

        last_report = Some(analyzer_report);

        if added_this_round == 0 {
            convergence_status = if total_clauses_added == 0 {
                ConvergenceStatus::NoEditsNeeded
            } else {
                ConvergenceStatus::Converged
            };
            break;
        }

        current_source = batch.new_source;

        if round == cli.max_rounds {
            // Probe once to distinguish convergence on the final round from budget exhaustion.
            std::fs::write(&work_rs, &current_source)
                .map_err(|e| format!("failed to write post-round probe source: {e}"))?;
            let probe_path = temp_dir.path().join("round_probe.json");
            let (probe_report, probe_wall) =
                run_analyzer_round(&cli.analyzer, &work_rs, &probe_path, z3, &cli.verus_args)?;
            total_analyzer_wall_ms += probe_wall;
            total_vir_analysis_ms += probe_report.analysis_time_ms;
            let probe_batch = rewrite::apply_round_edits(
                &current_source,
                &work_rs,
                round + 1,
                &probe_report.functions,
            )?;
            let probe_editable: usize =
                probe_batch.applied_edits.iter().map(|e| e.clauses_added.len()).sum();
            last_report = Some(probe_report);
            convergence_status = if probe_editable == 0 {
                ConvergenceStatus::Converged
            } else {
                ConvergenceStatus::BudgetExhausted
            };
        }
    }

    // Handle `--max-rounds 0` by still running one read-only analysis report.
    if cli.max_rounds == 0 {
        std::fs::write(&work_rs, &current_source)
            .map_err(|e| format!("failed to write source: {e}"))?;
        let report_path = temp_dir.path().join("round_0.json");
        let (analyzer_report, wall_ms) =
            run_analyzer_round(&cli.analyzer, &work_rs, &report_path, z3, &cli.verus_args)?;
        total_analyzer_wall_ms += wall_ms;
        total_vir_analysis_ms += analyzer_report.analysis_time_ms;
        let probe_batch =
            rewrite::apply_round_edits(&current_source, &work_rs, 0, &analyzer_report.functions)?;
        let probe_editable: usize =
            probe_batch.applied_edits.iter().map(|e| e.clauses_added.len()).sum();
        convergence_status = if probe_editable == 0 {
            ConvergenceStatus::NoEditsNeeded
        } else {
            ConvergenceStatus::BudgetExhausted
        };
        last_report = Some(analyzer_report);
    }

    // 3. Write annotated output copy before verification so unverified results are preserved.
    let verify_target = if let Some(out_path) = &cli.out {
        write_optional_file(out_path, &current_source)?;
        out_path.clone()
    } else {
        let final_tmp = temp_dir.path().join(format!("{stem}_annotated.rs"));
        std::fs::write(&final_tmp, &current_source)
            .map_err(|e| format!("failed to write annotated temp file: {e}"))?;
        final_tmp
    };

    // 4. Independent verification of the complete annotated copy with stock Verus.
    let (final_verification, verification_status) = if cli.no_verify {
        (None, VerificationStatus::Skipped)
    } else {
        let v = run_verus_verify(verus_bin, &verify_target, z3, &cli.verus_args)?;
        let st = if v.success { VerificationStatus::Verified } else { VerificationStatus::Failed };
        (Some(v), st)
    };

    // 5. Build unified diff and full structured report.
    let out_label = cli
        .out
        .as_ref()
        .map(|p| p.display().to_string())
        .unwrap_or_else(|| format!("{}.annotated", cli.input.display()));
    let unified_diff = diff::unified_diff(
        &cli.input.display().to_string(),
        &out_label,
        &original_source,
        &current_source,
    );

    if let Some(diff_path) = &cli.diff {
        write_optional_file(diff_path, &unified_diff)?;
    }

    let eligibility_summary = last_report
        .as_ref()
        .map(summarize_eligibility)
        .unwrap_or_default();
    let final_functions = last_report.map(|r| r.functions).unwrap_or_default();
    let final_verify_wall_ms = final_verification.as_ref().map(|v| v.wall_time_ms);

    let driver_report = DriverReport {
        input_file: cli.input.display().to_string(),
        output_file: cli.out.as_ref().map(|p| p.display().to_string()),
        max_rounds: cli.max_rounds,
        rounds_executed: rounds.len(),
        convergence_status,
        eligibility_summary: eligibility_summary.clone(),
        verification_status,
        baseline_verification: baseline_verification.clone(),
        final_verification: final_verification.clone(),
        total_clauses_added,
        total_analyzer_wall_ms,
        total_vir_analysis_ms,
        final_verify_wall_ms,
        rounds,
        uneditable_proposals: all_uneditable,
        final_functions,
        unified_diff: unified_diff.clone(),
    };

    if let Some(report_path) = &cli.report {
        let json = serde_json::to_string_pretty(&driver_report)
            .map_err(|e| format!("failed to serialize driver report: {e}"))?;
        write_optional_file(report_path, &json)?;
    }

    if !cli.quiet {
        println!("Input:        {}", cli.input.display());
        if let Some(out) = &cli.out {
            println!("Output:       {}", out.display());
        }
        println!(
            "Convergence:  {:?} ({} round(s), {} clause(s) added)",
            convergence_status, driver_report.rounds_executed, total_clauses_added
        );
        println!(
            "Eligibility:  {} analyzed, {} rejected, {} skipped, {} no-mut-roots",
            eligibility_summary.analyzed,
            eligibility_summary.rejected,
            eligibility_summary.skipped,
            eligibility_summary.no_mutable_roots
        );
        if let Some(b) = &baseline_verification {
            println!(
                "Baseline:     {} verified, {} errors ({} ms)",
                b.verified.map(|v| v.to_string()).unwrap_or_else(|| "?".to_string()),
                b.errors.map(|e| e.to_string()).unwrap_or_else(|| "?".to_string()),
                b.wall_time_ms
            );
        }
        match &final_verification {
            Some(f) => println!(
                "Verification: {:?} ({} verified, {} errors, {} ms)",
                verification_status,
                f.verified.map(|v| v.to_string()).unwrap_or_else(|| "?".to_string()),
                f.errors.map(|e| e.to_string()).unwrap_or_else(|| "?".to_string()),
                f.wall_time_ms
            ),
            None => println!("Verification: Skipped"),
        }
        println!(
            "Timing:       analyzer wall {} ms (VIR {} ms), final verify {} ms",
            total_analyzer_wall_ms,
            total_vir_analysis_ms,
            final_verify_wall_ms.map(|v| v.to_string()).unwrap_or_else(|| "-".to_string())
        );
        if !driver_report.uneditable_proposals.is_empty() {
            println!("Uneditable:   {} proposal(s) skipped", driver_report.uneditable_proposals.len());
            for u in &driver_report.uneditable_proposals {
                println!("  - {} (round {}): {}", u.fun_path, u.round, u.reason);
            }
        }
        let rejected: Vec<_> =
            driver_report.final_functions.iter().filter(|f| f.status == "rejected").collect();
        if !rejected.is_empty() {
            println!("Rejected ({}):", rejected.len());
            for f in rejected {
                println!(
                    "  - {}: {}",
                    f.item_name,
                    f.reason.as_deref().unwrap_or("ineligible")
                );
            }
        }
        let skipped: Vec<_> =
            driver_report.final_functions.iter().filter(|f| f.status == "skipped").collect();
        if !skipped.is_empty() {
            println!("Skipped ({}):", skipped.len());
            for f in skipped {
                println!(
                    "  - {}: {}",
                    f.item_name,
                    f.reason.as_deref().unwrap_or("skipped")
                );
            }
        }
    }

    let ok = match verification_status {
        VerificationStatus::Verified | VerificationStatus::Skipped => true,
        VerificationStatus::Failed => false,
    };
    Ok(ok)
}
