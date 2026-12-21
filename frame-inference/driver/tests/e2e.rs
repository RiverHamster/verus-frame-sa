use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

fn driver_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_frame-annotate"))
}

fn repo_root() -> PathBuf {
    // driver/ -> frame-inference/ -> verus/
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn analyzer_bin() -> PathBuf {
    if let Ok(p) = std::env::var("FRAME_ANALYZER") {
        return PathBuf::from(p);
    }
    repo_root().join("source/target-verus/release/verus")
}

fn stock_verus_bin() -> PathBuf {
    if let Ok(p) = std::env::var("FRAME_STOCK_VERUS") {
        return PathBuf::from(p);
    }
    // Fall back to analyzer binary if no separate stock checkout was configured in env.
    analyzer_bin()
}

fn z3_bin() -> PathBuf {
    if let Ok(p) = std::env::var("VERUS_Z3_PATH") {
        return PathBuf::from(p);
    }
    repo_root().join("source/z3")
}

fn examples_dir() -> PathBuf {
    repo_root().join("frame-inference/examples")
}

struct RunResult {
    exit_code: i32,
    annotated: String,
    diff: String,
    report: Value,
    stdout: String,
    stderr: String,
}

fn run_driver(input: &Path, extra_args: &[&str]) -> RunResult {
    let dir = tempfile::tempdir().expect("tempdir");
    let out_rs = dir.path().join("annotated.rs");
    let diff_file = dir.path().join("out.diff");
    let report_file = dir.path().join("report.json");

    let mut cmd = Command::new(driver_bin());
    cmd.arg(input)
        .arg("--analyzer")
        .arg(analyzer_bin())
        .arg("--verus")
        .arg(stock_verus_bin())
        .arg("--z3")
        .arg(z3_bin())
        .arg("--out")
        .arg(&out_rs)
        .arg("--diff")
        .arg(&diff_file)
        .arg("--report")
        .arg(&report_file);
    for a in extra_args {
        cmd.arg(a);
    }

    let output = cmd.output().expect("failed to execute frame-annotate");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let annotated = std::fs::read_to_string(&out_rs).unwrap_or_default();
    let diff = std::fs::read_to_string(&diff_file).unwrap_or_default();
    let report_str = std::fs::read_to_string(&report_file).unwrap_or_else(|e| {
        panic!("report.json missing ({e})\nstdout:\n{stdout}\nstderr:\n{stderr}");
    });
    let report: Value = serde_json::from_str(&report_str).expect("valid report json");

    RunResult {
        exit_code: output.status.code().unwrap_or(-1),
        annotated,
        diff,
        report,
        stdout,
        stderr,
    }
}

fn run_driver_on_str(name: &str, source: &str, extra_args: &[&str]) -> RunResult {
    let dir = tempfile::tempdir().expect("tempdir");
    let input = dir.path().join(name);
    std::fs::write(&input, source).expect("write input");
    run_driver(&input, extra_args)
}

fn find_fn<'a>(report: &'a Value, item_name: &str) -> &'a Value {
    report["final_functions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|f| f["item_name"] == item_name)
        .unwrap_or_else(|| panic!("function `{item_name}` not found in report"))
}

fn inferred_clauses(func: &Value) -> Vec<String> {
    func["inferred_clauses"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["rendered"].as_str().unwrap().to_string())
        .collect()
}

#[test]
fn test_smoke_rounds_convergence_and_idempotence() {
    let smoke = examples_dir().join("01_interprocedural_pipeline.rs");

    // 0 rounds: budget exhausted, baseline fails client assertion
    let r0 = run_driver(&smoke, &["--max-rounds", "0"]);
    assert_ne!(r0.exit_code, 0);
    assert_eq!(r0.report["convergence_status"], "budget_exhausted");
    assert_eq!(r0.report["verification_status"], "failed");
    assert_eq!(r0.report["total_clauses_added"], 0);

    // 1 round: annotates tick, relay.dirty, pattern, but not relay.stats.limit / outer -> still fails
    let r1 = run_driver(&smoke, &["--max-rounds", "1", "--no-baseline"]);
    assert_ne!(r1.exit_code, 0);
    assert_eq!(r1.report["convergence_status"], "budget_exhausted");
    assert_eq!(r1.report["verification_status"], "failed");

    // 2 rounds: annotates relay.stats.limit, not outer yet -> still fails
    let r2 = run_driver(&smoke, &["--max-rounds", "2", "--no-baseline"]);
    assert_ne!(r2.exit_code, 0);
    assert_eq!(r2.report["convergence_status"], "budget_exhausted");
    assert_eq!(r2.report["verification_status"], "failed");

    // Default 8 rounds: converges and verifies cleanly with stock Verus!
    let r_full = run_driver(&smoke, &["--max-rounds", "8"]);
    assert_eq!(r_full.exit_code, 0, "stderr: {}", r_full.stderr);
    assert_eq!(r_full.report["convergence_status"], "converged");
    assert_eq!(r_full.report["verification_status"], "verified");
    assert_eq!(r_full.report["baseline_verification"]["errors"], 1);
    assert_eq!(r_full.report["final_verification"]["errors"], 0);
    assert_eq!(r_full.report["final_verification"]["verified"], 6);

    // Idempotence: re-running on converged output produces 0 edits and verifies!
    let r_idem = run_driver_on_str("smoke_idem.rs", &r_full.annotated, &["--no-baseline"]);
    assert_eq!(r_idem.exit_code, 0);
    assert_eq!(r_idem.report["convergence_status"], "no_edits_needed");
    assert_eq!(r_idem.report["total_clauses_added"], 0);
    assert!(r_idem.diff.is_empty());
    assert_eq!(r_idem.report["verification_status"], "verified");
}

#[test]
fn test_example_02_borrows_and_control_flow() {
    let ex = examples_dir().join("02_borrows_and_control_flow.rs");
    let res = run_driver(&ex, &[]);
    assert_eq!(res.exit_code, 0, "stdout:\n{}\nstderr:\n{}", res.stdout, res.stderr);
    assert_eq!(res.report["convergence_status"], "converged");
    assert_eq!(res.report["verification_status"], "verified");
    assert_eq!(res.report["baseline_verification"]["errors"], 1);
    assert_eq!(res.report["final_verification"]["errors"], 0);

    // Check strong-update rebinding preserves left.limit, right.count, dirty
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "rebind_strong_update")),
        vec![
            "final(c).dirty == old(c).dirty",
            "final(c).left.limit == old(c).left.limit",
            "final(c).right.count == old(c).right.count",
        ]
    );
    // Check component-wise conditional tuple join: y stayed `{c.right}`, so `c.right` is wholly preserved!
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "cond_tuple_join")),
        vec![
            "final(c).dirty == old(c).dirty",
            "final(c).left.limit == old(c).left.limit",
            "final(c).right == old(c).right",
            "final(other).limit == old(other).limit",
        ]
    );
    // Check slot swap: pair.0 was untouched, pair.1.limit was untouched!
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "swap_incoming_slots")),
        vec![
            "*final(pair.0) == *old(pair.0)",
            "final(pair.1).limit == old(pair.1).limit",
        ]
    );
}

#[test]
fn test_example_03_aggregates_and_limits() {
    let ex = examples_dir().join("03_aggregates_and_limits.rs");
    let res = run_driver(&ex, &[]);
    assert_eq!(res.exit_code, 0, "stdout:\n{}\nstderr:\n{}", res.stdout, res.stderr);
    assert_eq!(res.report["convergence_status"], "converged");
    assert_eq!(res.report["verification_status"], "verified");
    assert_eq!(res.report["baseline_verification"]["errors"], 1);
    assert_eq!(res.report["final_verification"]["errors"], 0);

    assert_eq!(
        inferred_clauses(find_fn(&res.report, "nested_tuple_write")),
        vec!["final(t).0.1 == old(t).0.1", "final(t).1 == old(t).1"]
    );
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "cell_omitted_sibling_preserved")),
        vec!["final(c).limit == old(c).limit"]
    );
    assert!(
        !find_fn(&res.report, "cell_omitted_sibling_preserved")["omissions"]
            .as_array()
            .unwrap()
            .is_empty(),
        "expected interior-mutability omission note for PCell field"
    );
}

#[test]
fn test_example_04_rejected_soundness_and_uneditable_isolation() {
    let ex = examples_dir().join("04_rejected_and_soundness.rs");
    let res = run_driver(&ex, &[]);
    assert_eq!(res.exit_code, 0, "stdout:\n{}\nstderr:\n{}", res.stdout, res.stderr);
    assert_eq!(res.report["verification_status"], "verified");
    assert_eq!(res.report["eligibility_summary"]["rejected"], 10);

    for rej_name in [
        "rej_nested_mut_param",
        "rej_body_mut_handle",
        "rej_mut_option_mut",
        "rej_ret_mut",
        "rej_ret_tuple",
        "rej_caller_uses_ret",
        "rej_caller_discards_ret",
        "rej_enum_mut_slot",
        "rej_array_mut_slot",
        "rej_box_mut_slot",
    ] {
        let f = find_fn(&res.report, rej_name);
        assert_eq!(f["status"], "rejected", "expected {rej_name} to be rejected");
        assert!(f["proposed_clauses"].as_array().unwrap().is_empty());
    }

    // Cross-slot equality and conditional ensures must be ignored -> only `other.limit` inferred.
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "caller_ignores_tricky")),
        vec!["final(other).limit == old(other).limit"]
    );
    // Parent fact & reversed equality must be recognized!
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "caller_uses_parent_fact")),
        vec!["final(c).stats == old(c).stats"]
    );
    assert!(res.report["uneditable_proposals"].as_array().unwrap().is_empty());
}

#[test]
fn test_destructured_parameter_patterns_and_propagation() {
    let src = r#"use vstd::prelude::*;
verus! {
    struct Stats { count: u32, limit: u32 }
    struct Ctx { stats: Stats, dirty: bool }
    struct Handle<'a> { pair: (&'a mut Stats, bool) }

    fn destr_tuple((a, _): (&mut Stats, bool)) {
        a.count = 1;
    }

    fn destr_whole((a, _): (&mut Stats, bool)) {
        let _ = a.count;
    }

    fn destr_struct_partial(Handle { pair }: Handle<'_>) {
        pair.0.count = 1;
    }

    fn destr_struct_nested(Handle { pair: (s, _) }: Handle<'_>) {
        s.count = 1;
    }

    fn destr_mixed(c: &mut Ctx, (a, _): (&mut Stats, bool)) {
        c.stats.count = 1;
        a.count = 2;
    }

    fn caller(c: &mut Ctx, other: &mut Stats) {
        let lim = c.stats.limit;
        let olim = other.limit;
        destr_tuple((&mut c.stats, false));
        assert(c.stats.limit == lim);
        let cnt = c.stats.count;
        destr_whole((&mut c.stats, false));
        assert(c.stats.count == cnt && c.stats.limit == lim);
        destr_struct_partial(Handle { pair: (&mut c.stats, false) });
        assert(c.stats.limit == lim);
        destr_struct_nested(Handle { pair: (&mut c.stats, false) });
        assert(c.stats.limit == lim);
        destr_mixed(c, (other, true));
        assert(c.stats.limit == lim && other.limit == olim);
    }

    fn main() {}
}
"#;
    let res = run_driver_on_str("destr.rs", src, &[]);
    assert_eq!(res.exit_code, 0, "stderr:\n{}\nannotated:\n{}", res.stderr, res.annotated);
    assert_eq!(res.report["convergence_status"], "converged");
    assert_eq!(res.report["verification_status"], "verified");
    assert_eq!(res.report["baseline_verification"]["errors"], 1);
    assert_eq!(res.report["final_verification"]["errors"], 0);
    assert!(res.annotated.contains("final(a).limit == a.limit,"));
    assert!(res.annotated.contains("*final(a) == *a,"));
    assert!(res.annotated.contains("final(pair.0).limit == pair.0.limit,"));
    assert!(res.annotated.contains("final(s).limit == s.limit,"));
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "caller")),
        vec![
            "final(c).dirty == old(c).dirty",
            "final(c).stats.limit == old(c).stats.limit",
            "final(other).limit == old(other).limit",
        ]
    );

    // Idempotence check on destructured contracts:
    let idem = run_driver_on_str("destr_idem.rs", &res.annotated, &["--no-baseline"]);
    assert_eq!(idem.exit_code, 0);
    assert_eq!(idem.report["convergence_status"], "no_edits_needed");
    assert_eq!(idem.report["total_clauses_added"], 0);
    assert!(idem.diff.is_empty());
    assert_eq!(idem.report["verification_status"], "verified");
}

#[test]
fn test_uneditable_wildcard_parameter_isolation() {
    let src = r#"use vstd::prelude::*;
verus! {
    struct Stats { count: u32, limit: u32 }
    struct Ctx { stats: Stats, dirty: bool }

    fn uneditable_wildcard((_, _): (&mut Stats, bool)) {}

    fn caller_of_wildcard(c: &mut Ctx) {
        uneditable_wildcard((&mut c.stats, false));
    }

    fn main() {}
}
"#;
    let res = run_driver_on_str("wild.rs", src, &["--no-baseline"]);
    assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
    assert_eq!(res.report["verification_status"], "verified");
    assert!(!res.report["uneditable_proposals"].as_array().unwrap().is_empty());
    // Uneditable wildcard callee must NOT leak `stats` preservation to `caller_of_wildcard`!
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "caller_of_wildcard")),
        vec!["final(c).dirty == old(c).dirty"]
    );
}

#[test]
fn test_example_05_loops_with_invariants() {
    let ex = examples_dir().join("05_loops_and_invariants.rs");
    let res = run_driver(&ex, &[]);
    assert_eq!(res.exit_code, 0, "stdout:\n{}\nstderr:\n{}", res.stdout, res.stderr);
    assert_eq!(res.report["convergence_status"], "converged");
    assert_eq!(res.report["verification_status"], "verified");
    assert_eq!(res.report["baseline_verification"]["errors"], 2);
    assert_eq!(res.report["final_verification"]["errors"], 0);
}

#[test]
fn test_stale_contract_rejection_and_fresh_withdrawal() {
    let smoke = examples_dir().join("01_interprocedural_pipeline.rs");
    let converged = run_driver(&smoke, &["--no-baseline"]);
    assert_eq!(converged.exit_code, 0);

    // 1. Mutate the protected `limit` field in the ALREADY annotated file -> stock Verus MUST reject!
    let stale = converged
        .annotated
        .replace("h.pair.0.count = 1;", "h.pair.0.count = 1;\n    h.pair.0.limit = 0;");
    let dir = tempfile::tempdir().unwrap();
    let stale_path = dir.path().join("stale.rs");
    std::fs::write(&stale_path, &stale).unwrap();
    let stale_check = Command::new(stock_verus_bin())
        .env("VERUS_Z3_PATH", z3_bin())
        .arg(&stale_path)
        .output()
        .unwrap();
    assert!(
        !stale_check.status.success(),
        "stock Verus must reject stale `limit` postcondition after mutating `limit`"
    );

    // 2. Fresh inference on the mutated unannotated input (without client's now-false assertion)
    // MUST withdraw `limit` from tick/relay/outer while still keeping `dirty` on relay/outer!
    let orig = std::fs::read_to_string(&smoke).unwrap();
    let mutated = orig
        .replace("h.pair.0.count = 1;", "h.pair.0.count = 1;\n    h.pair.0.limit = 0;")
        .replace("assert(c.stats.limit == n);", "");
    let fresh = run_driver_on_str("mutated.rs", &mutated, &["--no-baseline"]);
    assert_eq!(fresh.exit_code, 0, "stderr: {}", fresh.stderr);
    assert_eq!(fresh.report["verification_status"], "verified");
    assert!(inferred_clauses(find_fn(&fresh.report, "tick")).is_empty());
    assert_eq!(
        inferred_clauses(find_fn(&fresh.report, "relay")),
        vec!["final(c).dirty == old(c).dirty"]
    );
    assert_eq!(
        inferred_clauses(find_fn(&fresh.report, "outer")),
        vec!["final(c).dirty == old(c).dirty"]
    );
}

#[test]
fn test_syntax_preservation_comments_unicode_and_clause_order() {
    let src = r#"// Unicode header: 帧条件自动推理 — αβγ
use vstd::prelude::*;
verus! {
    struct Ctx { a: u32, b: u32, c: u32 }

    fn existing_with_comment(x: &mut Ctx)
        requires x.a < 100,
        ensures
            final(x).a == old(x).a + 1, // preserve trailing comment
        decreases 0int,
    {
        x.a = x.a + 1;
    }

    fn no_trailing_comma(x: &mut Ctx)
        requires x.a < 100
        ensures final(x).a == old(x).a + 1
    {
        x.a = x.a + 1;
    }

    fn before_returns(x: &mut Ctx) -> u32
        returns old(x).a,
    {
        x.a
    }

    fn main() {}
}
"#;
    let res = run_driver_on_str("syntax.rs", src, &["--no-baseline"]);
    assert_eq!(res.exit_code, 0, "stderr:\n{}\nannotated:\n{}", res.stderr, res.annotated);
    assert_eq!(res.report["verification_status"], "verified");
    assert!(res.annotated.contains("// Unicode header: 帧条件自动推理 — αβγ"));
    assert!(res.annotated.contains("// preserve trailing comment"));
    let pos_ens = res.annotated.find("*final(x) == *old(x),").unwrap();
    let pos_ret = res.annotated.find("returns old(x).a,").unwrap();
    assert!(pos_ens < pos_ret, "`ensures` must appear before `returns`");
}

#[test]
fn test_recursive_cutoff_unused_mut_borrow_marks_child_full() {
    let src = r#"use vstd::prelude::*;
verus! {
    struct Node {
        val: u32,
        next: Option<Box<Node>>,
    }

    fn unused_borrow_at_cutoff(n: &mut Node) {
        if let Some(child) = &mut n.next {
            let _unused: &mut Box<Node> = child;
        }
    }

    fn read_only_at_cutoff(n: &mut Node) -> u32 {
        match &n.next {
            Some(child) => child.val,
            None => 0,
        }
    }

    fn main() {}
}
"#;
    let res = run_driver_on_str("rec_cutoff.rs", src, &["--no-baseline"]);
    assert_eq!(res.exit_code, 0, "stderr: {}", res.stderr);
    assert_eq!(res.report["verification_status"], "verified");
    // Mutable borrow at recursive cutoff marks `next` full (even though unused), preserving `val`.
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "unused_borrow_at_cutoff")),
        vec!["final(n).val == old(n).val"]
    );
    // Read-only traversal does NOT trigger cutoff write -> whole Node preserved!
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "read_only_at_cutoff")),
        vec!["*final(n) == *old(n)"]
    );
}

#[test]
fn test_verus_loop_havoc_unverified_retained_honestly() {
    // Calling a helper on the whole `&mut Ctx` inside a loop without a loop invariant produces
    // sound postconditions, which stock Verus cannot discharge automatically without loop invariants.
    // The driver MUST fail verification honestly and retain the annotated file and diff.
    let src = r#"use vstd::prelude::*;
verus! {
    struct Stats { count: u32, limit: u32 }
    struct Ctx { stats: Stats, dirty: bool }

    fn helper(c: &mut Ctx) {
        c.stats.count = 1;
    }

    fn loop_without_invariant(c: &mut Ctx, n: u32) {
        let mut i: u32 = 0;
        while i < n
            decreases n - i,
        {
            helper(c);
            i = i + 1;
        }
    }

    fn main() {}
}
"#;
    let res = run_driver_on_str("loop_gap.rs", src, &["--no-baseline"]);
    assert_ne!(res.exit_code, 0);
    assert_eq!(res.report["convergence_status"], "converged");
    assert_eq!(res.report["verification_status"], "failed");
    assert!(res.annotated.contains("final(c).stats.limit == old(c).stats.limit"));
    assert!(!res.diff.is_empty());
}

#[test]
fn test_breakable_block_and_partial_move_and_module_visibility() {
    let src = r#"use vstd::prelude::*;
verus! {
    mod secret_mod {
        use vstd::prelude::*;
        pub struct OpaqueBox {
            pub shown: u32,
            hidden: u32,
        }
        impl OpaqueBox {
            // Public fn on struct with private field: Verus treats OpaqueBox as opaque in `pub fn` ensures!
            pub fn touch_hidden(&mut self) {
                self.hidden = 1;
            }
            // Private fn inside `secret_mod`: OpaqueBox IS transparent here!
            fn internal_touch_hidden(&mut self) {
                self.hidden = 1;
            }
        }
    }

    struct Stats { count: u32, limit: u32 }
    struct Ctx { left: Stats, right: Stats, dirty: bool }

    fn breakable_block_tuple(c: &mut Ctx, other: &mut Stats, b: bool) {
        let pair = 'blk: {
            if b {
                break 'blk (&mut c.left, other);
            }
            (&mut c.right, other)
        };
        pair.0.count = 1;
        let _ = pair.1.limit;
    }

    fn partial_move_preserves_sibling(c: &mut Ctx, other: &mut Stats) {
        let tup = (&mut c.left, other);
        let first = tup.0;
        first.count = 1;
        let second = tup.1;
        let _ = second.limit;
    }

    fn main() {}
}
"#;
    let res = run_driver_on_str("extras_edge.rs", src, &["--no-baseline"]);
    assert_eq!(res.exit_code, 0, "stderr:\n{}\nannotated:\n{}", res.stderr, res.annotated);
    assert_eq!(res.report["verification_status"], "verified");

    // Public fn omits projecting opaque struct, private fn projects `shown`!
    assert!(inferred_clauses(find_fn(&res.report, "touch_hidden")).is_empty());
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "internal_touch_hidden")),
        vec!["final(self).shown == old(self).shown"]
    );
    // Breakable block carrying tuple of `&mut`: pair.0 -> {c.left, c.right}, pair.1 -> {other}
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "breakable_block_tuple")),
        vec![
            "final(c).dirty == old(c).dirty",
            "final(c).left.limit == old(c).left.limit",
            "final(c).right.limit == old(c).right.limit",
            "*final(other) == *old(other)",
        ]
    );
    // Partial move from tuple preserves untouched sibling `other`!
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "partial_move_preserves_sibling")),
        vec![
            "final(c).dirty == old(c).dirty",
            "final(c).left.limit == old(c).left.limit",
            "final(c).right == old(c).right",
            "*final(other) == *old(other)",
        ]
    );
}

#[test]
fn test_or_pattern_wildcard_verus_resolution_gap_documented() {
    // Sound analyzer infers frames for `(true, x, _) | (false, _, x)`, while upstream Verus's
    // `resolution_inference.rs` fails to emit `has_resolved` for the wildcarded `&mut` in Or-patterns.
    // The driver retains the diff and reports `verification_status: failed` honestly.
    let src = r#"use vstd::prelude::*;
verus! {
    struct Stats { count: u32, limit: u32 }
    struct Ctx { left: Stats, right: Stats, dirty: bool }

    fn or_pattern_wildcard(c: &mut Ctx, flag: bool) {
        match (flag, &mut c.left, &mut c.right) {
            (true, x, _) | (false, _, x) => {
                x.count = 1;
            }
        }
    }

    fn main() {}
}
"#;
    let res = run_driver_on_str("or_wild.rs", src, &["--no-baseline"]);
    assert_ne!(res.exit_code, 0);
    assert_eq!(res.report["convergence_status"], "converged");
    assert_eq!(res.report["verification_status"], "failed");
    assert_eq!(
        inferred_clauses(find_fn(&res.report, "or_pattern_wildcard")),
        vec![
            "final(c).dirty == old(c).dirty",
            "final(c).left.limit == old(c).left.limit",
            "final(c).right.limit == old(c).right.limit",
        ]
    );
}

