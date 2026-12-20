#![feature(rustc_private)]
#[macro_use]
mod common;
use common::*;

use std::process::Command;

fn run_infer_frames_on_code(code: &str) -> serde_json::Value {
    let dir = tempfile::tempdir().expect("tempdir");
    let src_path = dir.path().join("frame_test.rs");
    let report_path = dir.path().join("report.json");
    std::fs::write(&src_path, code).expect("write test source");

    let profile_dir = verus_target_profile_dir();
    let verus_bin = profile_dir.join(if cfg!(target_os = "windows") { "verus.exe" } else { "verus" });

    let output = Command::new(&verus_bin)
        .arg("--no-verify")
        .arg("--infer-frames")
        .arg(&report_path)
        .arg(&src_path)
        .output()
        .expect("failed to invoke verus --infer-frames");

    assert!(
        output.status.success(),
        "verus --infer-frames failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let raw = std::fs::read_to_string(&report_path).expect("read report.json");
    serde_json::from_str(&raw).expect("parse report.json")
}

#[test]
fn test_infer_frames_smoke_and_rejections() {
    let report = run_infer_frames_on_code(
        r#"
use vstd::prelude::*;
verus! {
    struct Stats { count: u32, limit: u32 }
    struct Ctx { stats: Stats, dirty: bool }
    struct Handle<'a> { pair: (&'a mut Stats, bool) }

    fn tick(h: Handle<'_>) {
        h.pair.0.count = 1;
    }

    fn rej_nested(pp: &mut &mut Stats, c: &mut Ctx) {
        pp.count = 1;
        c.dirty = true;
    }

    fn main() {}
}
"#,
    );

    assert_eq!(report["schema_version"], 1);
    let fns = report["functions"].as_array().expect("functions array");
    let tick = fns.iter().find(|f| f["item_name"] == "tick").expect("tick");
    assert_eq!(tick["status"], "analyzed");
    let proposed: Vec<&str> = tick["proposed_clauses"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["rendered"].as_str().unwrap())
        .collect();
    assert_eq!(proposed, vec!["final(h.pair.0).limit == old(h.pair.0).limit"]);

    let rej = fns.iter().find(|f| f["item_name"] == "rej_nested").expect("rej_nested");
    assert_eq!(rej["status"], "rejected");
    assert!(rej["proposed_clauses"].as_array().unwrap().is_empty());
}
