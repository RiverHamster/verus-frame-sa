# Verus Frame Postcondition Inference

Automatic, sound inference of mutable-reference frame postconditions (`final(x).f == old(x).f`) for Verus `exec` functions, paired with a `verus_syn` source-rewriting driver and independent verification via unmodified stock Verus.

- **Base upstream commit**: `c2ee7483d80a0141c54b29955b53c1b4f8774bf6` (`release/0.2026.12.13.c2ee748`)
- **Pinned Rust toolchain**: `1.100.1` (from [`../rust-toolchain.toml`](../rust-toolchain.toml))
- **Inspect project diff from a full clone**:
  ```sh
  git diff --stat c2ee7483d80a0141c54b29955b53c1b4f8774bf6 HEAD
  ```

## Layout

```text
source/vir/src/frame_inference/     Read-only VIR analysis (types, mod_tree, contracts, dataflow)
source/rust_verify/src/             `--infer-frames <report.json>` CLI hook & SourceMap span resolver
source/rust_verify_test/tests/      Verus frontend integration test (`frame_inference.rs`)
frame-inference/
  README.md                         This file
  driver/                           Standalone `frame-annotate` Cargo package (with Cargo.lock)
  examples/                         5 readable examples + expected unified diffs (`examples/expected/`)
  scripts/                          Build, demo, and full test suite scripts
  report/                           Design overview, measured results, and Verus+Z3 verification gaps
```

## Quick Start

### 1. Build patched Verus and `frame-annotate`

```sh
./frame-inference/scripts/build.sh
```

This downloads Z3 into `source/z3` if absent, builds `rust_verify` + `verus` (and `vstd` on a clean clone), and builds `frame-inference/driver/target/release/frame-annotate`.

### 2. Run the demo across all examples

```sh
./frame-inference/scripts/demo.sh
```

Edited source files (with `/* > auto-derived */` marking each derived postcondition), diffs, and JSON reports are written to the git-ignored directory `frame-inference/demo-output/` (override via `FRAME_DEMO_OUT`).

To independently verify annotated copies with a separate **stock** Verus binary built from `c2ee7483d`:

```sh
FRAME_STOCK_VERUS=/path/to/stock/verus ./frame-inference/scripts/demo.sh
```

### 3. Annotate a single file

```sh
./frame-inference/driver/target/release/frame-annotate \
    frame-inference/examples/01_interprocedural_pipeline.rs \
    --analyzer ./source/target-verus/release/verus \
    --verus /path/to/stock/verus \
    --max-rounds 8 \
    --out /tmp/annotated.rs \
    --diff /tmp/annotated.diff \
    --report /tmp/report.json
```

### 4. Reproduce the entire test suite (single command)

```sh
./frame-inference/scripts/test-all.sh
```

Or with an independent stock Verus binary:

```sh
FRAME_STOCK_VERUS=/path/to/stock/verus ./frame-inference/scripts/test-all.sh
```

## Examples

| Example | Demonstrates | Expected Diff |
|---|---|---|
| [`examples/01_interprocedural_pipeline.rs`](examples/01_interprocedural_pipeline.rs) | 3-hop interprocedural contract propagation (`tick -> relay -> outer -> client`), `Handle` struct holding `&mut` tuple, block-valued tuple, destructuring, tuple match | [`01_interprocedural_pipeline.diff`](examples/expected/01_interprocedural_pipeline.diff) |
| [`examples/02_borrows_and_control_flow.rs`](examples/02_borrows_and_control_flow.rs) | Chained borrows, strong-update rebinding, component-wise branch tuple join, slot swaps, match ergonomics, guarded arms, or-patterns, early returns, inherent `impl` methods | [`02_borrows_and_control_flow.diff`](examples/expected/02_borrows_and_control_flow.diff) |
| [`examples/03_aggregates_and_limits.rs`](examples/03_aggregates_and_limits.rs) | Nested tuples `((u32, u32), u32)`, `Box<Stats>`, array collapse, `Vec::push`, owned recursive `Node`, enum match, `PCell` omission, direct loop field writes | [`03_aggregates_and_limits.diff`](examples/expected/03_aggregates_and_limits.diff) |
| [`examples/04_rejected_and_soundness.rs`](examples/04_rejected_and_soundness.rs) | All 10 rejection rules (`&mut &mut`, body `&mut Handle`, returned `&mut`, enum/array/Box slots), cross-slot & conditional ensures ignored, parent/reversed facts accepted, uneditable destructured parameter isolated | [`04_rejected_and_soundness.diff`](examples/expected/04_rejected_and_soundness.diff) |
| [`examples/05_loops_and_invariants.rs`](examples/05_loops_and_invariants.rs) | Direct field writes in loops (no invariant needed) and helper calls in loops with explicit loop invariants | [`05_loops_and_invariants.diff`](examples/expected/05_loops_and_invariants.diff) |

## Scope, Limitations, and Verification Gaps

- **Scope**: Single-file `verus!` inputs, local synchronous `exec` functions and inherent `impl` methods with bodies, direct `&mut` parameters and `&mut` leaves inside structs/tuples, and statically resolved calls.
- **Rejected conservatively (0 clauses emitted)**: Nested mutable references (`&mut T` where `T` can contain `&mut`, anywhere in signature or body), functions returning `&mut` (bare or aggregated), callers of exec functions returning `&mut`, mutable references inside enums/unions/arrays/`Box`, and indirect writes to pointer slots.
- **Known Verus+Z3 auto-verification boundaries** (see [`report/design-and-evaluation.md`](report/design-and-evaluation.md) for full root-cause analysis and fix plans):
  1. Loops that reborrow a sub-struct, pass a whole `&mut` root to a helper, or carry a `&mut` across iterations require loop invariants for stock Verus's `sst_vars.rs` loop havoc to discharge the inferred postcondition.
  2. Wildcard `_` dropping a `&mut` inside an or-pattern (`(true, x, _) | (false, _, x)`) hits an upstream `resolution_inference.rs` incompleteness; binding the unused `&mut` (`(true, x, y) | (false, y, x)`) verifies automatically.
