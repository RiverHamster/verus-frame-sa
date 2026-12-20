# Verus Frame Postcondition Inference — Design, Evaluation, and Verification Gaps

## 1. Architecture Overview

The implementation consists of two cleanly separated layers built on Verus `0.2026.12.13.c2ee748` (`c2ee7483d80a0141c54b29955b53c1b4f8774bf6`):

1. **Read-only VIR analyzer (`source/vir/src/frame_inference/` + `source/rust_verify/src/frame_report.rs`)**
   - Hooks into `Verifier::construct_vir_crate` right after `query.get_exportable_crate()` when `--infer-frames <report.json>` is passed (running cleanly on `--no-verify` so missing proofs do not block inference, and deferring file write until after trait-conflict, borrowck, and drop checks pass).
   - **Type eligibility (`types.rs`)**: Implements two distinct cycle-safe reachability queries over instantiated types using `query.get_datatypes_map()`:
     - `contains_mut(T)`: checks whether `T` can carry any `&mut` at any depth across all variants and type arguments (handling owned recursive types like `Node { val: u32, next: Option<Box<Node>> }` without false positives, and conservatively treating unknown/opaque/generic types as `Unknown`).
     - `forbidden(T)`: searches for any `&mut U` where `contains_mut(U) != No`, catching `&mut &mut T`, body-only `&mut Handle<'_>`, and `&mut Option<&mut T>` independently of path truncation.
   - **Modification tree (`mod_tree.rs`)**: Per-root prefix tree (`Clean | Partial | Full { witnesses }`) with prefix absorption, order-independent pointwise join (`Full` dominating), array/slice collapse, second-occurrence recursive named-datatype cutoff (without false cycles on nested tuples like `((u32, u32), u32)`), Verus `ensures`-visibility checks (`is_visible_to_opt`), and `PCell`/interior-mutability omission.
   - **Structured forward dataflow (`analysis.rs`)**: Evaluates checked VIR in exact evaluation order with explicit control-flow exits (`normal`, `returned`, `breaks`, `continues`), component-wise `SlotMap` values for structs/tuples carrying `&mut` leaves, strong updates on definite direct pointer slots, shared pattern binding for `let` and `match` (handling match ergonomics `by_ref`, guarded arms preserving failed guard effects, and `Or`-patterns), and loop header fixed-point iteration.
   - **Contract-only interprocedural reasoning (`contracts.rs`)**: Extracts unconditional `final(slot).path == old(slot).path` (either order, including `*final(slot) == *old(slot)` and top-level conjunctions) from `ensure.0` only—never from callee bodies—and invalidates the complement of preserved paths under each actual target.

2. **Iterative source-rewriting driver (`frame-inference/driver/`)**
   - Standalone Rust package (`frame-annotate`) using vendored `verus_syn` (`../../dependencies/syn`) with `proc-macro2/span-locations`.
   - Matches analyzed functions uniquely inside `verus!` blocks by file, item name, and byte span; verifies signature parameter namability; inserts or appends `ensures` clauses in exact `SignatureSpec` order while preserving comments, trailing commas, indentation, and Unicode; and reparses before/after ASTs to assert that only the intended `ensures` expressions changed.
   - Iterates up to `--max-rounds` (default 8), never feeding uneditable proposals into subsequent rounds, and independently verifies the complete annotated copy with **unmodified stock Verus** (`--verus`) without function filters.

## 2. Evaluation Results (Measured Against Stock Verus `c2ee7483d`)

All five example suites were run with the patched analyzer (`--analyzer`) and independently checked with an unmodified stock Verus binary built from `c2ee7483d` (`--verus`).

| Example | Baseline (Stock Verus) | Rounds | Clauses Added | Analyzed / Rejected / Skipped | Uneditable | Final (Stock Verus) | VIR Analysis | Analyzer Wall | Final Verify |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|
| `01_interprocedural_pipeline` | 5 verified, **1 error** | 5 (converged) | 10 | 5 / 0 / 0 | 0 | **6 verified, 0 errors** | 10 ms | 1681 ms | 339 ms |
| `02_borrows_and_control_flow` | 10 verified, **1 error** | 4 (converged) | 25 | 10 / 0 / 0 | 0 | **11 verified, 0 errors** | 8 ms | 1361 ms | 357 ms |
| `03_aggregates_and_limits` | 11 verified, **1 error** | 3 (converged) | 18 | 10 / 0 / 2 | 0 | **12 verified, 0 errors** | 6 ms | 1049 ms | 374 ms |
| `04_rejected_and_soundness` | 15 verified, **1 error** | 3 (converged) | 4 | 5 / 10 / 2 | 3 | **16 verified, 0 errors** | 7 ms | 1025 ms | 354 ms |
| `05_loops_and_invariants` | 5 verified, **2 errors** | 4 (converged) | 12 | 4 / 0 / 0 | 0 | **7 verified, 0 errors** | 8 ms | 1339 ms | 340 ms |

Across the 5 examples:
- **6 previously failing caller assertions** are automatically verified by stock Verus+Z3 with zero manual frame annotations or intermediate assertions.
- **10 forbidden functions** in `04_rejected_and_soundness` are rejected cleanly with 0 clauses emitted; **3 uneditable proposals** (destructured parameter) are skipped and isolated from callers.
- **Core VIR analysis overhead** is **6–10 ms total** across all rounds; wall time is dominated by rustc frontend invocations per round (~330 ms/round).
- **Automated test suite**: 5 `vir` unit tests, 1 `rust_verify_test` integration test, 1 driver rewrite unit test, and 11 end-to-end tests (including stale-contract mutation/withdrawal, idempotence, round budget limits, recursive cutoffs, module visibility, and documented Verus+Z3 boundaries).

## 3. Verus+Z3 Auto-Verification Findings and Fix Plans

Empirical testing against unmodified stock Verus+Z3 revealed that **all straight-line, branching, pattern-matching, struct/tuple/Box/Vec/array/recursive/method cases** auto-verify without any intermediate assertions—with **two specific cases** where our analyzer's inferred frames are 100% sound yet stock Verus+Z3 cannot prove them automatically:

### Gap 1: Loops that reborrow a sub-struct, pass a whole `&mut` root to a helper, or carry a `&mut` across iterations
- **Observed behavior**:
  - Direct field assignments inside a `while` loop (`c.left.count = i;`) **verify automatically** with zero loop invariants because Verus's `sst_vars.rs` tracks direct field sublocations and only havocs `c.left.count`.
  - However, if a loop contains `let s = &mut c.left; s.count = i;`, calls `helper(c);`, or carries a rebound pointer `let mut r = &mut c.left; while ... { r.count = i; r = &mut c.right; }`, stock Verus's `sst_vars.rs` havocs the entire borrowed place (`c.left` or all of `c`) at the loop header. Without an explicit loop `invariant`, Z3 loses equality with `old(c)` across iterations and rejects the sound postcondition.
  - When the user supplies the loop invariant (as in `05_loops_and_invariants.rs::loop_call_with_invariant`), stock Verus+Z3 verifies immediately.
- **Current handling**: Loop bodies remain in scope for sound postcondition analysis; `frame-annotate` reports `verification_status: "failed"` honestly and retains the annotated copy, diff, and Verus diagnostics (covered by `test_verus_loop_havoc_unverified_retained_honestly`).
- **Plan to fix**:
  1. **Loop frame invariant synthesis (for root-level calls and local sub-borrows)**: During the loop fixed-point pass in `analysis.rs`, record for each `ExprX::Loop` the set of preserved root paths `(root, referent_path)` untouched across the loop body (and reachable on loop entry before any mutation of that path). In the driver, insert `invariant <root>.<path> == old(<root>).<path>,` into the loop header's `verus_syn` invariant list (before `decreases`) for every preserved path whose enclosing variable is mutated/borrowed inside the loop. This makes `loop_sub_borrow` and `loop_call_whole` auto-verify in stock Verus without modifying Verus's AIR encoding.
  2. **Loop-carried mutable references (`let mut r = &mut c.left; while ... { r = &mut c.right; }`)**: Because Verus models `&mut` with prophecy variables (`final`/`has_resolved`), preserving a field through a loop-carried `&mut` requires prophetic loop invariants (`final(r).limit == old(r).limit` / conditional aliasing invariants linking `r` to `c.left` or `c.right`), which is substantially more fragile for Z3; either restrict automated loop-invariant synthesis to non-loop-carried roots or gate prophetic loop invariants behind an opt-in flag.

### Gap 2: Wildcard `_` dropping a `&mut` inside a `PatternX::Or` arm (`(true, x, _) | (false, _, x)`)
- **Observed behavior**:
  - `match (flag, &mut c.left, &mut c.right) { (true, x, y) | (false, y, x) => { x.count = 1; } }` **verifies automatically** in stock Verus+Z3 (all 3 frames: `dirty`, `left.limit`, `right.limit`).
  - `match (flag, &mut c.left, &mut c.right) { (true, x, _) | (false, _, x) => { x.count = 1; } }` **fails in stock Verus+Z3** on `left.limit` and `right.limit` (covered by `test_or_pattern_wildcard_verus_resolution_gap_documented`).
- **Root cause**: Inspecting stock Verus's `--log vir` output shows an upstream incompleteness in `source/vir/src/resolution_inference.rs`: for `PatternX::Or`, Verus emits `assume(has_resolved(x))` for the bound variable `x`, but omits `assume(has_resolved(...))` for the `&mut` scrutinee component matched by `_` in each alternative. Without `has_resolved` on the dropped `&mut`, Z3 leaves its prophecy (`final`) unconstrained.
- **Plan to fix**:
  - **Upstream Verus fix**: Update `resolution_inference.rs` (`moves_and_muts_for_pattern` / `PatternX::Or` handling) so each alternative of an or-pattern resolves any `&mut` subplaces matched by wildcards in that alternative. Because this project checks annotated files with *unmodified* stock Verus, we deliberately did not alter `resolution_inference.rs`.
  - **Source-level workaround**: Bind the unused reference to a named variable (`(true, x, y) | (false, y, x)`) or split into two match arms, both of which stock Verus resolves and verifies automatically.
