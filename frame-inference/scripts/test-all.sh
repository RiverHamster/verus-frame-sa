#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
export FRAME_ANALYZER="${FRAME_ANALYZER:-$ROOT/source/target-verus/release/verus}"
export FRAME_STOCK_VERUS="${FRAME_STOCK_VERUS:-$FRAME_ANALYZER}"
export VERUS_Z3_PATH="${VERUS_Z3_PATH:-$ROOT/source/z3}"

echo "==> 1/4: VIR frame_inference unit tests"
(cd "$ROOT/source" && cargo test -p vir frame_inference)

echo "==> 2/4: rust_verify_test integration test"
(cd "$ROOT/source" && cargo test --release -p rust_verify_test --test frame_inference)

echo "==> 3/4: frame-annotate driver unit + end-to-end tests"
(cd "$ROOT/frame-inference/driver" && cargo test)

echo "==> 4/4: Running demo across all examples"
"$ROOT/frame-inference/scripts/demo.sh" >/dev/null

echo
echo "All frame-inference unit, integration, e2e, and example checks passed."
