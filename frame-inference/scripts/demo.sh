#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
ANALYZER="${FRAME_ANALYZER:-$ROOT/source/target-verus/release/verus}"
STOCK_VERUS="${FRAME_STOCK_VERUS:-$ANALYZER}"
Z3_BIN="${VERUS_Z3_PATH:-$ROOT/source/z3}"
DRIVER="$ROOT/frame-inference/driver/target/release/frame-annotate"

if [[ ! -x "$DRIVER" || ! -x "$ANALYZER" ]]; then
  echo "Binaries not built yet; running build.sh..."
  "$ROOT/frame-inference/scripts/build.sh"
fi

OUT_DIR="${FRAME_DEMO_OUT:-$ROOT/frame-inference/demo-output}"
mkdir -p "$OUT_DIR"

echo "Analyzer:    $ANALYZER"
echo "Verifier:    $STOCK_VERUS"
echo "Z3:          $Z3_BIN"
echo "Output dir:  $OUT_DIR"
echo

for example in "$ROOT"/frame-inference/examples/0*.rs; do
  name="$(basename "$example" .rs)"
  echo "============================================================"
  echo "Example: $name"
  echo "============================================================"
  "$DRIVER" "$example" \
    --analyzer "$ANALYZER" \
    --verus "$STOCK_VERUS" \
    --z3 "$Z3_BIN" \
    --max-rounds 8 \
    --out "$OUT_DIR/${name}_annotated.rs" \
    --diff "$OUT_DIR/${name}.diff" \
    --report "$OUT_DIR/${name}.json"
  echo "--- Diff ($name) ---"
  cat "$OUT_DIR/${name}.diff"
done

echo
echo "Annotated sources, diffs, and JSON reports saved in: $OUT_DIR"
