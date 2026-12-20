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

TMP_OUT="$(mktemp -d)"
trap 'rm -rf "$TMP_OUT"' EXIT

echo "Analyzer:    $ANALYZER"
echo "Verifier:    $STOCK_VERUS"
echo "Z3:          $Z3_BIN"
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
    --out "$TMP_OUT/${name}_annotated.rs" \
    --diff "$TMP_OUT/${name}.diff" \
    --report "$TMP_OUT/${name}.json"
  echo "--- Diff ($name) ---"
  cat "$TMP_OUT/${name}.diff"
done
