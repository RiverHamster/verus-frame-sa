#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"

if [[ ! -x "$ROOT/source/z3" && -z "${VERUS_Z3_PATH:-}" ]]; then
  echo "Z3 not found at $ROOT/source/z3; downloading via source/tools/get-z3.sh..."
  (cd "$ROOT/source" && ./tools/get-z3.sh)
fi

echo "==> Building patched Verus (rust_verify + verus)..."
(cd "$ROOT/source" && cargo build --release -p rust_verify -p verus)

if [[ ! -f "$ROOT/source/target-verus/release/vstd.vir" ]]; then
  echo "==> Building vstd (first build in clean clone)..."
  (cd "$ROOT/source" && cargo build --release && cargo run --release -p cargo-verus -- build --release --manifest-path vstd/Cargo.toml)
fi

echo "==> Building frame-annotate driver..."
(cd "$ROOT/frame-inference/driver" && cargo build --release)

echo "Build complete:"
echo "  analyzer: $ROOT/source/target-verus/release/verus"
echo "  driver:   $ROOT/frame-inference/driver/target/release/frame-annotate"
