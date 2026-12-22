#!/usr/bin/env bash
# consteval_compare.sh: the large constant evaluator comparison.
# 1. The in-process run: native, compile-time and Z3 folding on generated
#    constants (tests/it/check/consteval.rs, `large_comparison`).
# 2. The engine run: each generated model through TLC and the Z3 engine. Each
#    model has one invariant `vI { cI == <native value> }` per constant.
# Usage: scripts/testing/consteval_compare.sh OUT [SEED]
# Env: TALIA_CONSTEVAL_COUNT (default 12000), TALIA_CONSTEVAL_ENGINE (2400 each for TLC and Z3),
#      CARGO_BUILD_JOBS. TLC runs with 1 worker and a 4096 MB budget.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=$1
seed=${2:-1}
mkdir -p "$out"
TALIA_CONSTEVAL_OUT="$out" TALIA_CONSTEVAL_SEED="$seed" \
  cargo test --test it check::consteval::large_comparison -- --ignored --nocapture
cargo build --bin talia
python3 scripts/testing/consteval_engines.py "$out" target/debug/talia
