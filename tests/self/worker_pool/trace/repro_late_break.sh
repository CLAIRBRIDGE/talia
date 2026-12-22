#!/bin/bash
# Regression for a model error that real runs found. A stop at worker_levels.rs:57
# or :60 leaves the level loop after the collection step, and pool.tal once had no
# such path. The timeout must pass during a merge, so this tries several times. Each
# log that ends with that path must be legal. Run from the repository root, after a
# build with the spec-trace feature. Usage: repro_late_break.sh OUT [TRIES].
out=$1; tries=${2:-8}
T=${TALIA:-target/release/talia}
MAP=tests/self/worker_pool/trace/pool_map.json
MODEL=tests/self/result_logic/repros/expect_deadlock_timeout.tal
mkdir -p "$out"
late=0; bad=0
for i in $(seq 1 "$tries"); do
  TALIA_SPEC_TRACE_LOG="$out/late.$i" timeout 60 "$T" check --workers 1 --engine native --timeout "$((i + 2))" "$MODEL" >/dev/null 2>&1
  log="$out/late.$i.0.jsonl"
  timeout 200 python3 scripts/conformance/validate_spec_trace.py --map "$MAP" --log "$log" --talia "$T" >"$log.verdict" 2>&1 || bad=$((bad+1))
  ending=$(tail -2 "$log" | grep -c '"collect_choice"\|"collect_sweep"')
  late=$((late+ending))
  echo "try $i: late-break=$ending $(head -1 "$log.verdict" | cut -c1-120)"
done
echo "logs with the late break: $late; logs not legal: $bad"
[ "$bad" -eq 0 ]
