#!/bin/bash
# Many short real runs, so that the thread order differs, and the stops and switches
# that change the path through the level loop. Run from the repository root.
# Usage: stress_runs.sh OUT REPEATS.
out=$1; repeats=$2
T=${TALIA:-target/release/talia}
MAP=tests/self/worker_pool/trace/pool_map.json
D=tests/self/worker_pool/trace
mkdir -p "$out"
legal=0; bad=0
one() {
  local tag=$1 w=$2 model=$3; shift 3
  TALIA_SPEC_TRACE_LOG="$out/$tag" timeout 120 "$T" check --workers "$w" --engine native "$@" "$model" >"$out/$tag.out" 2>&1
  for log in "$out/$tag".*.jsonl; do
    [ -e "$log" ] || continue
    if timeout 300 python3 scripts/conformance/validate_spec_trace.py --map "$MAP" --log "$log" --talia "$T" >"$log.verdict" 2>&1; then
      legal=$((legal+1))
    else
      bad=$((bad+1)); echo "FAILED $tag w=$w $*:"; cut -c1-220 "$log.verdict"
    fi
  done
}
for r in $(seq 1 "$repeats"); do
  for w in 2 3 4 8; do
    one "tiny.$r.$w" "$w" "$D/tiny_counter.tal"
    one "stop.$r.$w" "$w" "$D/stop_early.tal"
  done
done
for w in 1 2 4 8; do
  one "grow.$w" "$w" "$D/grow_values.tal"
  one "grow-nofront.$w" "$w" "$D/grow_values.tal" --disable-opt intern-front
  one "grow-nokeep.$w" "$w" "$D/grow_values.tal" --disable-opt frontier-values
  one "grow-max.$w" "$w" "$D/grow_values.tal" --max-states 500
  one "tiny-max.$w" "$w" "$D/tiny_counter.tal" --max-states 5
  one "grow-time.$w" "$w" "$D/grow_values.tal" --timeout 1
done
echo "stress: legal=$legal failed=$bad"
