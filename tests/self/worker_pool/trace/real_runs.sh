#!/bin/bash
# Real runs of the engine with the spec-trace feature, each log validated with the
# pool model. Run from the repository root, after
# `cargo build --release --features spec-trace`. Usage: real_runs.sh OUT [flags].
# Each line of output names a model, a worker count and the verdict of each search.
out=$1; shift
T=${TALIA:-target/release/talia}
MAP=tests/self/worker_pool/trace/pool_map.json
mkdir -p "$out"
read -r -a models <<< "${MODELS:-$(echo tests/self/worker_pool/trace/*.tal tests/self/result_logic/repros/*.tal)}"
legal=0; bad=0; none=0; undecided=0
for model in "${models[@]}"; do
  name=$(basename "$model" .tal)
  for w in 1 2 4; do
    TALIA_SPEC_TRACE_LOG="$out/$name.w$w" timeout 60 "$T" check --workers "$w" --engine native --timeout 30 "$@" "$model" >"$out/$name.w$w.out" 2>&1
    code=$?
    logs=("$out/$name.w$w".*.jsonl)
    if [ ! -e "${logs[0]}" ]; then none=$((none+1)); echo "NO-LOG $name w$w exit=$code"; continue; fi
    for log in "${logs[@]}"; do
      timeout 200 python3 scripts/conformance/validate_spec_trace.py --map "$MAP" --log "$log" --talia "$T" >"$log.verdict" 2>&1
      case $? in
        0) legal=$((legal+1)); echo "$(head -1 "$log.verdict") exit=$code" ;;
        1) bad=$((bad+1)); echo "FAILED: $log engine-exit=$code"; cut -c1-300 "$log.verdict" ;;
        *) undecided=$((undecided+1)); echo "$(head -1 "$log.verdict" | cut -c1-200)" ;;
      esac
    done
  done
done
echo "legal=$legal failed=$bad undecided=$undecided no-log=$none"
