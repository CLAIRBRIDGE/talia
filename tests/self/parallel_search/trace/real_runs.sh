#!/bin/bash
# Real runs of the engine with the spec-trace feature, each log validated with the
# search model. Run from the repository root. MAP selects the mode, default direct.
# Usage: real_runs.sh TALIA OUT REPEATS [check flags]. MODELS overrides the models.
T=$1; out=$2; repeats=${3:-3}; shift 3
MAP=${MAP:-tests/self/parallel_search/trace/search_map.json}
mkdir -p "$out"
legal=0; bad=0; undecided=0; nolog=0
read -r -a models <<< "${MODELS:-$(echo tests/self/parallel_search/trace/*.tal tests/self/worker_pool/trace/tiny_counter.tal)}"
for model in "${models[@]}"; do
  name=$(basename "$model" .tal)
  for w in 1 2 4; do
    for r in $(seq 1 "$repeats"); do
      TALIA_SPEC_TRACE_LOG="$out/$name.w$w.r$r" timeout 60 "$T" check --workers "$w" --engine native "$@" "$model" >"$out/$name.w$w.r$r.out" 2>&1
      for log in "$out/$name.w$w.r$r".*.jsonl; do
        [ -e "$log" ] || { nolog=$((nolog+1)); echo "NO LOG $name w$w r$r"; continue; }
        timeout 200 python3 scripts/conformance/validate_spec_trace.py --map "$MAP" --log "$log" --talia "$T" >"$log.verdict" 2>&1
        case $? in
          0) legal=$((legal+1)) ;;
          1) bad=$((bad+1)); echo "NOT LEGAL $log"; cut -c1-260 "$log.verdict" ;;
          *) undecided=$((undecided+1)); cut -c1-400 "$log.verdict" | head -3 ;;
        esac
      done
    done
  done
done
echo "search: legal=$legal not-legal=$bad undecided=$undecided no-log=$nolog"
