#!/bin/bash
# Which search path each graph of a run takes, from the `.paths` file that a build
# with the spec-trace feature writes. Run from the repository root.
# Usage: [FLAGS="--deterministic"] path_report.sh TALIA OUT MODEL...
T=$1; out=$2; shift 2
mkdir -p "$out"
for model in "$@"; do
  name=$(basename "$model" .tal)
  for w in 1 2 4; do
    TALIA_SPEC_TRACE_LOG="$out/$name.w$w" timeout 60 "$T" check --workers "$w" --engine native --timeout 30 $FLAGS "$model" >"$out/$name.w$w.out" 2>&1
    code=$?
    paths=$(grep -h '"path"' "$out/$name.w$w.paths" 2>/dev/null | grep -v explore_graph | sed -E 's/.*"path":"([a-z_]+)".*/\1/' | sort | uniq -c | awk '{printf "%s x%s ", $2, $1}')
    head=$(grep -m1 explore_graph "$out/$name.w$w.paths" 2>/dev/null | sed -E 's/.*"workers":[0-9]+,//; s/[{}"]//g')
    logs=$(ls "$out/$name.w$w".*.jsonl 2>/dev/null | wc -l)
    echo "$name w$w exit=$code logs=$logs: ${paths:-no explore_graph call} [$head]"
  done
done
