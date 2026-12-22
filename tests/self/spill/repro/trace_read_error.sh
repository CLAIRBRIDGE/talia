#!/bin/bash
# Repro of a disk read error during a trace read. Run from the repository root.
# Usage: trace_read_error.sh TALIA OUT [check flags]
# The run spills under --memory-limit 64. When states.bin stops growing, the search has
# stored its last state and expands it (a slow guard). The script then truncates
# states.bin, so the trace of `never_last` cannot read its states.
T=$1; out=$2; shift 2
mkdir -p "$out/cache"
XDG_CACHE_HOME="$out/cache" "$T" check --engine native --memory-limit 64 "$@" \
  tests/self/spill/repro/trace_read_error.tal >"$out/run.out" 2>&1 &
pid=$!
file=""
for _ in $(seq 1 600); do
  file=$(ls "$out"/cache/talia/native-spill-*/states.bin 2>/dev/null | head -1)
  [ -n "$file" ] && break
  sleep 0.1
done
[ -n "$file" ] || { echo "no spill file"; wait "$pid"; echo "exit $?"; exit 2; }
size=-1
while kill -0 "$pid" 2>/dev/null; do
  now=$(stat -c %s "$file" 2>/dev/null || echo gone)
  [ "$now" = "$size" ] && break
  size=$now
  sleep 1
done
if kill -0 "$pid" 2>/dev/null; then
  echo "truncate $file at $size bytes"
  truncate -s 0 "$file"
else
  echo "the run ended before the truncate"
fi
wait "$pid"
code=$?
echo "exit $code"
cut -c1-400 "$out/run.out" | tail -8
ls "$out"/cache/talia/ 2>/dev/null | head -3
