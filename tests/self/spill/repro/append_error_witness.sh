#!/bin/bash
# Repro of a disk append error after a violation was recorded in the same level.
# Run from the repository root. Usage: append_error_witness.sh TALIA OUT
# 1. A run with --engine-log gives the bytes of one spilled row (the `spill` event).
# 2. A run under a file size limit that falls inside the last level. SIGXFSZ is
#    ignored, so the write returns EFBIG and the append returns an error.
T=$1; out=$2
mkdir -p "$out/cache"
model=tests/self/spill/repro/append_error_witness.tal
XDG_CACHE_HOME="$out/cache" "$T" check --engine native --workers 1 \
  --memory-limit 64 --engine-log "$out/control.log" "$model" >"$out/control.out" 2>"$out/control.err"
echo "control exit $?"
spill=$(grep -m1 '"event":"spill"' "$out/control.log")
echo "$spill"
grep -E "never_last|states" "$out/control.out" | head -3
states=$(echo "$spill" | sed -E 's/.*"states":([0-9]+).*/\1/')
bytes=$(echo "$spill" | sed -E 's/.*"bytes":([0-9]+).*/\1/')
row=$(awk -v b="$bytes" -v s="$states" 'BEGIN {printf "%d", b / s}')
[ -n "$row" ] && [ "$row" -gt 0 ] || { echo "no row size"; exit 2; }
# Chain rows (12001) and half of the wide level (1000 of 2000).
limit_kb=$(( (12001 + 1000) * row / 1024 ))
echo "row bytes $row, file size limit ${limit_kb} KiB"
( trap '' XFSZ; ulimit -f "$limit_kb"
  XDG_CACHE_HOME="$out/cache" exec "$T" check --engine native --workers 1 --memory-limit 64 "$model" ) \
  >"$out/limited.out" 2>&1
echo "limited exit $?"
cut -c1-300 "$out/limited.out" | tail -12
ls "$out"/cache/talia/ 2>/dev/null | head -3
