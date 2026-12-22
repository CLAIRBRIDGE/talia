#!/bin/bash
# Whether the TLC child outlives a stopped talia (item 3).
# Usage, in a run folder: bash tests/self/stops/repros/children.sh
# Each case runs TLC on wide.tal with its own TMPDIR, stops talia after about
# 8 s, waits 3 s, then lists every process that still has that TMPDIR, and the
# files left in it. Leftover processes are killed by their exact pid.
set -u
ROOT=$PWD
T=$ROOT/target/release/talia
R=$ROOT/tests/self/stops/repros
OUT=$ROOT/out/children
LOCKS=$HOME/talia-selfcheck/runs
mkdir -p "$OUT"

# The pids whose environment holds TMPDIR=$1.
holders() {
  for p in /proc/[0-9]*; do
    if grep -qzxF "TMPDIR=$1" "$p/environ" 2>/dev/null; then echo "${p#/proc/}"; fi
  done
}

# stop NAME SIGNAL|none -- check arguments
stop() {
  local name=$1 sig=$2; shift 3
  while [ "$(free -g | awk '/^Mem:/ {print $7}')" -lt 4 ]; do sleep 30; done
  (
    exec 7>"$LOCKS/.selfmodel.lock"; flock 7
    local dir=$OUT/$name.tmp
    mkdir -p "$dir"
    local start=$(date +%s%N)
    TMPDIR=$dir "$T" check --json --engine tlc --memory-limit 3000 --workers 2 "$@" \
      > "$OUT/$name.json" 2> "$OUT/$name.err" &
    local pid=$!
    if [ "$sig" != none ]; then sleep 8; kill -s "$sig" "$pid"; fi
    wait "$pid"
    local code=$?
    local ms=$(( ($(date +%s%N) - start) / 1000000 ))
    sleep 3
    local left
    left=$(holders "$dir" | tr '\n' ' ')
    local procs=""
    for p in $left; do procs="$procs $p:$(tr '\0' ' ' < "/proc/$p/cmdline" 2>/dev/null | cut -c1-60)"; done
    local files
    files=$(find "$dir" -mindepth 1 -maxdepth 1 | wc -l)
    local size
    size=$(du -sm "$dir" | cut -f1)
    printf '%s exit=%s ms=%s left_processes=[%s] temp_entries=%s temp_mb=%s\n' \
      "$name" "$code" "$ms" "$procs" "$files" "$size" | tee -a "$OUT/summary.txt"
    for p in $left; do kill -KILL "$p" 2>/dev/null; done
  )
}

stop c01_sigterm TERM -- --timeout 120 "$R/wide.tal"
stop c02_sigint INT -- --timeout 120 "$R/wide.tal"
stop c03_timeout none -- --timeout 8 "$R/wide.tal"
stop c04_sigkill KILL -- --timeout 120 "$R/wide.tal"
echo CHILDREN-DONE
