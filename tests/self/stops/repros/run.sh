#!/bin/bash
# Runs the stop repros on the release binary, one heavy process at a time.
# Usage, in a run folder: bash tests/self/stops/repros/run.sh [case ...]
# Each line of out/repros/summary.txt gives the exit code, the seconds and, per
# job, engine:property=actual/matched/reason.
set -u
ROOT=$PWD
T=$ROOT/target/release/talia
R=$ROOT/tests/self/stops/repros
F=$R/fake
OUT=$ROOT/out/repros
mkdir -p "$OUT" "$ROOT/cache"
# Spill files stay in the run folder.
export XDG_CACHE_HOME=$ROOT/cache
APALACHE=${TALIA_APALACHE:-$HOME/talia-selfcheck/tools/apalache-0.62.3/bin/apalache-mc}
# STOPS_LOCKS: the folder of the shared lock file on another machine.
LOCKS=${STOPS_LOCKS:-$HOME/talia-selfcheck/runs}

summary() {
  python3 - "$1" <<'PY'
import json, sys
try:
    report = json.load(open(sys.argv[1]))
except Exception:
    print("no JSON report")
    sys.exit(0)
parts = []
for job in report.get("jobs", []):
    if job.get("reason") == "not selected":
        continue
    reason = job.get("reason") or ""
    parts.append(f'{job["engine"]}:{job["property"]}={job["actual"]}/{job.get("matched")}/{reason}')
print(" ".join(parts))
PY
}

wait_memory() {
  while [ "$(free -g | awk '/^Mem:/ {print $7}')" -lt 4 ]; do sleep 30; done
}

# run NAME [VAR=value ...] -- check arguments
run() {
  local name=$1; shift
  local vars=()
  while [ "$1" != "--" ]; do vars+=("$1"); shift; done
  shift
  wait_memory
  (
    exec 7>"$LOCKS/.selfmodel.lock"; flock 7
    local start=$(date +%s%N)
    timeout "${LIMIT:-900}" env "${vars[@]}" "$T" check --json "$@" > "$OUT/$name.json" 2> "$OUT/$name.err"
    local code=$?
    local secs=$(( ($(date +%s%N) - start) / 1000000 ))
    printf '%s exit=%s ms=%s %s\n' "$name" "$code" "$secs" "$(summary "$OUT/$name.json")" | tee -a "$OUT/summary.txt"
  )
}

# signal NAME SIGNAL DELAY [VAR=value ...] -- check arguments
signal() {
  local name=$1 sig=$2 delay=$3; shift 3
  local vars=()
  while [ "$1" != "--" ]; do vars+=("$1"); shift; done
  shift
  wait_memory
  (
    exec 7>"$LOCKS/.selfmodel.lock"; flock 7
    local start=$(date +%s%N)
    env "${vars[@]}" "$T" check --json "$@" > "$OUT/$name.json" 2> "$OUT/$name.err" &
    local pid=$!
    sleep "$delay"
    kill -s "$sig" "$pid"
    wait "$pid"
    local code=$?
    local secs=$(( ($(date +%s%N) - start) / 1000000 ))
    printf '%s exit=%s ms=%s %s\n' "$name" "$code" "$secs" "$(summary "$OUT/$name.json")" | tee -a "$OUT/summary.txt"
  )
}

# The same as run, with SIGXFSZ ignored and a file size limit of 1 MB.
run_small_files() {
  local name=$1; shift
  shift
  wait_memory
  (
    exec 7>"$LOCKS/.selfmodel.lock"; flock 7
    local start=$(date +%s%N)
    timeout 900 bash -c 'trap "" XFSZ; ulimit -f 1024; exec "$0" check --json "$@"' "$T" "$@" > "$OUT/$name.json" 2> "$OUT/$name.err"
    local code=$?
    local secs=$(( ($(date +%s%N) - start) / 1000000 ))
    printf '%s exit=%s ms=%s %s\n' "$name" "$code" "$secs" "$(summary "$OUT/$name.json")" | tee -a "$OUT/summary.txt"
  )
}

CASES=("$@")
selected() {
  [ ${#CASES[@]} -eq 0 ] && return 0
  local c
  for c in "${CASES[@]}"; do [ "$c" = "$1" ] && return 0; done
  return 1
}

N="--engine native --memory-limit 2048"
TLC="--engine tlc --memory-limit 4000 --workers 2"
FJ="TALIA_JAVA=$F/java"

# Native.
selected n01 && run n01_scan_cut -- $N --workers 1 --timeout 1 "$R/scan_cut.tal"
selected n02 && run n02_scan_cut_full -- $N --workers 1 --timeout 300 "$R/scan_cut.tal"
selected n03 && run n03_scan_cut_parity -- $N --workers 1 --tlc-parity --timeout 1 "$R/scan_cut.tal"
selected n04 && run n04_scan_cut_parity_full -- $N --workers 1 --tlc-parity --timeout 300 "$R/scan_cut.tal"
selected n05 && run n05_liveness_cut -- $N --workers 1 --timeout 1 "$R/liveness_cut.tal"
selected n06 && run n06_liveness_full -- $N --workers 1 --timeout 300 "$R/liveness_cut.tal"
selected n07 && run n07_timeout_direct_1w -- $N --workers 1 --timeout 2 "$R/wide.tal"
selected n08 && run n08_timeout_direct_4w -- $N --workers 4 --timeout 2 "$R/wide.tal"
selected n09 && run n09_timeout_ordered -- $N --workers 4 --deterministic --timeout 2 "$R/wide.tal"
selected n10 && run n10_timeout_tlc_parity -- $N --workers 4 --tlc-parity --timeout 2 "$R/wide.tal"
selected n11 && run n11_timeout_early_only -- $N --workers 4 --property early --timeout 2 "$R/wide.tal"
selected n12 && run n12_timeout_early_only_parity -- $N --workers 4 --property early --tlc-parity --timeout 2 "$R/wide.tal"
selected n13 && run n13_max_states -- $N --workers 4 --max-states 10000 --timeout 60 "$R/wide.tal"
selected n14 && run n14_max_millis -- $N --workers 4 --max-millis 1500 --timeout 60 "$R/wide.tal"
selected n15 && run n15_memory_limit -- --engine native --memory-limit 40 --workers 4 --timeout 60 "$R/wide.tal"
selected n16 && run n16_spill_root_unwritable XDG_CACHE_HOME=/proc/talia-none -- --engine native --memory-limit 16 --workers 1 --timeout 60 "$R/../../spill/repro/deadline_compare.tal"
selected n17 && run_small_files n17_spill_write_fails -- --engine native --memory-limit 16 --workers 1 --timeout 60 "$R/../../spill/repro/deadline_compare.tal"
selected n18 && run n18_stop_at_first -- $N --workers 4 --stop-at-first --timeout 60 "$R/wide.tal"
selected n19 && signal n19_sigterm_native TERM 2 -- $N --workers 4 --timeout 60 "$R/wide.tal"
selected n20 && run n20_sim_timeout -- --engine native --simulate 100000000 --depth 50 --seed 1 --timeout 1 "$R/sim.tal"
selected n21 && signal n21_sim_sigterm TERM 1 -- --engine native --simulate 50000 --depth 50 --seed 1 --timeout 120 "$R/sim.tal"
selected n23 && signal n23_sim_sigterm_one_property TERM 1 -- --engine native --simulate 50000 --depth 50 --seed 1 --timeout 120 --property small "$R/sim.tal"
selected n22 && run n22_runtime_error -- $N --workers 1 --timeout 60 "$R/../../result_logic/repros/error_after_violation.tal"
# The stop rule of 2026-11-14: a result that the search recorded is kept.
selected n24 && run n24_max_states_property -- $N --workers 4 --property early --max-states 10000 --timeout 60 "$R/wide.tal"
selected n25 && run n25_max_states_parity_property -- $N --workers 4 --property early --max-states 10000 --tlc-parity --timeout 60 "$R/wide.tal"
selected n26 && run n26_memory_limit_parity_property -- --engine native --memory-limit 64 --workers 4 --property early --tlc-parity --timeout 60 "$R/wide.tal"
selected n27 && run n27_fairness_max_states -- $N --workers 2 --max-states 2000 --timeout 60 "$R/fairness_deadlock.tal"

# TLC.
selected t01 && run t01_tlc_timeout -- $TLC --timeout 10 "$R/wide.tal"
selected t02 && run t02_tlc_max_millis -- $TLC --max-millis 6000 "$R/wide.tal"
selected t03 && run t03_tlc_early_only -- $TLC --property early --timeout 60 "$R/wide.tal"
for mode in complete oom killed no_finish half exit99 unknown_message nothing killed_2115; do
  selected "t_$mode" && run "t_fake_$mode" "$FJ" "FAKE_TLC=$mode" -- $TLC --no-assumption-check --timeout 30 "$R/wide.tal"
done
selected t13 && run t13_parity_timeout -- --engine parity --memory-limit 6000 --workers 2 --timeout 10 "$R/wide.tal"

# Apalache.
FA="TALIA_APALACHE=$F/apalache"
A="--engine apalache --memory-limit 4096"
for mode in oom exit99 nothing; do
  selected "a_$mode" && run "a_fake_$mode" "$FA" "FAKE_APALACHE=$mode" -- $A --timeout 30 "$R/deep.tal"
done
selected a04 && run a04_inductive_step_timeout "$FA" FAKE_APALACHE=step_wait -- $A --inductive below_six --timeout 5 "$R/deep.tal"
selected a05 && run a05_length_short "TALIA_APALACHE=$APALACHE" -- $A --length 3 --timeout 300 "$R/deep.tal"
selected a06 && run a06_length_long "TALIA_APALACHE=$APALACHE" -- $A --length 8 --timeout 300 "$R/deep.tal"

# Z3.
Z="--engine symbolic --memory-limit 2048"
for mode in other timeout crash memory; do
  selected "z_$mode" && run "z_fake_$mode" "TALIA_Z3=$F/z3" "FAKE_Z3=$mode" -- $Z --timeout 30 "$R/deep.tal"
  selected "zi_$mode" && run "zi_fake_$mode" "TALIA_Z3=$F/z3" "FAKE_Z3=$mode" -- $Z --inductive below_six --timeout 30 "$R/deep.tal"
done
selected z05 && LIMIT=30 run z05_fake_hang "TALIA_Z3=$F/z3" FAKE_Z3=hang -- $Z --timeout 2 "$R/deep.tal"
selected z06 && run z06_length_short -- $Z --length 3 --timeout 60 "$R/deep.tal"
selected z07 && run z07_length_long -- $Z --length 8 --timeout 60 "$R/deep.tal"

# parity-symbolic.
PS="--engine parity-symbolic --memory-limit 4096"
selected p01 && run p01_hidden_violation "TALIA_APALACHE=$F/apalache-wrap" "REAL_APALACHE=$APALACHE" -- $PS --timeout 60 "$R/ps_hidden.tal"
selected p02 && run p02_hidden_violation_symbolic -- $Z --timeout 60 "$R/ps_hidden.tal"
selected p03 && run p03_temporal_skipped "TALIA_APALACHE=$APALACHE" -- $PS --timeout 120 "$R/ps_temporal.tal"
selected p04 && run p04_temporal_symbolic -- $Z --timeout 60 "$R/ps_temporal.tal"

# The item: `|| False` at a stopped state, with and without `simplify`.
selected i00 && (
  exec 7>"$LOCKS/.selfmodel.lock"; flock 7
  rm -rf "$OUT/or_false_tla"
  "$T" compile --out "$OUT/or_false_tla" "$R/or_false.tal" > /dev/null 2>&1
  echo "i00_or_false_text: $(grep -h 'a3 ==' -A2 "$OUT"/or_false_tla/*.tla | tr '\n' ' ')" | tee -a "$OUT/summary.txt"
)
selected i01 && run i01_or_false_tlc -- $TLC --timeout 120 "$R/or_false.tal"
selected i02 && run i02_or_false_tlc_no_simplify -- $TLC --timeout 120 --disable-opt tla-simplify "$R/or_false.tal"
selected i03 && run i03_or_false_parity -- --engine parity --memory-limit 6000 --workers 2 --timeout 120 "$R/or_false.tal"
selected i04 && run i04_or_false_parity_no_simplify -- --engine parity --memory-limit 6000 --workers 2 --timeout 120 --disable-opt tla-simplify "$R/or_false.tal"
selected i05 && run i05_or_false_native_parity -- $N --tlc-parity --timeout 120 "$R/or_false.tal"
exit 0
