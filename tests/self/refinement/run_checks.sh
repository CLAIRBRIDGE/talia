#!/bin/bash
# Runs the scenarios of refine.tal with the release binary of this tree.
# Usage, from the tree root: run_checks.sh <native|tlc|mut|tlcmut> [scenario...].
# Native and TLC use 4 workers; TLC has a 4 GB budget. Each check has a
# 30 minute limit. One line per scenario: name, engine, exit code, seconds, and
# the state line; then each job that did not give its expected result.
set -u
T=${TALIA_BIN:-target/release/talia}
mode=$1
shift
NATIVE="two_safety three_safety two_wf two_sf two_wf_cwf two_sf_cwf two_wf_csf two_sf_csf three_wf three_sf three_wf_cwf three_sf_csf three_frames_sf sym_wf sym_sf sym_wf_cwf sym_sf_csf"
TLC="two_safety three_safety two_wf two_sf two_wf_cwf two_sf_cwf two_wf_csf two_sf_csf three_wf three_sf three_wf_cwf three_sf_csf three_frames_sf sym_wf sym_sf sym_wf_cwf sym_sf_csf"
MUT="m1 m2 m3 m4 m5 m6 m7 m8 m9 m9_three m9_sym m10_two_sf m10_two_sf_cwf m10_two_sf_csf m10_three_sf m10_three_frames_sf m10_sym_sf m11_two_wf_cwf m11_two_sf m11_sym_wf_cwf"
case "$mode" in
  native) list=${*:-$NATIVE}; flags="--engine native --workers 4" ;;
  tlc) list=${*:-$TLC}; flags="--engine tlc --workers 4 --memory-limit 4096" ;;
  mut) list=${*:-$MUT}; flags="--engine native --workers 4" ;;
  tlcmut) list=${*:-$MUT}; flags="--engine tlc --workers 4 --memory-limit 4096" ;;
  *) echo "usage: run_checks.sh <native|tlc|mut|tlcmut> [scenario...]"; exit 2 ;;
esac
for s in $list; do
  t0=$(date +%s)
  out=$(timeout 1800 "$T" check tests/self/refinement/refine.tal --scenario "$s" $flags --timeout 1800 2>&1)
  code=$?
  echo "== $s $mode exit=$code secs=$(( $(date +%s) - t0 )) $(echo "$out" | grep -m1 ' states' | sed 's/.*scenario //')"
  echo "$out" | grep -E '^(✗|error|•)' | head -8
done
echo "== $mode done"
