#!/bin/bash
# Runs each repro on both engines. Usage: run.sh file [extra check flags].
T=~/talia-selfcheck/selfmodel/talia
one() {
  local file=$1 engine=$2; shift 2
  exec 8>~/talia-selfcheck/runs/.gate.lock
  flock 8
  out=$(timeout 180 "$T" check --engine $engine --timeout 60 "$@" "$file" 2>&1)
  code=$?
  flock -u 8
  echo "--- $file $engine $* exit=$code"
  echo "$out" | grep -E '^(✓|✗|•|error|at most|.*(states|engines disagree|no such|expected|parse|cannot))' | grep -vE '^at most' | head -12
}
f=$1; shift
for e in native tlc parity; do one "$f" "$e" "$@"; done
one "$f" "native --tlc-parity" "$@"
