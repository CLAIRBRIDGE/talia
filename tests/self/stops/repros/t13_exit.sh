#!/bin/bash
# T13: the exit codes of real TLC in the cases that the reader takes as Holds
# without exit code 0 (message 2115 under allow Deadlock, message 2253).
# Usage, in a run folder: bash tests/self/stops/repros/t13_exit.sh
set -u
ROOT=$PWD
T=$ROOT/target/release/talia
R=$ROOT/tests/self/stops/repros
OUT=$ROOT/out/t13
mkdir -p "$OUT"
export REAL_JAVA=$TALIA_JAVA
for model in "$ROOT/tests/fixtures/parity/p10-empty-dependent-step.tal" "$R/init_no_successor.tal" "$ROOT/tests/self/result_logic/repros/tautology_deadlock.tal" "$ROOT/tests/self/result_logic/repros/tlc_temporal_terminal_init.tal"; do
  name=$(basename "$model" .tal)
  (
    exec 7>"$HOME/talia-selfcheck/runs/.selfmodel.lock"; flock 7
    JAVA_LOG=$OUT/$name.log TALIA_JAVA=$R/fake/java-log "$T" check --json --engine tlc \
      --workers 1 --memory-limit 2000 --timeout 120 "$model" > "$OUT/$name.json" 2> "$OUT/$name.err"
    echo "$name talia_exit=$?"
    grep -v "exit=0 messages=\[\]" "$OUT/$name.log"
    python3 -c "import json,sys; r=json.load(open(sys.argv[1])); print(' '.join(j['property']+'='+j['actual'] for j in r['jobs']))" "$OUT/$name.json"
  )
done
echo T13-DONE
