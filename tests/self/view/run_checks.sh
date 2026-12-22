#!/usr/bin/env bash
# Runs of tests/self/view/NOTES.md. Run from the repository root after a build:
#   bash tests/self/view/run_checks.sh [talia binary] [output folder]
# One heavy process at a time: TLC and Apalache runs are sequential, TLC uses 1 worker.
# --memory-limit 4000 gives a JVM about 3 GB of heap (src/memory.rs); --engine parity
# splits its budget in two, so it gets 8000. Temporary files go under the output folder.
set -u
TALIA=${1:-target/release/talia}
OUT=${2:-view-runs}
DIR=tests/self/view
mkdir -p "$OUT/tmp"
export TMPDIR="$PWD/$OUT/tmp"

run() {
  local name=$1
  shift
  "$TALIA" check --memory-limit "${MEM:-4000}" "$@" > "$OUT/$name.txt" 2>&1
  echo "exit $?" >> "$OUT/$name.txt"
}

for model in merge_count trace_steps fair_enabled kept_order refine_view refine_plain; do
  run "$model.native" "$DIR/$model.tal" --json --workers 1
  run "$model.native.text" "$DIR/$model.tal" --workers 1
  run "$model.tlc" "$DIR/$model.tal" --engine tlc --workers 1 --json
done

# Q5: which state is kept.
run kept_order.deterministic "$DIR/kept_order.tal" --deterministic --workers 1
run kept_order.deterministic.w4 "$DIR/kept_order.tal" --deterministic --workers 4
run kept_order.w4 "$DIR/kept_order.tal" --workers 4
for i in $(seq 1 20); do
  run "kept_race.w1.$i" "$DIR/kept_race.tal" --workers 1
  run "kept_race.w4.$i" "$DIR/kept_race.tal" --workers 4
  run "kept_race.w4det.$i" "$DIR/kept_race.tal" --workers 4 --deterministic
done
run kept_race.tlc "$DIR/kept_race.tal" --engine tlc --workers 1
for i in $(seq 1 10); do
  run "kept_race_slow.w1.$i" "$DIR/kept_race_slow.tal" --workers 1
  run "kept_race_slow.w4.$i" "$DIR/kept_race_slow.tal" --workers 4
  run "kept_race_slow.w4det.$i" "$DIR/kept_race_slow.tal" --workers 4 --deterministic
done
run kept_race_slow.tlc "$DIR/kept_race_slow.tal" --engine tlc --workers 1

# Q6: the bounded engines and the two parity engines.
run merge_count.symbolic "$DIR/merge_count.tal" --engine symbolic --length 5
run merge_count.apalache "$DIR/merge_count.tal" --engine apalache --length 5
MEM=8000 run merge_count.parity_symbolic "$DIR/merge_count.tal" --engine parity-symbolic --length 5
MEM=8000 run merge_count.parity "$DIR/merge_count.tal" --engine parity --workers 1
MEM=8000 run refine_view.parity "$DIR/refine_view.tal" --engine parity --workers 1

# TLC directly on the emitted text of merge_count.tal (Q4).
"$TALIA" compile --out "$OUT/mc_tla" "$DIR/merge_count.tal" > /dev/null
for c in with_cap__reaches_three with_cap__returns_to_one with_parity__reaches_three; do
  (cd "$OUT/mc_tla" && "$TALIA_JAVA" -Xmx3000m -Djava.io.tmpdir="$TMPDIR" -cp "$TALIA_TLC_JAR" \
    tlc2.TLC -workers 1 -metadir "$TMPDIR/$c" -config "$c.cfg" Model.tla) > "$OUT/tlc_direct.$c.txt" 2>&1
done
