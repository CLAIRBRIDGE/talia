#!/usr/bin/env bash
# Runs of the view-safety definition. Run from the repository root after a release build:
#   bash tests/self/view/run_safety.sh PART [talia binary] [output folder]
# PART is A (TLC behaviour), C (prototype inputs and checks), D (order cost) or E
# (order_c2_miss.tal).
# One heavy process at a time: every run below is sequential. --memory-limit 4000 gives
# a JVM about 3 GB of heap (src/memory.rs); --engine parity gets 8000 (split in two).
set -u
PART=${1:?part A, C, D or E}
TALIA=${2:-target/release/talia}
OUT=${3:-vs-runs}
DIR=tests/self/view
mkdir -p "$OUT/$PART/tmp"
export TMPDIR="$PWD/$OUT/$PART/tmp"

run() {
  local name=$1
  shift
  "$TALIA" check --memory-limit "${MEM:-4000}" "$@" > "$OUT/$PART/$name.txt" 2>&1
  echo "exit $?" >> "$OUT/$PART/$name.txt"
}

timed() {
  local name=$1
  shift
  local start end
  start=$(date +%s.%N)
  run "$name" "$@"
  end=$(date +%s.%N)
  echo "seconds $(awk -v a="$start" -v b="$end" 'BEGIN { printf "%.2f", b - a }')" >> "$OUT/$PART/$name.txt"
}

case "$PART" in
A)
  "$TALIA" fmt --check "$DIR"/*.tal > "$OUT/A/fmt.txt" 2>&1
  echo "exit $?" >> "$OUT/A/fmt.txt"
  # E-A1, E-A2: which state TLC keeps, 1 and 4 workers, 10 runs each.
  for i in $(seq 1 10); do
    run "kept_order.tlc.w1.$i" "$DIR/kept_order.tal" --engine tlc --workers 1
    run "kept_order.tlc.w4.$i" "$DIR/kept_order.tal" --engine tlc --workers 4
    run "kept_race_slow.tlc.w1.$i" "$DIR/kept_race_slow.tal" --engine tlc --workers 1
    run "kept_race_slow.tlc.w4.$i" "$DIR/kept_race_slow.tal" --engine tlc --workers 4
  done
  # E-A3, E-A4: where TLC reads an atom, and which edge it keeps.
  for model in tlc_atom_place tlc_edge_drop tlc_edge_drop_swapped; do
    run "$model.native" "$DIR/$model.tal" --workers 1
    run "$model.tlc" "$DIR/$model.tal" --engine tlc --workers 1
    MEM=8000 run "$model.parity" "$DIR/$model.tal" --engine parity --workers 1
  done
  ;;
C)
  # Prototype (view_safety.py): graph of the model without the view, then the strict
  # and weak oracles, the replay of the search with the view, and C2 at depth 0 and 2.
  # The no-view copy is written next to the original (for `use`), named _probe_*.tal.
  while read -r file spec key; do
    probe="$(dirname "$file")/_probe_${key//./_}.tal"
    python3 "$DIR/view_safety.py" --variant "$file" "$spec" "$probe"
    "$TALIA" check "$probe" --json --graph --workers 1 --memory-limit 4000 \
      > "$OUT/C/$key.graph.json" 2> "$OUT/C/$key.graph.err"
    python3 "$DIR/view_safety.py" "$key" "$OUT/C/$key.graph.json" --depth 0 > "$OUT/C/$key.d0.json" 2>&1
    python3 "$DIR/view_safety.py" "$key" "$OUT/C/$key.graph.json" --depth 2 > "$OUT/C/$key.d2.json" 2>&1
    run "$key.with_view" "$file" --workers 1 --json
  done <<'LIST'
tests/self/view/merge_count.tal with_parity merge_count.with_parity
tests/self/view/merge_count.tal with_cap merge_count.with_cap
tests/self/view/c2_miss.tal with_parity c2_miss.with_parity
tests/self/view/c2_miss.tal with_cap c2_miss.with_cap
tests/self/view/tlc_atom_place.tal with_cap tlc_atom_place.with_cap
tests/self/view/tlc_edge_drop.tal with_view tlc_edge_drop.with_view
tests/self/view/kept_order.tal main kept_order.main
tests/self/view/kept_race_slow.tal main kept_race_slow.main
tests/self/view/fair_enabled.tal with_view fair_enabled.with_view
tests/fixtures/meaning/view_multi.tal main view_multi.main
tests/fixtures/meaning/view_hidden.tal main view_hidden.main
tests/fixtures/meaning/view_hidden_step.tal main view_hidden_step.main
tests/fixtures/constraints/view.tal main constraints_view.main
tests/fixtures/constraints/combined.tal main constraints_combined.main
tests/fixtures/constraints/instance-clauses/model.tal main instance_clauses.main
tests/tlc-regression/test-model/Github1487/model.tal regression_spec Github1487.regression_spec
tests/tlc-regression/test-model/LazySetPredDiskStateQueue/model.tal regression_spec LazySetPredDiskStateQueue.regression_spec
tests/tlc-regression/test-model/LazySetPredDiskStateQueue__b/model.tal regression_spec LazySetPredDiskStateQueue__b.regression_spec
tests/tlc-regression/test-model/LazyValueDiskStateQueue/model.tal regression_spec LazyValueDiskStateQueue.regression_spec
LIST
  # C1 by hand: the SMT files in c1/.
  for f in "$DIR"/c1/*.smt2; do
    timeout 60 "$TALIA_Z3" "$f" > "$OUT/C/z3.$(basename "$f" .smt2).txt" 2>&1
    echo "exit $?" >> "$OUT/C/z3.$(basename "$f" .smt2).txt"
  done
  # Can the Z3 encoder of talia take the three ports at all (a condition for C1)?
  for port in examples/public/ports/FiniteMonotonic/mc_distributed_replicated_log.tal \
    examples/public/ports/ewd998/mc_ewd998_chan_id.tal \
    examples/public/ports/NanoBlockchain/model.tal; do
    name=$(basename "$(dirname "$port")")
    timeout 600 "$TALIA" check "$port" --engine symbolic --length 1 --memory-limit 4000 \
      > "$OUT/C/symbolic.$name.txt" 2>&1
    echo "exit $?" >> "$OUT/C/symbolic.$name.txt"
  done
  ;;
D)
  # Owner option 1 (a view forces a fixed order): the default search against the
  # ordered search (--deterministic) on the ports with a view. Indication only: the
  # machine is shared and not a timing machine.
  NANO=examples/public/ports/NanoBlockchain/model.tal
  for i in 1 2 3; do
    timed "nano_small.default.w4.$i" "$NANO" --scenario nano_small --workers 4
    timed "nano_small.det.w4.$i" "$NANO" --scenario nano_small --workers 4 --deterministic
    timed "nano_small.default.w1.$i" "$NANO" --scenario nano_small --workers 1
  done
  EWD=examples/public/ports/ewd998/mc_ewd998_chan_id.tal
  FM=examples/public/ports/FiniteMonotonic/mc_distributed_replicated_log.tal
  for i in 1 2; do
    timed "ewd998.default.w4.$i" "$EWD" --workers 4
    timed "ewd998.det.w4.$i" "$EWD" --workers 4 --deterministic
    timed "fm.default.w4.$i" "$FM" --workers 4
    timed "fm.det.w4.$i" "$FM" --workers 4 --deterministic
  done
  # nano_small (3,003 states) and ewd998 (14 states) run in about a second: start-up
  # dominates. The larger Nano scenarios, with a time limit.
  for scenario in nano_medium nano_large; do
    for i in 1 2; do
      timed "$scenario.default.w4.$i" "$NANO" --scenario "$scenario" --workers 4
      timed "$scenario.det.w4.$i" "$NANO" --scenario "$scenario" --workers 4 --deterministic
    done
  done
  ;;
E)
  # Part D: an unsafe view that C2 misses and whose verdict depends on the order.
  "$TALIA" fmt --check "$DIR/order_c2_miss.tal" > "$OUT/E/fmt.txt" 2>&1
  echo "exit $?" >> "$OUT/E/fmt.txt"
  run order_c2_miss.default.w1 "$DIR/order_c2_miss.tal" --workers 1
  run order_c2_miss.default.w4 "$DIR/order_c2_miss.tal" --workers 4
  run order_c2_miss.det.w1 "$DIR/order_c2_miss.tal" --workers 1 --deterministic
  run order_c2_miss.tlc "$DIR/order_c2_miss.tal" --engine tlc --workers 1
  probe="$DIR/_probe_order_c2_miss_main.tal"
  python3 "$DIR/view_safety.py" --variant "$DIR/order_c2_miss.tal" main "$probe"
  "$TALIA" check "$probe" --json --graph --workers 1 > "$OUT/E/order_c2_miss.graph.json" 2>/dev/null
  for d in 0 1; do
    python3 "$DIR/view_safety.py" order_c2_miss.main "$OUT/E/order_c2_miss.graph.json" --depth "$d" \
      > "$OUT/E/order_c2_miss.d$d.json" 2>&1
  done
  ;;
esac
