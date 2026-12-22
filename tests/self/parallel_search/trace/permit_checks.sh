#!/bin/bash
# Repair 2b, worker side: runs the permit scenarios of search.tal (safety, witnesses, progress)
# and the mutants of permit_mutations.py. Usage: permit_checks.sh OUT_DIR [CHECK_BIN [CPUS]]
# Run from the repository root. Each check has 600 s outside and 570 s inside.
set -u
out=${1:?out dir}; bin=${2:-talia}; cpus=${3:-}
mkdir -p "$out"
pre=(); [ -n "$cpus" ] && pre=(taskset -c "$cpus")
f=tests/self/parallel_search/search.tal
common="join_only_when_quiescent reserve_never_overspent permits_match_in_flight no_lock_when_parked join_is_quiescent no_transition_repeated parked_position_is_saved no_parked_at_level_end no_double_claim complete_reachable unique_ids dense_ids frontier_in_id_order level_file_in_id_order level_file_is_the_level rows_before_next_chunk checked_before_expand each_position_once no_state_expanded_twice counts_and_verdict_equal_ram counterexample_trace_replays"
flat_props="found_is_member inserted_is_member load_rule"
args() { for p in "$@"; do printf -- '--property %s ' "$p"; done; }
run() { # name file scenario props...
  local name=$1 file=$2 sc=$3; shift 3
  timeout 600 "${pre[@]}" "$bin" check "$file" --scenario "$sc" $(args "$@") --engine native \
    --workers 4 --timeout 570 > "$out/$name.txt" 2>&1
  echo "$name exit=$? $(grep -m1 -E 'states, .* transitions' "$out/$name.txt")"
}
case ${MODE:-safety} in
safety)
  for sc in permit_two permit_three permit_stop; do
    run safety-$sc $f $sc $common current_file_is_the_suffix stopped_chunk_published worker_stops_inside_a_parent resumed_run_completes
  done
  run safety-permit_flat_two $f permit_flat_two $common $flat_props worker_stops_inside_a_parent resumed_run_completes
  run safety-permit_block $f permit_block $common worker_keeps_fetched_positions resumed_run_completes
  for sc in permit_two permit_three permit_flat_two permit_block; do
    run progress-$sc $f $sc every_worker_ends
  done
  ;;
mutants)
  python3 -I tests/self/parallel_search/trace/permit_mutations.py "$out/mutants" || exit 1
  while IFS="$(printf '\t')" read -r name scenario prop; do
    run "$name" "$out/mutants/$name.tal" "$scenario" "$prop"
    echo "   verdict: $(grep -m1 -E '^(✓|✗|•)' "$out/$name.txt" | cut -c1-110)"
  done < "$out/mutants/manifest.tsv"
  ;;
pool)
  pf=tests/self/worker_pool/pool.tal
  for sc in early_two early_three early_stop_two; do
    run pool-$sc $pf $sc no_expand_during_collection run_returns_after_all_finished runs_once_per_generation unwanted_worker_does_not_run level_free_when_running_is_zero running_does_not_underflow no_stale_front_entry expand_sees_newest_epoch closing_only_between_levels no_collection_after_panic done_means_all_joined unfinished_level_is_resumed no_run_ends_with_a_level_unfinished early_return_after_all_finished move_when_no_worker_is_in_the_level started_level_has_work into_inner_is_some wanted_worker_runs run_returns drop_ends_with_all_joined scope_ends
  done
  for sc in early_two early_three; do
    run pool-witness-$sc $pf $sc worker_stops_while_peer_expands move_between_two_runs resumed_level_runs_to_the_end move_then_collection
  done
  ;;
pool-mutants)
  python3 -I tests/self/worker_pool/early_mutations.py "$out/pool-mutants" || exit 1
  while IFS="$(printf '\t')" read -r name scenario prop; do
    run "$name" "$out/pool-mutants/$name.tal" "$scenario" "$prop"
    echo "   verdict: $(grep -m1 -E '^(✓|✗|•)' "$out/$name.txt" | cut -c1-110)"
  done < "$out/pool-mutants/manifest.tsv"
  ;;
discovery)
  dprops="discovery_numbers_are_serial discovery_key_is_a_real_transition candidate_mode_before_level_zero no_double_claim complete_reachable unique_ids dense_ids frontier_in_id_order level_file_in_id_order level_file_is_the_level rows_before_next_chunk checked_before_expand each_position_once no_state_expanded_twice counts_and_verdict_equal_ram counterexample_trace_replays parent_is_first_source discovery_numbers_late_state"
  for sc in discovery_one discovery_two discovery_three discovery_four discovery_narrow discovery_concurrent discovery_concurrent_three; do
    run discovery-$sc $f $sc $dprops every_worker_ends
  done
  for sc in discovery_two discovery_four; do
    run discovery-witness-$sc $f $sc discovery_chunk_join_numbers
  done
  ;;
discovery-mutants)
  python3 -I tests/self/parallel_search/trace/discovery_mutations.py "$out/discovery-mutants" || exit 1
  while IFS="$(printf '\t')" read -r name scenario prop; do
    run "$name" "$out/discovery-mutants/$name.tal" "$scenario" "$prop"
    echo "   verdict: $(grep -m1 -E '^(✓|✗|•)' "$out/$name.txt" | cut -c1-110)"
  done < "$out/discovery-mutants/manifest.tsv"
  ;;
esac
