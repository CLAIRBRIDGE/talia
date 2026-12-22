#!/usr/bin/env bash
# Generated tests. Run them on a server, not on a laptop:
# they compile in release mode and start TLC, Apalache and Z3 many times.
#
#   scripts/testing/generated_tests.sh [SEEDS] [BUDGET] [TEST...]
#
# SEEDS   generator seeds, a..b or a..=b (default 0..200)
# BUDGET  seconds per test before it stops taking new seeds (default 600)
# TEST    any of rewrite_forms_agree rewrite_repository_models crash_fuzz
#         engines_agree corpus (default: all five, one after another), or
#         `instances`: the sixteen instance tests (modules, `inst`, `maps`, nesting;
#         tests/README.md, "Instance tests"): instance_twins_agree
#         mapped_twins_agree nested_twins_agree instance_jobs_follow_the_cell
#         instance_properties_are_not_silent instance_engines_agree
#         shared_run_jobs_keep_their_verdicts instance_frame_by_construction
#         instance_reports_name_real_things temporal_read_of_a_stuck_instance
#         constraint_with_fairness_records binder_writings_agree
#         use_writings_agree assert_twins_agree indexed_reach_has_index_results
#         reference_agrees (it needs TALIA_REF_BIN: the Lean reference),
#         or error_forms_agree (SEEDS `planned`: the planned seeds of
#         generated/error_forms.rs) and runtime_errors_on_apalache (SEEDS and
#         BUDGET do not apply); tests/README.md, "Run-time error tests"
#
# corpus replays tests/generated/corpus/ (the findings corpus),
# engine cases included, at most 3 at a time; SEEDS and BUDGET do not apply.
# TALIA_REQUIRE_TOOLS=1 fails it when TLC, Z3 or Apalache is missing, instead
# of skipping their cases. Its engine-free cases also run in plain `cargo test`
# (corpus_native_cases).
#
# Other knobs (environment): TALIA_GEN_JOBS, TALIA_GEN_OUT, TALIA_GEN_MINIMIZE,
# TALIA_GEN_MINIMIZE_SECS, TALIA_GEN_TIMEOUT, TALIA_GEN_RUN_LIMIT, TALIA_GEN_ENGINES,
# TALIA_GEN_LENGTH, TALIA_GEN_APALACHE_EVERY, TALIA_GEN_MUTANTS,
# TALIA_GEN_FORMS, TALIA_GEN_SEED_FILTER, TALIA_GEN_CORPUS, TALIA_GEN_BIN; see
# tests/README.md.
# Failing models are written under target/tmp/generated/<test>/.
set -uo pipefail
cd "$(dirname "$0")/../.."
seeds=${1:-0..200}
budget=${2:-600}
shift $(( $# < 2 ? $# : 2 ))
tests=("$@")
if [ ${#tests[@]} -eq 0 ]; then
  tests=(rewrite_forms_agree rewrite_repository_models crash_fuzz engines_agree corpus)
fi
expanded=()
for test in "${tests[@]}"; do
  if [ "$test" = instances ]; then
    expanded+=(instance_twins_agree mapped_twins_agree nested_twins_agree
      instance_jobs_follow_the_cell instance_properties_are_not_silent
      instance_engines_agree shared_run_jobs_keep_their_verdicts
      instance_frame_by_construction instance_reports_name_real_things
      temporal_read_of_a_stuck_instance constraint_with_fairness_records
      binder_writings_agree use_writings_agree assert_twins_agree
      indexed_reach_has_index_results reference_agrees)
  else
    expanded+=("$test")
  fi
done
tests=("${expanded[@]}")
export RUST_MIN_STACK=${RUST_MIN_STACK:-33554432}
cargo test --release --locked --test it --no-run || exit 2
status=0
for test in "${tests[@]}"; do
  start=$(date +%s)
  if [ "$test" = corpus ]; then
    # Every corpus case; the seed range and budget do not apply.
    cargo test --release --locked --test it generated::corpus -- --ignored --exact --nocapture || status=1
  elif [ "$test" = runtime_errors_on_apalache ]; then
    # The obligation table on Apalache; the seed range and budget do not apply.
    cargo test --release --locked --test it generated::error_table::tool_apalache::$test \
      -- --ignored --exact --nocapture || status=1
  elif [ "$test" = error_forms_agree ] && [ "$seeds" = planned ]; then
    TALIA_GEN_BUDGET=$budget cargo test --release --locked --test it "generated::$test" \
      -- --ignored --exact --nocapture || status=1
  elif [ "$test" = rewrite_repository_models ]; then
    # Every single-file repository model; the seed range does not apply.
    TALIA_GEN_BUDGET=$budget cargo test --release --locked --test it "generated::$test" \
      -- --ignored --exact --nocapture || status=1
  else
    TALIA_GEN_SEEDS=$seeds TALIA_GEN_BUDGET=$budget cargo test --release --locked \
      --test it "generated::$test" -- --ignored --exact --nocapture || status=1
  fi
  echo "generated_tests: $test took $(( $(date +%s) - start ))s"
done
exit $status
