#!/usr/bin/env python3
"""Writes one mutated copy of result.tal per code bug. Usage: mutations.py OUT_DIR."""
import pathlib
import sys

M = {
    # The bug of 2026-11-04: the structural job always expects Holds.
    "m01_structural_expects_holds": (
        "let expected = if expects_deadlock { Deadlock } else { Holds }",
        "let expected = Holds",
    ),
    # No early timeout branch.
    "m02_no_timeout_branch": (
        "} else if (timed_out || native_cut(f, jobs)) && !after_stop(f, job, found_before_stop) {\n    undecided(f)",
        "} else if False {\n    undecided(f)",
    ),
    # The early timeout branch forgets a fact found before the timeout.
    "m03_timeout_hides_found_fact": (
        "let found_before_stop = fact || deadlock",
        "let found_before_stop = False",
    ),
    # A deadlock under allow Deadlock still counts.
    "m04_allow_ignored": (
        "let deadlock   = !f.allow && native_deadlock_found(f, jobs)\n  let timed_out  = f.stop == TimedOut",
        "let deadlock   = native_deadlock_found(f, jobs)\n  let timed_out  = f.stop == TimedOut",
    ),
    # The chain tests the deadlock before the violation.
    "m05_deadlock_before_violation": (
        "  } else {\n    if fact { Counterexample } else if deadlock { Deadlock } else { Holds }",
        "  } else {\n    if deadlock { Deadlock } else if fact { Counterexample } else { Holds }",
    ),
    # A step invariant or assert fact is lost in the chain.
    "m06_chain_drops_fact": (
        "  } else {\n    if fact { Counterexample } else if deadlock { Deadlock } else { Holds }",
        "  } else {\n    if fact && job.kind == Invariant { Counterexample } else if deadlock { Deadlock } else { Holds }",
    ),
    # A reach with no witness reports Unreachable though a deadlock stops the check.
    "m07_reach_ignores_deadlock": (
        "if fact { Witness } else if deadlock { Deadlock } else { Unreachable }",
        "if fact { Witness } else { Unreachable }",
    ),
    # A timeout can match.
    "m08_timeout_matches": (
        "actual != Timeout && actual != ToolError && actual != NotChecked && actual == expected",
        "actual == Timeout || (actual != ToolError && actual != NotChecked && actual == expected)",
    ),
    # Report::matched uses any in place of all.
    "m09_report_any_job": (
        "  !native_any_stop(f, jobs) && all i in job_ids(jobs) {\n    matches[i]",
        "  !native_any_stop(f, jobs) && any i in job_ids(jobs) {\n    matches[i]",
    ),
    # main.rs tests the match before the interrupt.
    "m10_exit_match_first": (
        "if interrupted { 130 } else if !matched { 1 } else { 0 }",
        "if !matched { 1 } else if interrupted { 130 } else { 0 }",
    ),
    # --stop-at-first does not mark the other jobs as not decided.
    "m11_stopped_job_branch_gone": (
        "  if stopped != -1 && stopped != i {",
        "  if False {",
    ),
    # The incomplete branch at reporting.rs:322 is gone.
    "m12_incomplete_branch_gone": (
        "} else if incomplete && !fact && !deadlock {",
        "} else if False {",
    ),
    # The temporal incomplete branch is gone.
    "m13_temporal_incomplete_gone": (
        "if incomplete {\n      NotChecked\n    } else if fact {",
        "if fact {",
    ),
    # The temporal deadlock branch is gone: liveness runs with a deadlock.
    "m14_temporal_ignores_deadlock": (
        "} else if deadlock {\n      Deadlock\n    } else {\n      liveness_check(job)\n    }\n    # reporting.rs: an incomplete",
        "} else {\n      liveness_check(job)\n    }\n    # reporting.rs: an incomplete",
    ),
    # Equivalent in the exit projection: each side must meet the same expect.
    "m15_parity_skips_compare": (
        "    && left[i] == right[i]\n",
        "",
    ),
    # TLC reports the deadlock before a violation in the same rank.
    "m16_tlc_tie_goes_to_deadlock": (
        "} else if first == tlc_violation(job) {",
        "} else if first == tlc_violation(job) && first != tlc_deadlock(f) {",
    ),
    # TLC's deadlock check runs under allow Deadlock.
    "m17_tlc_allow_ignored": (
        "fn tlc_deadlock(f: SearchFacts) -> Int {\n  if f.allow { never } else { f.deadlock }",
        "fn tlc_deadlock(f: SearchFacts) -> Int {\n  f.deadlock",
    ),
    # TLC's timeout does not win.
    "m18_tlc_timeout_ignored": (
        "fn tlc_timeout(f: SearchFacts) -> Int {\n  if f.stop == TimedOut { f.stop_rank } else { never }",
        "fn tlc_timeout(f: SearchFacts) -> Int {\n  never",
    ),
    # classify_parsed reports Holds on a located error.
    "m19_tlc_error_is_holds": (
        "} else if tlc_scenario_error(f, jobs) && !tlc_keeps_own(f, job) {\n    ToolError",
        "} else if tlc_scenario_error(f, jobs) && !tlc_keeps_own(f, job) {\n    Holds",
    ),
    # Native ignores an interrupt: it neither cuts the search nor reaches the report.
    "m20_interrupt_ignored": (
        "fn noted_stop(f: SearchFacts) -> Bool {\n  f.stop == BudgetStop || f.stop == Interrupted\n}",
        "fn noted_stop(f: SearchFacts) -> Bool {\n  f.stop == BudgetStop\n}",
    ),
    # Fix 1 gone: an error replaces every result.
    "m21_error_replaces_results": (
        "} else if native_error_found(f, jobs) && !found_before_stop {",
        "} else if native_error_found(f, jobs) {",
    ),
    # Fix 2 gone: a deadlock hides a failure in the initial state.
    "m22_initial_temporal_hidden": (
        "} else if fact {\n      liveness_check(job)\n    } else if deadlock {",
        "} else if deadlock {",
    ),
    # Fix 3 gone: a tautology reports the deadlock.
    "m23_tautology_reports_deadlock": (
        "job.kind == Tautology || ((job.kind == Temporal || has_always(job.kind)) && job.rank == 0)",
        "(job.kind == Temporal || has_always(job.kind)) && job.rank == 0",
    ),
    # The stopped-run rule gone (the `stopped` field no longer fails the run): a stopped
    # search in which each job kept its expected result can pass.
    "m24_stopped_run_can_pass": (
        "  !native_any_stop(f, jobs) && all i in job_ids(jobs) {",
        "  all i in job_ids(jobs) {",
    ),
    # A: the deadlock always wins over the job's own event.
    "m25_parity_deadlock_always_first": (
        "} else if first == own {\n    if is_search_kind",
        "} else if first == own && deadlock == never {\n    if is_search_kind",
    ),
    # A: a later error replaces the job's event, as on the default path before fix 1.
    "m26_parity_later_error_counts": (
        "&& f.failure <= min({parity_own(f, jobs, job), parity_types(f, jobs, job), parity_deadlock(f, jobs)})",
        "",
    ),
    # A: a later timeout replaces the job's event.
    "m27_parity_later_timeout_counts": (
        "} else if job.kind == Tautology {\n    Holds\n  } else if first == never {\n    if timed_out {",
        "} else if timed_out {\n    Timeout\n  } else if job.kind == Tautology {\n    Holds\n  } else if first == never {\n    if timed_out {",
    ),
    # A: the failure of types and ranges does not stop the other jobs.
    "m28_parity_no_type_stop": (
        "if job.kind != Structural && f.structural <= native_end(f, jobs) { f.structural } else { never }",
        "never",
    ),
    # --engine parity runs native under B.
    "m29_engine_parity_uses_default_path": (
        "compare_tlc_native(jobs, tlc_list, parity_list)",
        "compare_tlc_native(jobs, tlc_list, native_list)",
    ),
    # TLC: the error of one job does not end the scenario for the others.
    "m30_tlc_error_stays_with_one_job": (
        "f.failure != never && f.failure != tlc_timeout(f) && any i in job_ids(jobs) {",
        "f.failure != never && f.failure != tlc_timeout(f) && all i in job_ids(jobs) {",
    ),
    # A: the error goes to every job, also to a job decided before it (the rule
    # before 2026-11-11).
    "m31_parity_error_ends_scenario": (
        "  && f.failure <= min({parity_own(f, jobs, job), parity_types(f, jobs, job), parity_deadlock(f, jobs)})",
        "  && f.failure <= never",
    ),
    # TLC: the error replaces a violation found before it (the rule before 2026-11-11).
    "m35_tlc_error_replaces_violation": (
        "} else if tlc_scenario_error(f, jobs) && !tlc_keeps_own(f, job) {",
        "} else if tlc_scenario_error(f, jobs) {",
    ),
    # TLC: the error replaces a tautology (the rule before 2026-11-12, finding 8).
    "m36_tlc_error_replaces_tautology": (
        "  holds_at_2253(job)\n  || (tlc_violation(job) != never",
        "  False\n  || (tlc_violation(job) != never",
    ),
    # Item 1 gone: a deadlock hides an `always` that fails after the initial state.
    "m32_always_hidden_by_deadlock": (
        "decided_at_start(job) || native_fact_found(f, jobs, job) || native_always_found(f, jobs, job)",
        "decided_at_start(job) || native_fact_found(f, jobs, job)",
    ),
    # A: the failure of `always` wins also after the deadlock.
    "m33_parity_always_ignores_order": (
        "let first      = min({types, own, deadlock})",
        "let first      = if job.kind == TemporalAlways && own != never { own } else { min({types, own, deadlock}) }",
    ),
    # Item 1 too wide: a lasso failure of a temporal job also replaces the deadlock.
    "m34_lasso_replaces_deadlock": (
        "has_always(job.kind)\n  && job.rank != never\n  && job.rank <= native_end(f, jobs)",
        "(has_always(job.kind) || job.kind == Temporal)\n  && job.rank != never\n  && job.rank <= native_end(f, jobs)",
    ),
    # The rule before 2026-11-12: only a deadlock pays for the scan of `always`, so
    # a run-time error hides an `always` that fails before it.
    "m37_error_pays_no_scan": (
        "  (!f.allow && native_deadlock_found(f, jobs)) || native_error_found(f, jobs)",
        "  !f.allow && native_deadlock_found(f, jobs)",
    ),
    # TLC, the rule before 2026-11-12: the 2253 result of a shared run goes to each
    # temporal job of the run.
    "m38_tlc_2253_goes_to_each_temporal_job": (
        "(shared_2253(jobs) && holds_at_2253(job)) || alone_2253(job)",
        "(shared_2253(jobs) && !is_search_kind(job.kind)) || alone_2253(job)",
    ),
    # TLC, the rule before 2026-11-12: a job that ends with 2253 holds, also when
    # TLC did not check its `always` part.
    "m39_tlc_2253_always_holds": (
        "if holds_at_2253(job) { Holds } else { ToolError }",
        "Holds",
    ),
    # The stop rule before 2026-11-14: a budget stop replaces every native
    # result with NotChecked, also a recorded counterexample.
    "m40_budget_replaces_results": (
        "  if native_late(f, jobs) { after_late_stop(f, jobs, stopped_safety(f, jobs, jobs[i]), searched) } else { searched }",
        "  if f.stop == BudgetStop { NotChecked } else if native_late(f, jobs) { after_late_stop(f, jobs, stopped_safety(f, jobs, jobs[i]), searched) } else { searched }",
    ),
    # The stop rule before 2026-11-14: Ctrl-C, SIGTERM and the memory watch replace every
    # native result with ToolError.
    "m41_interrupt_replaces_results": (
        "  if native_late(f, jobs) { after_late_stop(f, jobs, stopped_safety(f, jobs, jobs[i]), searched) } else { searched }",
        "  if f.stop == Interrupted { ToolError } else if native_late(f, jobs) { after_late_stop(f, jobs, stopped_safety(f, jobs, jobs[i]), searched) } else { searched }",
    ),
    # The `matched` rule before 2026-11-14 (`mark_stop` after a timeout): a stop clears
    # `matched` of a kept counterexample or witness that the job expects.
    "m42_stop_clears_match": (
        "  } else if native_any_stop(f, jobs) {\n    kept_match(jobs[i], results[i])",
        "  } else if native_any_stop(f, jobs) {\n    False",
    ),
    # `mark_stop` keeps `matched` of a kept deadlock too.
    "m43_deadlock_matched_after_stop": (
        "  parity_matched(actual, job.expected) && (actual == Counterexample || actual == Witness)\n}",
        "  parity_matched(actual, job.expected)\n}",
    ),
    # `after_stop` keeps the result of a temporal job after a budget or an interrupt.
    "m44_temporal_kept_after_cut": (
        "  found && (is_search_kind(job.kind) || f.stop == TimedOut)",
        "  found",
    ),
    # A stop after the search changes no job (the late stop of checking.rs gone).
    "m45_late_stop_ignored": (
        "  if native_late(f, jobs) { after_late_stop",
        "  if False { after_late_stop",
    ),
    # The --tlc-parity rule before 2026-11-14: a budget or an interrupt replaces every
    # result, also a first event before the stop.
    "m46_parity_stop_replaces_results": (
        "  let searched = parity_job(f, jobs, i)\n",
        "  let searched = if noted_stop(f) { undecided(f) } else { parity_job(f, jobs, i) }\n",
    ),
    # checking.rs:359-370 before 2026-11-15 (finding B): under --tlc-parity the budget report
    # replaces the last job when each job kept its first event.
    "m47_parity_budget_replaces_last_job": (
        "  [parity_report(f, jobs, i) for i in set.to_list(job_ids(jobs))]\n}",
        "  let reports  = [parity_report(f, jobs, i) for i in set.to_list(job_ids(jobs))]\n  let last     = list.length(jobs) - 1\n  let replaced = f.stop == BudgetStop && all r in reports { r != NotChecked }\n  [if replaced && i == last { NotChecked } else { reports[i] } for i in set.to_list(job_ids(jobs))]\n}",
    ),
    "m48_stop_drops_published_outer_always": (
        "if job.kind == OuterAlways && job.rank != never && job.rank <= native_end(f, jobs)",
        "if False && job.rank != never && job.rank <= native_end(f, jobs)",
    ),
    "m49_stop_treats_mixed_always_as_outer": (
        "if job.kind == OuterAlways && job.rank != never && job.rank <= native_end(f, jobs)",
        "if has_always(job.kind) && job.rank != never && job.rank <= native_end(f, jobs)",
    ),
    "m50_tlc_does_not_retry_unread_always": (
        "} else if ends_at_2253(jobs, job) && !(tlc_guard && job.kind == AlwaysTautology) {",
        "} else if ends_at_2253(jobs, job) {",
    ),
    "m51_configured_memory_does_not_stop_the_job": (
        "(noted_stop(f) || f.stop == ConfiguredMemory) && native_stop_reached(f, jobs)",
        "noted_stop(f) && native_stop_reached(f, jobs)",
    ),
}

PARITY_SUMMARY = {
    "m52_parity_omits_outcome_disagreements": (
        "disagrees' = !tlc_refused && tlc != native",
        "disagrees' = False",
    ),
}

ORDERED_BATCH = {
    "m53_ordered_timeout_drops_earlier_error": (
        "let keep_batch  = !expanded_timed_out || saw_error",
        "let keep_batch  = !expanded_timed_out",
    ),
    "m54_ordered_one_worker_continues_after_error": (
        "let s1_runs            = workers == 2 || s0 != Error",
        "let s1_runs            = True",
    ),
    "m55_ordered_stop_at_first_assert_beats_deadlock": (
        "let s0_assert     = keep_batch && ((s0 == DeadlockAndAssert && !stop_deadlock) || s0 == StepAndAssert)\n  let stop_assert   = s0_assert && stop_at_first\n  let s0_stopped    = if stop_deadlock {",
        "let s0_assert     = keep_batch && (s0 == DeadlockAndAssert || s0 == StepAndAssert)\n  let stop_assert   = s0_assert && stop_at_first\n  let s0_stopped    = if stop_assert {\n    StopAssert\n  } else if stop_deadlock {",
    ),
}


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for model, mutations in (
        ("result", M),
        ("parity_summary", PARITY_SUMMARY),
        ("ordered_batch", ORDERED_BATCH),
    ):
        source = (here / f"{model}.tal").read_text()
        for name, (old, new) in mutations.items():
            if source.count(old) != 1:
                print(f"{name}: pattern found {source.count(old)} times", file=sys.stderr)
                return 1
            (out / f"{name}.tal").write_text(source.replace(old, new))
            print(name)
    return 0


sys.exit(main())
