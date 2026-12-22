#!/usr/bin/env python3
"""Writes one mutated copy of stops.tal per dropped stop check. Usage: mutations.py OUT_DIR."""
import pathlib
import sys

M = {
    # trace/interrupt.rs not read by native: an interrupt cuts no search and reaches no job.
    "m01_native_interrupt_ignored": (
        "fn n_interrupted(f: Facts) -> Bool {\n  f.stop == Interrupt || f.stop == MemoryStop\n}",
        "fn n_interrupted(f: Facts) -> Bool {\n  False\n}",
    ),
    # reporting.rs:111 gone: a stopped search with no recorded fact runs the chain.
    "m02_timeout_branch_gone": (
        "  } else if n_search_stop(f) && !after_stop(f, job, found) {\n    undecided(f)",
        "  } else if False {\n    undecided(f)",
    ),
    # result_order.rs:mark_stop gone for a timeout: a kept deadlock keeps `matched`.
    "m03_stopped_search_timeout_passes": (
        "  } else if n_search_stop(f) {\n    kept_match(actual, expected)",
        "  } else if n_search_stop(f) && !n_timed_out(f) {\n    kept_match(actual, expected)",
    ),
    # result_order.rs:mark_stopped_search gone for an error.
    "m04_stopped_search_error_passes": (
        "  } else if n_error(f) {\n    False\n  } else if n_search_stop(f) {",
        "  } else if n_search_stop(f) {",
    ),
    # reporting.rs:129 gone: an incomplete graph runs the liveness check.
    "m05_temporal_incomplete_gone": (
        "    if n_incomplete(f) {\n      NotChecked\n      # reporting.rs:165-198",
        "    if False {\n      NotChecked\n      # reporting.rs:165-198",
    ),
    # reporting.rs:399 gone: an incomplete graph with no found state is Holds.
    "m06_safety_incomplete_gone": (
        "  } else if n_incomplete(f) && !own && !deadlock {\n    NotChecked",
        "  } else if False {\n    NotChecked",
    ),
    # checking.rs:280-289 gone (`stopped`, the budget read right after the search): the
    # budget reaches the jobs only at the end of the loop.
    "m07_budget_check_223_gone": (
        "  n_timed_out(f) || n_interrupted(f) || (flag_at(f, AtSearch) && !flag_at(f, AtStart))",
        "  n_timed_out(f) || n_interrupted(f)",
    ),
    # Equivalent in the original projection: no budget details in Report.
    "m08_budget_check_292_gone": (
        "  let target     = if flag_at(f, AtEnd) && !incomplete",
        "  let target     = if False && !incomplete",
    ),
    # A liveness phase cut by the deadline returns Holds.
    "m09_liveness_cut_is_holds": (
        "  if f.stop == LivenessTimeout || f.stop == ScanTimeout {\n    Timeout",
        "  if False {\n    Timeout",
    ),
    # worker_search.rs:343 gone (the old spill bug): a cancelled compare sets no flag.
    "m10_compare_cut_sets_no_flag": (
        "  f.stop == SearchTimeout || f.stop == CompareTimeout || f.stop == SpillTimeout\n}",
        "  f.stop == SearchTimeout || f.stop == SpillTimeout\n}",
    ),
    # memory.rs:135-144 gone: a cut spill write sets no flag.
    "m11_spill_cut_sets_no_flag": (
        "  f.stop == SearchTimeout || f.stop == CompareTimeout || f.stop == SpillTimeout\n}",
        "  f.stop == SearchTimeout || f.stop == CompareTimeout\n}",
    ),
    # search_level.rs:18-23 and the spill errors gone: an engine error sets no flag.
    "m12_engine_error_sets_no_flag": (
        "fn n_error(f: Facts) -> Bool {\n  f.stop == EngineError\n}",
        "fn n_error(f: Facts) -> Bool {\n  False\n}",
    ),
    # result_order.rs:127: --tlc-parity forgets the timeout of a job with no event.
    "m13_parity_timeout_forgotten": (
        "  } else if !parity_first_own(f, job) && !parity_first_deadlock(f, job) {\n    if n_timed_out(f) {",
        "  } else if !parity_first_own(f, job) && !parity_first_deadlock(f, job) {\n    if False {",
    ),
    # tlc_output.rs:70 gone: a timed-out TLC run is read as complete.
    "m14_tlc_timeout_read_as_complete": (
        "  } else if (f.stop == TlcTimeout || f.stop == TlcMemory) && !tlc_decided(f, job) {\n    Timeout",
        "  } else if False {\n    Timeout",
    ),
    # tlc_output.rs:81: Holds without messages 2193 and 2186 (a truncated output).
    "m15_tlc_holds_without_final_messages": (
        "  } else if f.stop == TlcKilled || f.stop == TlcUnknown || f.stop == TlcTruncated {",
        "  } else if f.stop == TlcKilled || f.stop == TlcUnknown {",
    ),
    # tlc.rs:127 gone: an interrupted TLC job is classified from its output.
    "m16_tlc_interrupt_ignored": (
        "    if f.stop == Interrupt {\n      interrupted_report()\n    } else {\n      report(tlc_job(f, job), job.expected)",
        "    if False {\n      interrupted_report()\n    } else {\n      report(tlc_job(f, job), job.expected)",
    ),
    # classify_apalache: a run with no violation is BoundedHolds at any exit code.
    "m17_apalache_any_exit_is_bounded": (
        "  } else if (f.stop == ApaTimeout || f.stop == ApaMemory) && job.own != Found {\n    Timeout\n  } else if f.stop == ApaUnknown {\n    ToolError\n  } else if job.own == Found {",
        "  } else if job.own == Found {",
    ),
    # apalache_inductive.rs:165: a step run that stopped counts as proved.
    "m18_apalache_step_stop_proves": (
        "  } else if f.in_step && apalache_cuts(f.stop) {\n    apalache_stop(f.stop)\n  } else if job.cti {",
        "  } else if job.cti {",
    ),
    # solver.rs:284: Z3 unknown is read as unsat.
    "m19_z3_unknown_is_unsat": (
        "  } else if z3_cuts(f.stop) && job.own != Found {\n    z3_stop(f.stop)\n  } else if job.own == Found {",
        "  } else if job.own == Found {",
    ),
    # encode/jobs.rs:check_inductive_job: a step query that stopped is proved.
    "m20_z3_step_stop_proves": (
        "  } else if f.in_step && z3_cuts(f.stop) {\n    z3_stop(f.stop)\n  } else if job.cti {",
        "  } else if job.cti {",
    ),
    # report_wire.rs:Report::matched: a Timeout counts as informative.
    "m21_timeout_is_informative": (
        "  (actual == BoundedHolds || actual == BoundedUnreachable) && !bounded_miss(actual, expected)",
        "  (actual == BoundedHolds || actual == BoundedUnreachable || actual == Timeout) && !bounded_miss(actual, expected)",
    ),
    # main.rs:45: the interrupt is not tested first.
    "m22_exit_ignores_interrupt": (
        "  } else if interrupted {\n    130\n  } else if !matched {",
        "  } else if False {\n    130\n  } else if !matched {",
    ),
    # comparison.rs, the test of `definite == 0` gone: no definite pair is needed.
    "m23_parity_symbolic_no_definite_needed": (
        "  if fix_compare {\n    !set.is_empty(pairs)\n",
        "  if fix_compare {\n    True\n",
    ),
    # comparison.rs:81 gone: --engine parity ignores a TLC job that did not match.
    "m24_parity_ignores_tlc_match": (
        "    left[i].matched && left[i].actual == right[i].actual && right[i].matched",
        "    right[i].matched",
    ),
    # check_budget.rs:stopped gives a matched report.
    "m25_budget_stop_matches": (
        "fn native_matched(f: Facts, actual: Outcome, expected: Outcome) -> Bool {\n  if no_result(actual) {\n    False",
        "fn native_matched(f: Facts, actual: Outcome, expected: Outcome) -> Bool {\n  if no_result(actual) {\n    actual == NotChecked",
    ),
    # The old simulation.rs (F3): an interrupt does not stop --simulate.
    "m26_simulation_interrupt_ignored": (
        "    if f.stop == Interrupt {\n      interrupted_report()\n    } else if f.stop == MemoryStop {\n      failed(ToolError)\n    } else if f.stop == SimTimeout {",
        "    if f.stop == SimTimeout {",
    ),
    # The old compare_symbolic_apalache (F2, F2b): a side is tested only on a
    # definite pair, so a timeout or a temporal pair hides a failure.
    "m27_parity_symbolic_old_compare": (
        "  if fix_compare {\n",
        "  if False {\n",
    ),
    # The fix tests only the Z3 side: an Apalache failure beside a Z3 timeout passes.
    "m28_parity_symbolic_left_only": (
        "    && all i in ids(f.jobs) { side_ok(left[i], f.jobs[i].expected) && side_ok(right[i], f.jobs[i].expected) }",
        "    && all i in ids(f.jobs) { side_ok(left[i], f.jobs[i].expected) }",
    ),
    # fail_unshown_error gone: after an error, a found result matches also when no
    # job shows the error, so a stopped run can pass.
    "m29_error_match_unshown": (
        "    if n_error(f) && shown && complete_match(f.jobs[i], reports[i].actual) {",
        "    if n_error(f) && complete_match(f.jobs[i], reports[i].actual) {",
    ),
    # report_types.rs:bounded_miss gone: a bounded engine that missed the expected
    # counterexample, witness or deadlock is informative (the rule before 2026-11-11).
    "m30_bounded_miss_informative": (
        "  (actual == BoundedHolds || actual == BoundedUnreachable) && !bounded_miss(actual, expected)",
        "  (actual == BoundedHolds || actual == BoundedUnreachable)",
    ),
    # The stop rule before 2026-11-14: the budget replaces every native
    # result with NotChecked, also a recorded counterexample.
    "m31_budget_replaces_results": (
        "    let actual = job_result(f, job, other_stopped)\n",
        "    let actual = if flag_at(f, AtSearch) { NotChecked } else { job_result(f, job, other_stopped) }\n",
    ),
    # The stop rule before 2026-11-14: Ctrl-C, SIGTERM and the memory watch replace every
    # native result with ToolError.
    "m32_interrupt_replaces_results": (
        "    let actual = job_result(f, job, other_stopped)\n",
        "    let actual = if n_interrupted(f) { ToolError } else { job_result(f, job, other_stopped) }\n",
    ),
    # The `matched` rule before 2026-11-14: a stop clears `matched` of a kept
    # counterexample or witness that the job expects.
    "m33_stop_clears_match": (
        "  } else if n_search_stop(f) {\n    kept_match(actual, expected)",
        "  } else if n_search_stop(f) {\n    False",
    ),
    # `mark_stop` keeps `matched` of a kept deadlock too.
    "m34_deadlock_matched_after_stop": (
        "  actual == expected && (actual == Counterexample || actual == Witness)\n}",
        "  actual == expected\n}",
    ),
    # check_command.rs before 2026-11-14: exit 130 needs a job with the reason
    # "interrupted", so a run in which each job kept a result exits 1.
    "m35_exit_130_needs_an_interrupted_job": (
        "  any_interrupted(left) || any_interrupted(right) || f.stop == Interrupt",
        "  any_interrupted(left) || any_interrupted(right)",
    ),
    # The stop of the run no longer fails it: a stopped run in which each job kept its
    # expected result passes.
    "m36_stopped_run_can_pass": (
        "    let stop_fails = f.engine == Native && native_run_stopped(f)",
        "    let stop_fails = False",
    ),
    # The --tlc-parity rule before 2026-11-14: a budget or an interrupt replaces every
    # result, also a first event before the stop.
    "m37_parity_stop_replaces_results": (
        "  if parity_cut(f) {\n    if job.kind == Temporal || job.kind == Tautology {",
        "  if parity_cut(f) {\n    if True {",
    ),
    # The limit (2) of the note of 2026-11-14: a refinement fairness job keeps
    # today's result after every stop, as a temporal job (finding A: the code differs).
    "m38_fairness_undecided_after_stop": (
        "  found && ((job.kind != Temporal && job.kind != Tautology) || n_timed_out(f))",
        "  found && ((job.kind != Temporal && job.kind != Tautology && job.kind != Fairness) || n_timed_out(f))",
    ),
    # checking.rs:359-370 before 2026-11-15: the budget report goes to the last
    # job that no stop kept, also a complete result of a job reported before the deadline.
    "m39_budget_report_replaces_unnoted_job": (
        "  let open       = {i in ids(f.jobs) | takes_budget_report(loop[i].actual)}",
        "  let open       = {i in ids(f.jobs) | !noted(f, loop[i], i)}",
    ),
    # checking.rs:359-370 before 2026-11-15 (finding B): under --tlc-parity the budget report
    # replaces the last job when each job kept its first event.
    "m40_parity_budget_replaces_last_job": (
        "fn parity_reports(f: Facts) -> List(Report) {\n  [\n    if parity_cut(f) && no_result(parity_job(f, job)) {\n      undecided_report(f)\n    } else {\n      report(parity_job(f, job), job.expected)\n    } for job in f.jobs\n  ]\n}",
        "fn parity_reports(f: Facts) -> List(Report) {\n  let reports = [\n    if parity_cut(f) && no_result(parity_job(f, job)) {\n      undecided_report(f)\n    } else {\n      report(parity_job(f, job), job.expected)\n    } for job in f.jobs\n  ]\n  let last     = list.length(f.jobs) - 1\n  let replaced = f.stop == StateBudget && all r in reports { r.actual != NotChecked }\n  [if replaced && i == last { failed(NotChecked) } else { reports[i] } for i in set.to_list(ids(f.jobs))]\n}",
    ),
}

REPORT_PATHS = {
    "m41_cut_drops_proved_safety": (
        "(cuts_liveness(c) && (c.stop == Deadline || c.stop == Signal))",
        "False",
    ),
    "m42_any_level_end_proves_safety": (
        "c.expanded && (c.place == LevelEnd || c.place == Finish)",
        "c.place == LevelEnd || c.place == Finish",
    ),
    "m43_late_signal_drops_proved_safety": (
        "(c.place == Reporting && c.stop == Signal)",
        "False",
    ),
    "m44_cut_grants_resident_memory_exemption": (
        "(cuts_liveness(c) && (c.stop == Deadline || c.stop == Signal))",
        "(cuts_liveness(c) && (c.stop == Deadline || c.stop == Signal || c.stop == ResidentMemory))",
    ),
    "m45_reservation_looks_like_signal": (
        "shown(ToolError, False, False, MemoryLimit, error)",
        "shown(ToolError, False, False, if c.stop == ConfiguredMemory { Interrupted } else { MemoryLimit }, error)",
    ),
    "m46_partial_found_result_loses_note": (
        "shown(c.complete, c.found, has_trace(c.complete), reason, error)",
        "shown(c.complete, c.found, has_trace(c.complete), NoneGiven, error)",
    ),
    "m47_reconstruction_masks_memory": (
        "shown(ToolError, False, False, MemoryLimit, ReconstructionText)",
        "shown(Witness, True, True, NoneGiven, NoError)",
    ),
    "m48_later_memory_replaces_proved_safety": (
        "(c.place == EarlierGraph && c.stop == ResidentMemory)",
        "False",
    ),
    "m49_heap_uses_clock_error": (
        "shown(Timeout, False, False, NoneGiven, TlcHeapText)",
        "shown(Timeout, False, False, NoneGiven, TlcClock)",
    ),
    "m50_liveness_cut_uses_plain_error": (
        "if cuts_liveness(c) { LivenessClock } else { Clock }",
        "Clock",
    ),
    "m51_waiting_read_replaces_stop_reason": (
        "c.waiting_read_failed && original.actual == NotChecked",
        "c.waiting_read_failed",
    ),
    "m52_configured_memory_looks_like_io_failure": (
        "if c.stop == ConfiguredMemory { ReservationText }",
        "if c.stop == ConfiguredMemory { ResidentText }",
    ),
    "m53_configured_stop_cancels_the_next_search": (
        "supplied.stop in {Deadline, ConfiguredMemory, TlcHeap, TlcDeadline}",
        "supplied.stop in {Deadline, TlcHeap, TlcDeadline}",
    ),
    "m54_proved_reach_deadlock_matches": (
        "shown(c.complete, complete_matches(c), has_trace(c.complete), knowledge(c), NoError)",
        "shown(c.complete, True, has_trace(c.complete), knowledge(c), NoError)",
    ),
}

LATE_BUDGET_REPORT = {
    "m55_final_budget_omits_late_details": (
        "if !expired || any report in reports { report == WithBudget } || set.is_empty(candidates) {",
        "if True || any report in reports { report == WithBudget } || set.is_empty(candidates) {",
    ),
}


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    out = pathlib.Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    for model, mutations in (
        ("stops", M),
        ("report_paths", REPORT_PATHS),
        ("late_budget_report", LATE_BUDGET_REPORT),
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
