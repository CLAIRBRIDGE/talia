# TALIA stops model

`stops.tal` checks outcomes and exit codes. `report_paths.tal` checks how the
native and TLC reports describe a stop. Run both on native. `mutations.py`
generates the changed models for both files. `repros/` has small checks that
exercise the real code.

## Symbolic memory stops

The CLI starts a resident memory watcher for symbolic and parity-symbolic runs.
A solver memory result (`Z3Memory`) goes through reporting. The watcher can also
terminate the process while it builds the query (`WatchExit`). Its samples are
10 ms apart, so a run can exceed the limit between samples.

`p14_watch_exit_has_no_report` requires exit code 1 with no reported jobs on
either side. The model uses `NotRun` for these absent results. Reachability
checks in `controls_bounded` and `controls_parity_symbolic` exercise this path
for ordinary, inductive and paired symbolic checks. The model describes the
outcome of the stop without predicting the sample that triggers it.

## Stop paths (2026-11-19)

| Input to `report_paths.tal` | Report rule | Rust |
| --- | --- | --- |
| Timeout or signal in a level end or in finish | Safety keeps the completed result only if every state was expanded and all safety jobs ran. Being in the last level is not enough. An undecided liveness job gets the stop and an error that says the search completed. | `ordered_level.rs:196–235,264–269`, `stop_cut.rs:14–50`, `reporting.rs:19–41` |
| Signal during report construction after a complete search | Safety keeps its full result and ordinary reason. A liveness job that has no retained fact gets `interrupted`. Exit stays 130. | `always_stop.rs:137–161`, `stop_cut.rs:18–22`, `interrupt.rs:98–103` |
| Resident stop in the current graph | A completed cut does not exempt the current safety search from the resident memory stop. An undecided job receives `ToolError` and reason `memory limit`. A result that the search recorded can stay with a partial-result note. | `stop_cut.rs:27–50`, `result_order.rs:58–84,367–392,432–440` |
| Resident stop in a later graph | An earlier graph that completed keeps its safety results. The stop still reaches its temporal reports. | `always_stop.rs:213–253` |
| Configured memory refusal before a seen sweep writes | The stop is local to the worker search. Undecided jobs get the reservation error and reason `memory limit`; a kept result has reason `search stopped`. A later search still runs. | `seen_recent.rs:27–45`, `seen_error.rs:39–69`, `result_stop.rs:17–42`, `result_order.rs:58–84,432–440` |
| Resident stop during fingerprint reconstruction after a signal | The reconstruction can ignore a signal and retain the safety trace. It still checks for memory cancellation. If memory prevents the trace from being rebuilt, the job gets `ToolError`, reason `memory limit`, and no trace. | `reporting.rs:445–462`, `interrupt.rs:127–139,190–213`, `trace_values.rs:165–187` |
| TLC ends without an answer and reports heap exhaustion | Keep the `Timeout` class and use memory-limit text, not the clock text. | `tlc.rs:211–234`, `tlc_output.rs:337–355` |

The model supplies the place and reason of the stop. It does not model how the
engine allocates memory, proves that the graph is complete, or builds a trace.
It uses one representative job. A companion can report the stop when that job
keeps its result; the full matching rules are in `stops.tal` and `../result_logic/`.
Concurrent stop flags are outside this projection, except for the signal followed
by memory cancellation during reconstruction.

To reproduce a graph-local stop with the real binary, run `check
repros/configured_memory.tal --engine native --fingerprint --workers 1
--memory-limit 32 --recent-states 3 --json` with these settings:

```sh
TALIA_TEST_SPILL_AT_STATES=60
TALIA_TEST_LEVEL_CHUNK=7
TALIA_TEST_SEEN_AT_STATES=100
TALIA_TEST_FLAT_SORT_BYTES=16
TALIA_TEST_MEMORY_WATCH_LIMIT_MB=512
```

Export the settings for the command. They bring the sweep forward and keep the
resident watchdog from intercepting the local refusal. The wide search keeps
`not_origin` with its trace. The other wide jobs get `memory limit`, and the tiny
search completes. At 128 MiB both searches complete and the run exits 0.

## The original m08 and the late budget report

`m08_budget_check_292_gone` is equivalent in `stops.tal`. Its only change
removes the final replacement with `failed(NotChecked)`. `NotRun` can occur
only when the budget stopped before the graph; the first job already supplies
the budget there, so no replacement runs. Every remaining eligible job is
already `NotChecked`, unmatched, and not interrupted. Replacing that job with
the same three report fields cannot change a job result or the exit code.

The equivalent does not apply to the real JSON. `BudgetPlacement::finish`
can replace a skipped job's `reason` and attach `incomplete`
(`stopped_reporting.rs:145–168`, `check_budget.rs:27–54`). Native can combine
`--stop-at-first` with `--max-millis`: the early verdict remains, other jobs
already have `NotChecked`, and the call budget expires before final placement.
The sealed control reached this case. The final skipped job had
`reason: "budget exhausted"` and 40,001 states, the sum of the two graphs.
The other skipped jobs kept their original stop-at-first error and 40,000
states. The difference in counts identifies the fallback, not per-job
reporting, which passes the current graph's counts.

Run `repros/late_budget_stop_at_first.tal` on native with `--exact
--deterministic --stop-at-first --workers 1 --memory-limit 512 --json`. The
witness used `--max-millis 118`; the window depends on the machine and load.
Omit that flag for the control with no `incomplete` field.

`late_budget_report.tal` covers that JSON change. The companion
`m55_final_budget_omits_late_details` fails the placement invariant and loses
the positive witness. The original m08 was rerun and remains equivalent.

The sections below record the earlier model and its findings.

The property: a check that stops before it has explored everything never reports
`Holds`, `Unreachable` or `inductive: proved`, and a job that a stop left undecided
never gives exit 0. Since the stop rule of 2026-11-14 a native job keeps the
counterexample, witness or deadlock that the search recorded before the stop (P9). This holds on every engine except in the cases below
("Findings" and "Documented passes").

`../result_logic/` models the result chain of native and TLC with ranks. This model
does not repeat the ranks. It takes the stop as the fact: one row of the inventory
per stop and engine. `../spill/` and `../cancellation/` model the threads of the
spill and the deadline. This model takes their outcome (the flags on the graph).

## Findings

| # | Finding | Repro | Result |
| --- | --- | --- | --- |
| F1 (fixed) | Native, default path and `--tlc-parity`. The search is complete and finds a deadlock. Then `--timeout` passes during the scan of a state-level `always` clause over the found states (`liveness/checking.rs:83`, the `break`; also `liveness/stopped.rs:46`). The scan returns `Open`, so the job reports `Deadlock`. Nothing marks the job as stopped: `graph.timed_out` is false, and `mark_stopped_search` does not run on a liveness cut. With `expect Deadlock`, the run exits 0. The complete run reports `Counterexample` and exits 1. This breaks cli.md:149: "only undecided jobs become Timeout". | `repros/scan_cut.tal` | confirmed: n01, n03 exit 0 `Deadlock`; complete n02, n04 exit 1 `Counterexample` |
| F2 (fixed) | `parity-symbolic` skips a job pair when either engine reports `Timeout` (`comparison.rs:156-163`). It also skips the `matched` test of the other engine for that pair. So a definite `Counterexample` that fails its `expect` passes when the other engine timed out, if one other pair compares definitely. `--engine symbolic` alone exits 1 on the same model. cli.md:129 states the skip ("inconclusive (counted, not a failure)"); it does not state that a found violation is then ignored. | `repros/ps_hidden.tal` with `fake/apalache-wrap` | confirmed: p01 exit 0; p02 (symbolic alone) exit 1 |
| F3 (fixed) | `--simulate` read no interrupt flag (`simulation.rs`; `checking.rs:137` returns before the interrupt branch of line 260). Ctrl-C and SIGTERM do not stop it, and the exit code is not 130. cli.md:249 says that Ctrl-C and SIGTERM exit 130 on every engine. A simulation that found every expected counterexample then exits 0 after a SIGTERM. The same holds for the memory watch: `stop_for_memory` sets the flag that simulation does not read; only the last-resort exit (`memory.rs:183`) stops it. | `repros/sim.tal`, SIGTERM after 1 s | confirmed before the fix (n23 exit 0 after 5.3 s); after: exit 130 in 1.0 s |
| Fault 1 (fixed) | Native `--max-millis`, read only. The search reads the clock (`search_lifecycle.rs:59`) and stops with `graph.incomplete`. `Budget::expired` and `details` read only the flag of the deadline thread (`budget.rs:80-93`, `123-139`). If that thread has not set the flag by `checking.rs:292`, the reports of `job_result` stay: a job with a found violation or deadlock keeps `matched`, and `mark_stopped_search` does not look at `graph.incomplete` (`result_order.rs:214-235`). Under option B a `Deadlock` that matches `expect Deadlock` can then pass, though a violation deeper than the stop changes the complete result. The window is from the clock read in the search to `checking.rs:292`, against one wake-up of the deadline thread. It cannot be forced from outside. | none (a race) | model only: spec `finding_budget` |
| F2b (fixed) | `parity-symbolic` also skips a temporal pair, because Apalache reports `NotChecked` (`comparison.rs:169-171`). A Z3 lasso that fails its `expect` then passes (no stop needed), and a Z3 stop on a temporal job (`Timeout`, or `ToolError` from an unknown or a crash) passes too. Spec `finding_parity_symbolic_temporal`. | `repros/ps_temporal.tal` | confirmed: p03 exit 0; p04 (symbolic alone) exit 1 |
| A (2026-11-14, open) | Native, every stop. A `refinement_fairness` job keeps a recorded deadlock with its trace and the note after a budget stop or an interrupt; a temporal job beside it is NotChecked or ToolError. `result_order.rs:after_stop` tests only the kind "temporal". A note of 2026-11-14, limit (2), says that a refinement_fairness job keeps the old result (NotChecked, ToolError) for every stop. The code and the written limit differ; by the rule that a recorded result is reported, the code is not wrong. | `repros/fairness_deadlock.tal` | confirmed: `--max-states 2000` and the memory watch: `a.fairness` Deadlock, `grows` NotChecked / ToolError. Model: kind `Fairness`, control `c_fairness_keeps_deadlock_after_budget`, mutation m38 (the written limit) breaks P9 |
| B (2026-11-14, fixed 2026-11-15) | `--tlc-parity` and a budget. When each checked job kept its first event, `checking.rs:359-370` gave the last job the budget report: its counterexample was lost (NotChecked "budget exhausted", no trace). Against the rule that a recorded result is reported. The same filter on the default path (fault 2 below). Fix: the budget report goes only to a job with no result (`result_order.rs:takes_budget_report`); under `--tlc-parity` a job that a budget kept has the note of the stop and keeps `matched` (`mark_parity_budget`). | `wide.tal --property early --max-states 10000 --tlc-parity` (n25) | confirmed (probe, 2026-11-14); after the fix n25: `early` Counterexample/true with the note, exit 0. Model: P11 (strict) in `main`, controls `c_parity_budget_keeps_each_first_event`, `c_parity_budget_passes`; mutation m40 puts the replacement back |
| Fault 2 (2026-11-15, fixed) | Native, default path, the same filter of `checking.rs:359-370` (`!search_stopped()`): when no job has `incomplete` and each job that a stop reached kept a result (with the note), the last job with no note gets the budget report, also a COMPLETE result: a job of an earlier graph that ran to its end, or a job reported before a `--max-millis` deadline that passed during the reports. | A probe model of the stop parity fix, not in the repository (scenario `small` complete, `big` stopped), `--property early --max-states 2000` | confirmed for the form of two graphs (probe on the old build: `small` lost its complete counterexample); the form of a deadline during the reports is the same line, not run (a race). Model: stop `LateBudget`, P13, controls `c_late_budget_after_a_complete_report`, `c_late_budget_at_end_passes`; mutation m39 puts the old filter back. Test: `tests/it/cli/stop_verdict_budget.rs` |
| C (2026-11-14, open point) | `--tlc-parity` and the memory watch: a run in which each checked job kept its expected first event exits 0 (no job has the reason "interrupted", no note, `fail_stopped_run` does not run on parity). Before the stop rule of 2026-11-14: ToolError, exit 1. cli.md:277 documents a pass under `--tlc-parity` only for a timeout. | n26 | confirmed: exit 0. Model: control `c_parity_memory_stop_passes` |
| F4 (fixed on Linux) | A SIGKILL of talia leaves the TLC or Apalache JVM running: the child has its own process group (`process.rs`, `setpgid`), and only talia's poll loop ends it. TLC then runs with no deadline and fills the temporary directory. The test harness `tests/generated/harness.rs:332` kills talia this way at its limit. See "Item: tool children". | `repros/children.sh` | confirmed: c04 leaves the JVM; see "Children" |

The fix of F3 is made: `simulate` reads `trace::interrupted()` before each behavior
and each step, and `check_with_limit` marks each job of the simulation as line 260
marks the jobs of a search (the new `mark_interrupted`). Test:
`tests/it/cli/stops.rs` `simulation_stops_at_sigterm`.

Part B fixes (2026-11-10). Scenarios with `fix_scan` and
`fix_budget` set now model the code; `scan_bug` and `budget_bug` keep the old code,
and specs `finding_scan` and `finding_budget` still fail on them. The same holds
for `fix_compare`: `parity_symbolic_bug` and
`parity_symbolic_temporal_bug` keep the old comparison, and specs
`finding_parity_symbolic` and `finding_parity_symbolic_temporal` fail on them.

- F1: the scan of `always` returns the new `StartDecision::Cut` at the deadline
  (`liveness/checking.rs`, `liveness/stopped.rs`), in place of `break` and `Open`.
  `reporting.rs` decides nothing on `Cut`, also with a deadlock, so the liveness
  check gives `Timeout` ("native liveness checking timed out"); `own_rank` gives
  none. Default path and `--tlc-parity`. Test: `scan_cut_by_the_deadline_is_timeout`
  (`repros/scan_cut_many.tal`).
- Fault 1: `Budget::details` reads the clock (`read_clock`, the old wasm branch of
  `expired`) before it reads the flag. No test: the race cannot be forced.
- N24, N25: `read_graph_trace` returns the error (no row, or a disk read error)
  in place of a panic; `with_trace` makes such a report `ToolError` with the
  error text, `matched` false. `check_rank` reads a missing row as no rank. The
  orbit read of `ordered_search.rs` ends the search with `graph.error`. Unit test
  `explore::trace_values::missing_row_tests`; the two scripts stay scripts.
- N26 (new, by reading): the `always` scan of `start_decision` read a disk read
  error as "the clause holds here" (`fails` returned false). It now returns
  `AlwaysFault` with the error, and `reporting.rs` makes `AlwaysFault` a
  `ToolError` also when a deadlock was found (before: `Deadlock`, which could
  match `expect Deadlock`). This also applies to an evaluation error of the
  clause at a stopped state.
- T13: the 2253 branch needs exit code 77, and the 2115 branch exit code 75, the
  codes of the pinned TLC 2.19 (measured: `repros/t13_exit.sh`). A signal or
  another code is not an answer. Test: `tlc_cut_after_a_final_message_never_holds`.
- The lazy deadline flag (`lifted.rs:146`): `DeadlineFlag::new` now starts at
  `Instant::now() >= end`, so a flag made after its deadline reads true at once.
- `tests/generated/harness.rs`: SIGTERM, 5 s, then SIGKILL.

F2 and F2b are fixed by the rule of 2026-11-10. See
"Decision table: parity-symbolic" below.

## Decision table: parity-symbolic

The decision: a definite result of one engine that breaks the model's
expectation always fails the run. "Inconclusive" answers only the question "do
the two engines agree"; it must not hide a finding. Exit 0 needs all three: no
disagreement, at least one pair compared definitely, and no engine with a
definite result against the expectation. This table was written before the code.

### The class of one side

Left is Z3 (`--engine symbolic`), right is Apalache. Each side of a job pair has
one class, from its outcome and the job's `expect`:

| Outcome | `actual` equals the expect | `actual` is another expect |
| --- | --- | --- |
| Holds, Counterexample, Witness, Unreachable, Deadlock, NotInductive | M (matched) | F (definite, against the expect) |
| InductiveHolds | M when the expect is Holds | F |
| BoundedHolds, BoundedUnreachable | M (informative: no violation up to the length) | M (informative) |
| Timeout | T | T |
| ToolError, NotRun | E (the tool failed) | E |
| NotChecked from Apalache on a temporal job | U (not supported) | U |
| NotChecked from Apalache on any other job (a step invariant, refinement fairness) | N | N |
| any outcome with reason `interrupted` | I | I |
| Deadlock from Apalache (since 2026-11-10, see "Deadlock on the bounded engines") | D, M when the expect is Deadlock | D, F when the expect is another |
| BoundedHolds from Z3 when the expect is Deadlock | - | F |

Z3 reports Holds only for a temporal tautology. Neither engine reports
Unreachable or Deadlock (they are bounded; Apalache's "Found a deadlock" is a
ToolError). Z3 never reports NotChecked, except for the jobs after an interrupt.
So Z3 is M, F, T, E or I, and Apalache is M, F, T, E, U, N or I.

### The pair, the report and the exit code

1. Either side I: exit 130 (unchanged).
2. Either side T: the pair is inconclusive. It is listed in `inconclusive` and
   counted in `inconclusive_count`. It is not a definite pair.
3. Else Apalache U, Apalache D (Z3 has no deadlock check, so it has no answer
   to compare with), or both sides NotChecked: the pair is not compared. It is
   not listed and not counted.
4. Else the pair is definite and counted in `definite_count`. It disagrees when
   the outcomes differ, or when both are Counterexample or Witness with trace
   lengths that differ.
5. Exit 1 when a definite pair disagrees, when `definite_count` is 0, or when any
   side of any pair is F or E. **New:** before, rule 5 tested F and E only on the
   sides of a definite pair, so an inconclusive or a not-compared pair hid them.
6. Else exit 0.

Each job row keeps its own `actual` and `matched` (unchanged). The `comparison`
object keeps its fields and their meaning. The text report changes in one place:
a side of class F or E in an inconclusive pair printed `• name: inconclusive, got
X`; now it prints the failure line, `✗ name: expected E, got X (engine)`. A side of
class M or T in an inconclusive pair still prints `• name: inconclusive, got X`.

### Every pair

"With a clean pair": the run also has another pair that is definite, agrees and
matches. "Alone": this is the only pair, so `definite_count` is 0 unless the pair
itself is definite. Before is the code; after is the fix.

| Z3 | Apalache | Pair | Exit with a clean pair, before -> after | Exit alone, before -> after |
| --- | --- | --- | --- | --- |
| M | M, same outcome and length | definite, agrees | 0 -> 0 | 0 -> 0 |
| M | M, other outcome or length | definite, disagrees | 1 -> 1 | 1 -> 1 |
| M | F | definite, disagrees | 1 -> 1 | 1 -> 1 |
| M | T | inconclusive | 0 -> 0 | 1 -> 1 |
| M | E | definite, disagrees | 1 -> 1 | 1 -> 1 |
| M | U | not compared | 0 -> 0 | 1 -> 1 |
| M | N | definite, disagrees | 1 -> 1 | 1 -> 1 |
| F | F, same outcome | definite, agrees | 1 -> 1 | 1 -> 1 |
| F | M | definite, disagrees | 1 -> 1 | 1 -> 1 |
| F | T | inconclusive | **0 -> 1** (F2) | 1 -> 1 |
| F | E | definite, disagrees | 1 -> 1 | 1 -> 1 |
| F | U | not compared | **0 -> 1** (F2b) | 1 -> 1 |
| F | N | definite, disagrees | 1 -> 1 | 1 -> 1 |
| T | M | inconclusive | 0 -> 0 | 1 -> 1 |
| T | F | inconclusive | **0 -> 1** | 1 -> 1 |
| T | T | inconclusive | 0 -> 0 | 1 -> 1 |
| T | E | inconclusive | **0 -> 1** | 1 -> 1 |
| T | U | inconclusive | 0 -> 0 | 1 -> 1 |
| T | N | inconclusive | 0 -> 0 | 1 -> 1 |
| E | M | definite, disagrees | 1 -> 1 | 1 -> 1 |
| E | F | definite, disagrees | 1 -> 1 | 1 -> 1 |
| E | T | inconclusive | **0 -> 1** | 1 -> 1 |
| E | E | definite, agrees | 1 -> 1 | 1 -> 1 |
| E | U | not compared | **0 -> 1** (F2b, a Z3 stop) | 1 -> 1 |
| E | N | definite, disagrees | 1 -> 1 | 1 -> 1 |
| I | any | any | 130 -> 130 | 130 -> 130 |
| any | I | any | 130 -> 130 | 130 -> 130 |
| M | D, expect Deadlock | not compared | 1 -> 0 (before: Apalache ToolError, a disagreement); since 2026-11-11 18:05 the Z3 side is F: 1 | 1 -> 1 |
| M | D, another expect | not compared | 1 -> 1 | 1 -> 1 |
| F | D | not compared | 1 -> 1 | 1 -> 1 |
| T | D, expect Deadlock | inconclusive | 0 -> 0 (before: a ToolError beside a Timeout) | 1 -> 1 |
| T | D, another expect | inconclusive | 0 -> 1 | 1 -> 1 |
| E | D | not compared | 1 -> 1 | 1 -> 1 |

The D rows come from the second rule of 2026-11-10: bounded Apalache
reports a reachable deadlock as Deadlock. Before it, Apalache's deadlock was a
ToolError (class E). The row M against D with `expect Deadlock` is the one row
that goes from 1 to 0: a deadlock that the spec expects now passes, as on native
and TLC.

Rule of 2026-11-11 18:05 (replaces the rule of 2026-11-10 for this cell):
Z3 has no deadlock check, so its BoundedHolds against `expect Deadlock` is class F,
with the line `expected Deadlock; Z3 does not check deadlocks`, `matched` false and
exit 1, at any length. Against an Apalache Deadlock the pair is still not compared:
the engines do not disagree, and the Z3 side fails its expect (rule 5). So the row
M against D with `expect Deadlock` exits 1 again. Tests:
`cli::stops::tool_apalache::z3_fails_expect_deadlock_alone_and_beside_apalache`,
`parity_symbolic_apalache_deadlock` (row `md_expected`), and the unit tests
`symbolic_apalache_decision_table` and `bounded_results_against_each_expectation`.

The fix of F2 and F2b only turns exit 0 into exit 1, in the six bold rows. Of
the D rows, one goes from 1 to 0 (an expected deadlock) and one from 0 to 1.

Choices that the three conditions do not fix, and how this model reads
them:

- E (a ToolError) is not a definite result, but it fails the run on every pair,
  as on `--engine symbolic` alone. A tool failure is not a timeout, and cli.md
  names only a timeout as inconclusive. F2b in "Findings" already counted a Z3
  ToolError on a temporal job as part of the fault, and P2 of the model needs it.
- T against U (Z3 timed out on a temporal job): inconclusive and not a failure,
  as before. cli.md:129: "a job where either engine times out is inconclusive".
- N (Apalache NotChecked on a step invariant or on refinement fairness): not
  changed. The pair counts as definite and disagrees, so every run with such a
  job exits 1. It is not a hidden finding (it fails), but it is not the same rule
  as the temporal U. Open question: should N be U?

### Deadlock on the bounded engines

Decided: bounded Apalache reports a reachable deadlock as the
result `Deadlock`, and that `allow Deadlock` lets the run go on past it, as on the
other engines. The read and the measurement:

(a) Apalache 0.62.3, measured on hand-written modules (a Linux machine): `Two` (x = 0
goes to x = 1, which has no successor: a deadlock at depth 1) gives `NoError`,
exit 0, with `--length=0` and `--length=1`, and `Found a deadlock.`, `The outcome
is: Deadlock`, exit 12, with `--length=2` (trace `violation0.itf.json`). `Three`
(deadlock at depth 2) gives `NoError` at lengths 1 and 2 and `Deadlock` at 3. So
Apalache reports a deadlock at depth d when it tries step d + 1, only with
`--length` >= d + 1. It never reports a false deadlock at the bound; it misses a
deadlock at the last state of the bound (depth = length). With `--no-deadlock`,
or with the config line `CHECK_DEADLOCK FALSE`, the outcome is
`ExecutionsTooShort`, exit 0. Talia already writes `CHECK_DEADLOCK FALSE` for
`allow Deadlock` (plan/jobs.rs), and Apalache reads it, so `allow Deadlock`
already goes on past the deadlock: no new option is needed there.

(b) Z3 (`--engine symbolic`) has no deadlock check: `z3_reports_no_deadlock_and_native_does`
(fault H, a recorded limit) expects BoundedHolds on `deadlock_real`
where native reports Deadlock. With or without `allow Deadlock` the outcome is the
same.

(c) Native reports Deadlock with no bound and goes on after it (option B: a job
with its own deeper failure reports it); TLC reports the first event in
breadth-first order. With `allow Deadlock` both go on and report Holds.

The meanings agree on what a deadlock is (a reachable state with no step). They
differ in what each engine can see:

| Difference | Smallest model | Native | TLC | Z3 | Apalache |
| --- | --- | --- | --- | --- | --- |
| X1: the bound | `Two`, `--length 1` | Deadlock | Deadlock | BoundedHolds | BoundedHolds (the deadlock is at the last state of the bound) |
| X1b: two actions | `x = 0` steps by `one` to 1 (no step) or by `skip` to 2, 4, 6 | Deadlock | Deadlock | BoundedHolds | measured through talia: `--length 2` BoundedHolds, `--length 6` Deadlock (the stop at x = 6, depth 3); with `one` alone, `--length 2` gives Deadlock. Read from the measurements, not from Apalache's source: a deadlock is reported only when no execution of exactly k steps can go on, so a deadlock on one branch is missed while another branch goes on. A missed deadlock, never a false one |
| X2: Z3 has no deadlock check | `Two`, `--length 2` | Deadlock | Deadlock | BoundedHolds | Deadlock |
| X3: a spec with `constraint` or `action constraint` | `Two` with `constraint c` (c never false) | Deadlock (measured) | Deadlock (measured) | BoundedHolds (measured) | BoundedHolds (measured at `--length 6`): the Apalache step `TaliaStep` is `(enabled /\ constraints) \/ UNCHANGED vars` (backend/lower/specification.rs:110-150), so every state can stutter and no deadlock exists |
| X4: the first event | deadlock at depth 1 (x = 1); `small` fails at depth 2 (`x < 3`) or depth 3 (`x < 5`) | Counterexample for `small` (option B) | the first event of its breadth-first order | Counterexample | Counterexample at both depths (measured; test row `first_event`). With X1b: Apalache reports a deadlock at step k only when no execution of exactly k steps can go on, and checks the invariant of each state first. So Apalache Deadlock against a deeper Z3 violation (row F against D) does not occur |
| X5: an error in the step | the table "X5: run-time errors in the step" below | ToolError (a spanned error) | ToolError | ToolError | was Deadlock (or BoundedHolds); now the same ToolError |
| X6: no initial state | `init_empty_choice.tal`, `range_parameter_violation.tal` | ToolError | ToolError | ToolError (`initial condition has no state`, not the native text) | Apalache says `Found a deadlock` before any `State 0:` line; talia keeps it a ToolError (the rule reads Deadlock only after `State 0:`). Since the Apalache fault work an error in `init` never leaves `Init` with no state: see X7 |

#### X5: run-time errors in the step (2026-11-11)

The cause, read in `src/backend/lower/runtime_flags.rs` and in the Apalache text
of `empty_choice.tal`. The module has a flag for each run-time check, and the
step sets the flag: `Next == original /\ flag' = (flag \/ bad)`. So the flag is
set only in a successor of the step. When the error also turns the step off,
there is no successor: `\E x \in {} : ...` is FALSE, and Apalache reads
`Assert(P, msg)` as `P`, so a guard like `6 // divisor > 1` reads its fallback
value 0 and is FALSE. The flag is never set, the run-time invariant never fails,
and Apalache sees a state with no step: `Found a deadlock`. Under
`allow Deadlock` (`CHECK_DEADLOCK FALSE`), or with a `constraint` (the stutter
branch of `TaliaStep` keeps the flag), the same state gives a false
`BoundedHolds`. The check itself was there: `runtime_choice_checks_in_action`
found the empty choice. Only a failed `requires` had a fallback step.

The fix has two parts:

1. The module (`runtime_flags.rs`). The step is
   `IF (some step check fails) THEN (every state variable keeps its value) ELSE original`,
   and the flags are set as before. This is the old `requires` fallback, for every
   step check. A state with a failure always has one step, so the flag is set and
   Apalache reports the located error. A check that reads a primed value is left
   out of the condition (Apalache cannot read a prime before the step assigns it);
   no such check makes a deadlock in this table. The stop flag of
   `action constraint` is not in the kept variables: the spec step assigns it.
2. The result (`src/trace/apalache.rs`, `confirm_deadlock`). Each Apalache
   `Deadlock` is checked on the native engine with the last state of its trace.
   A native error is the result (the native text). A native step makes it a
   ToolError that names "Found a deadlock" and the number of native steps. A
   trace that cannot be read is a ToolError too. Only when native also finds no
   step and no error is the result `Deadlock`. This covers every error kind with
   the reference engine, also kinds that the module does not encode.

The cost. Part 1 adds one `IF` around the step, with a condition that the
module already computes for the flags, and one stutter transition. It changes
only modules with a step check. Part 2 costs one native successor computation
for each Apalache Deadlock job, and nothing on any other result. Both repair a
wrong result, so neither has a `--disable-opt` switch.

What changes. Before, in a state with a failure and an enabled step, the flag
was already set in the successor: the error was reported. After, such a state
takes only the stutter step, which sets the flag: the same error at the same
depth. So a result changes only where the state with the failure had no step:
`Deadlock` or `BoundedHolds` becomes the located ToolError.

Measured with `talia check --length 3` (a Linux machine, 2026-11-11). Native and TLC
were the same before and after. Apalache "before" is the base build. Every
Apalache ToolError has the native text and location. Z3 is `--engine symbolic`
(fixed binary; its text and location are the native ones too).

| Kind | Fixture (`tests/fixtures/contracts/`) | Native | TLC | Z3 | Apalache before | Apalache after |
| --- | --- | --- | --- | --- | --- | --- |
| constant empty choice in `step` | `empty_choice.tal` | ToolError | ToolError | ToolError | **Deadlock** | ToolError |
| missing map key in a guard | `guard_absent_lookup.tal` | ToolError | ToolError | ToolError | **Deadlock** | ToolError |
| division by zero in a guard | `guard_division_zero.tal` | ToolError | ToolError | ToolError | **Deadlock** | ToolError |
| `list.first` of an empty list in a guard | `guard_list_first.tal` | ToolError | ToolError | ToolError | **Deadlock** | ToolError |
| failed `requires` in a guard | `guard_requires.tal` | ToolError | ToolError | ToolError | ToolError (old fallback) | ToolError |
| constant empty choice, `allow Deadlock` | `empty_choice_allow_deadlock.tal` | ToolError | ToolError | ToolError | **BoundedHolds** | ToolError |
| constant empty choice, `constraint` | `empty_choice_constraint.tal` | ToolError | ToolError | ToolError | **BoundedHolds** | ToolError |
| constant empty choice, `action constraint value' == value` | `empty_choice.tal` with that spec line (not a fixture; measured once) | ToolError | not measured | not measured | **BoundedHolds** | ToolError |
| missing key, guard true by its fallback | `absent_lookup_step.tal` | ToolError | ToolError | not measured | ToolError | ToolError |
| zero divisor in an update | `modulo_zero_step.tal` | ToolError | ToolError | not measured | ToolError | ToolError |
| range left by an update | `range_violation.tal` | ToolError | ToolError | not measured | Counterexample | Counterexample (since the Apalache range change: ToolError, X8) |
| `assert` false in an action | `asserts.tal` | Counterexample (structural: Deadlock) | same | not measured | same | same |
| real deadlock | `deadlock.tal` | Deadlock | Deadlock | not measured | Deadlock | Deadlock |
| real deadlock, `allow Deadlock` | `allow_deadlock.tal` | Holds | Holds | not measured | BoundedHolds | BoundedHolds |

Bold: a wrong result. Notes on the other rows:

- A missing key in an update, a list index out of range in an update, and a zero
  divisor in an update give ToolError on all engines before and after: the step
  stays on with the fallback value, so the flag is set.
- `pick` and a list index of a state list are refused on Apalache before any run
  ("not supported on the Apalache engine yet"), so they cannot read as Deadlock.
- A range left by an update is a Counterexample of `TaliaTypeOK` on Apalache
  (`live_declared_ranges_are_type_invariant_predicates`), not the ToolError of
  native and TLC. It is not a deadlock and it is recorded; it is not changed here.
  Since the Apalache range change it is the located ToolError (X8).
- `assert` is a property, not an error: the action has a failure branch, so the
  step stays on.
- An error in `init` (X6) is not in this change.

In `parity-symbolic`, an Apalache Deadlock pair is not compared (class D above);
each side is held to its expect. Before the fix, `empty_choice.tal` with
`expect Deadlock` gave Z3 ToolError against Apalache Deadlock: a pair not
compared, failed by the Z3 side. After it, each row of the table above with a
ToolError gives ToolError on both sides: a definite pair that agrees and fails
any expect (test `parity_symbolic_apalache_step_error`: exit 1, definite 2,
inconclusive 0).

The tests: `apalache::apalache::tool_apalache::live_step_errors_are_errors_not_deadlocks`
(each failing row, the real deadlock and `allow Deadlock`),
`live_choice_domains_and_partial_operations` (`empty_choice` is now the located
ToolError), `trace::apalache::tests::an_apalache_deadlock_needs_a_native_state_with_no_step_and_no_error`
(part 2 alone: a native error, a native step, no trace, a real deadlock), and
`cli::stops::tool_apalache::parity_symbolic_apalache_step_error`.

The inductive check (`--inductive`) now passes `--no-deadlock` to both Apalache
runs: the step run starts from any state of the invariant, so a state there with
no successor is not a reachable deadlock. Before, such a state gave
`Found a deadlock` and the job was a ToolError; with the Deadlock rule it would
have read as Deadlock, a wrong result.

The stops model does not model an Apalache deadlock (Apalache is in
`ignores_deadlock`). The D rows are covered by unit and integration tests only.

#### X7: errors in `init`, in values and in step invariants on Apalache (2026-11-11)

Four holes of the same class as X5, found by reading `runtime_flags.rs`,
`runtime_checks.rs` and the Apalache text of small models, then measured.

1. A constant empty choice in `init` had no flag: the choice checks were read
   from the step only. `Init` was FALSE, so Apalache said `Found a deadlock`
   (its own text), and under `allow Deadlock` "no violation". Now the choice
   checks of `init` get flags too, and `Init` is
   `IF (some init check fails) THEN (each state variable = its default) ELSE original`,
   as the step fallback of X5. An init value cannot read state (the checker
   refuses it), so no init failure reads a state variable. In a state with a
   failure the default values can leave a declared range, so `TaliaTypeOK` is
   not read where an init flag is set: the run reports the error, as native does
   (before, `init_range_fallback.tal` was a Counterexample of `TaliaTypeOK`).
   An init flag whose failure reads no state is assigned first in `Init`, and the
   condition of the fallback reads the flags (Apalache reads a variable of `Init`
   after its assignment). So each failure is written once. When the condition
   repeated the failures, `graphs-engine-agreement.tal` (its `init` is one long
   `&&` of library calls, and each failure repeats the part of it before the
   check) grew from 941 to 1602 lines and passed the 600 s limit of
   `community_libraries_agree_on_apalache`; base 123 s alone, now 276 s alone on
   a shared machine (not timing numbers). The rest of the cost is one real new
   check (point 2: the image value at `talia:graphs:68:23`, read at 4 call
   sites).
2. A check inside a map value, an image value or a filter predicate was not
   read (`runtime_checks.rs` skipped them, so that no flag named a bound local).
   Native evaluates them for each element. Now the failure is read under `\E`
   of the binders. The map that the Apalache text builds for a write of one key
   (`[b \in DOMAIN m \cup {k} |-> IF b = k THEN v ELSE m[b]]`) is no source map:
   its written value `v` is read once, with no `\E` (with `\E`, the test
   `arithmetic_and_nested_writes_hold_on_apalache_when_available` timed out:
   the text of its model grew from 414 to 1062 lines; now 498). Before: "no violation" on Apalache for
   `init_map_value_division.tal` and `filter_predicate_division.tal`, also with
   `allow Deadlock`. A choice check under a guard that reads the binder of an
   outer choice named that binder outside its `\E` ("Unknown operator"); it is
   now under `\E` too, and the check of an invoked action reads its arguments.
3. A step invariant reads a step. Its checks were read in `Init` (unprimed) and
   after each step (primed). A check of `xs'[i]` put a primed value into `Init`,
   and SANY refused the module: "\land has both temporal formula and action as
   arguments". This is the known fault "refines of an indexed instance": the
   model of a mapped-step job had such a step invariant. Now a property whose
   text reads a primed value is a step property: its checks are not read in
   `Init`, and are read on each step as they are written (`xs[i]` before the
   step, `xs'[i]` after it). A check under `(e)'` is primed.
4. `--inv` of Apalache replaces the invariants of the config. So a step job (a
   step invariant, a refinement) never read `TaliaTypeOK` nor any flag. Now a
   step job passes the invariants of its config, in their order, before its
   action invariant, and a located error of a step job stays a ToolError (it was
   turned into NotChecked).
5. Apalache numbers verification conditions, not invariants: it splits an
   invariant whose body is a conjunction into one condition per conjunct
   (`TaliaTypeOK` of two range bounds gives two). The first condition of each
   invariant has its place in the config, and the other conditions follow all of
   them (measured on four configs with Apalache 0.62.3). talia read the number as
   the place of an invariant, so a later conjunct named no invariant; the shared
   run then ran each job alone, and each job got the Counterexample of
   `TaliaTypeOK`: in `range_other_property.tal` the job of `nonneg`, which holds
   in each state, was a Counterexample. talia now maps the later conditions with
   the counts that Apalache prints ("VCGen produced N"), and a job other than the
   types job whose run fails on `TaliaTypeOK` is a ToolError that names the types
   job, as on native, TLC and Z3. A flag invariant is one condition, so a
   run-time error was always mapped right.

Also: a constant divisor that is not a positive number (`1 % 0`, `const zero = 0`)
made Apalache stop with "Input error: Division by zero" in the branch that the
failed check never takes. That branch now divides by
`IF divisor > 0 THEN divisor ELSE 1`, and the flag reports the native text. And
the steps of an Apalache trace that no named action takes (an authored
`step { next { ... } }`) had no name; they are now named by the native step
between the two states, when every native step there has one name.

Measured with `talia check --length 3` (a Linux machine). Apalache "before" is the
the base build. Native and TLC do not change (the fix is in the Apalache text
and the Apalache result only).

| Kind | Model | Native | TLC | Z3 | Apalache before | Apalache after |
| --- | --- | --- | --- | --- | --- | --- |
| constant empty choice in `init` | `init_empty_choice.tal` | ToolError | ToolError | ToolError (Z3 text) | ToolError ("Found a deadlock.") | ToolError |
| the same, `allow Deadlock` | `init_empty_choice_allow_deadlock.tal` | ToolError | ToolError | ToolError (Z3 text) | **BoundedHolds** | ToolError |
| nested constant empty choice in `init` | `init_nested_empty_choice.tal` | ToolError | ToolError | ToolError (Z3 text) | ToolError ("Found a deadlock."); **BoundedHolds** with `allow Deadlock` | ToolError |
| zero divisor in a map value in `init` | `init_map_value_division.tal` | ToolError | ToolError | ToolError | **BoundedHolds** | ToolError |
| zero divisor in a filter predicate of the step | `filter_predicate_division.tal` | ToolError | ToolError | ToolError | **BoundedHolds** | ToolError |
| missing key in `init`, declared range | `init_range_fallback.tal` | ToolError | ToolError | ToolError | **Counterexample** | ToolError |
| empty choice under a guard on the outer binder | `guard_binder_empty_choice.tal` | ToolError | ToolError | ToolError | ToolError ("Unknown operator") | ToolError |
| constant zero divisor | `constant_zero_divisor.tal`, `modulo_zero.tal` | ToolError | ToolError | ToolError | ToolError ("Input error: Division by zero") | ToolError |
| step invariant reads a key after the step | `step_invariant_lookup.tal` | Holds | Holds | BoundedHolds | ToolError (SANY) | BoundedHolds |
| step invariant reads a missing key after the step | `step_invariant_absent_key.tal` | ToolError | ToolError | ToolError (`grows`); structural no violation | ToolError (SANY) | ToolError |
| indexed `refines` with that step invariant | `tests/fixtures/refinement/mapped_step/indexed.tal` | Holds, Holds, Holds, Counterexample | the same | bounded, the same | ToolError (SANY), NotChecked | bounded, the same as native |
| value errors in `init` (lookup, `list.first`, a divisor on one path, `requires`) | `absent_lookup.tal`, `list_empty_error.tal` and 3 more | ToolError | ToolError | ToolError | ToolError | ToolError |
| range left by an update: another property that holds | `range_other_property.tal` (`nonneg`) | ToolError | ToolError | ToolError | **Counterexample** | ToolError (names the types job) |
| range left in `init` or by an update; fixed key set in `init` | `range_violation.tal`, `range_init_violation.tal`, `missing_initial_key.tal` | ToolError | ToolError | ToolError | Counterexample | Counterexample (not changed: a decision; since the Apalache range change ToolError, X8) |

Bold: a wrong result. Every Apalache ToolError after the fix has the native text
and place. Open on Z3 (not changed here): an empty choice in `init` is
"initial condition has no state", and a run-time error of a step invariant is
not reported for the structural job.

The tests: `apalache::engines::*` (each row on the four engines),
`trace::apalache_output::tests::a_violated_condition_names_its_invariant` (the
numbers of point 5), and
`native::explore::contract_outcomes_match_the_recorded_safety_results` (the new
rows of `cases.json`).

#### X8: range and fixed-key checks on Apalache (2026-11-11)

Since 2026-11-11, Apalache reads the range and
fixed-key checks as run-time flags, so that it gives the located error of the
other engines. Before, `actions.rs` wrote these checks for TLC only, and
Apalache gave a Counterexample of `TaliaTypeOK` (a state check), or "no
violation" (a check of a value that never reaches a state: a function argument,
a function result, a record field read only by a property).

What the Apalache text has now:

1. A write in `init` or in a step checks the WRITTEN VALUE in the state before
   the step (the update value, each written entry and key, the map of
   `m |-> v`), and the fixed key set of a whole-map write. So the failure reads
   no primed value, and the step fallback of X5 takes it: the state keeps its
   values and the flag is set. The bad value never reaches a state, so
   `TaliaTypeOK` cannot fail before the flag. In `init` the check is an init
   flag of X7 (default values, `TaliaTypeOK` not read). After the flag walk the
   check is `TRUE` in the action: where it fails, the fallback is taken anyway.
   Except a write of a type that can hold a message or an option: Apalache has
   no type for a variant literal outside the write ("annotate an empty
   collection"), so that check reads the new state (`x'`), as on TLC. The bad
   value then reaches a state, and `TaliaTypeOK` is not read where such a flag
   is set, so the run reports the flag in that state. For these writes a
   failure of the same step that native reads later is reported first.
2. `checked_value` checks on Apalache too: function arguments and results,
   record and message fields, record update fields, a named function passed as
   a value. An action argument is checked beside the call
   (`Assert /\ action(arg)`), so the body reads the plain argument.
3. Each value is written once (`runtime_sharing.rs`). A checked value that is
   no name or literal is `LET v == e IN IF Assert(P(v)) THEN v ELSE d`. A range
   predicate is one definition per predicate, `TaliaRange_<n>(v)`, annotated
   `(T) => Bool` (`TaliaTypeOK` and `ASSUME` keep their text). The flag walk
   reads an operator body as a template with the arguments put in; an argument
   of more than 6 nodes, and a condition of more than 12 nodes that guards
   checks (the left of `&&`, an `IF` test, a `CASE` arm), is one definition
   `TaliaValue_<n>(x, y)` whose parameters are the local names that it reads
   (none: a 0-argument definition), annotated with their types; a `LET` around
   each check stays only where such a name has no value type. Put in as text,
   an argument was written at each read of its parameter in each check: the
   text grew with the product of the reads (the base already wrote the map of
   records of `mcboulanger.tal` 6,196 times). Apalache 0.62.3 inlines these
   definitions (its `InlinePass` output has none left), so they shorten the
   text and the type check, not the formula. An empty set or list literal has
   no check (it cannot fail, and Apalache cannot type its elements).
4. The checks of the `init` and step helpers of a `refines` fail every job, as
   on native (row V: a zero divisor in a mapping was found, but no job read its
   flag: "no violation"). The range of a mapped abstract state is the
   constructor check in those helpers, so `TaliaTypeOK` no longer holds it.
5. Order. Apalache reports the first failed flag in the order of the config
   (measured: `shared_check_order.tal` on the base gave the flag found first in
   `init`). The flags are numbered so that each root (init, the step, each
   property) keeps the order in which it reads its checks
   (`runtime_order.rs`). Native reads the writes of a step in the order of the
   states. Not copied (a DECISION): two checks under one `\E` (native takes the
   first element), the arguments of one call (native evaluates all arguments,
   then their ranges), an empty choice (read after its root).
6. The step writes each failure once: a flag whose failure reads no primed
   value is assigned first, and the fallback reads the primed flag (as X7 did
   for `init`).
7. A state property is read primed after a step. A state is primed, and a read
   of a definition that reads a state is primed as a whole (`(f(a))'`). Before
   (also in the base), a definition kept the state before the step: a check
   guarded by `above(0)`, a function of `x`, was read with the old `x`
   (`invariant p { above(0) => 10 // (x - 1) >= 0 }`, `x` counting up from 0:
   native and TLC report the divisor at `x = 1`, Apalache passed).
8. `--inductive`: the step run starts in a state of the invariant with no flag
   set. `TaliaTypeOK` is not read where an init flag is set, so a start with
   such a flag could leave a declared range.

`TaliaTypeOK` keeps its range and fixed-domain predicates: with point 1 they
cannot fail before a flag of a write, and they stay as the guard of a path that
no flag covers. Removing them needs a proof.

Measured with `talia check --length 3` (Apalache 0.62.3). "Before" is
the base build.

| Kind | Model | Native | TLC | Z3 | Apalache before | Apalache after |
| --- | --- | --- | --- | --- | --- | --- |
| range left by an update | `range_violation.tal` | ToolError | ToolError | ToolError | **Counterexample** | ToolError |
| range left in `init` | `range_init_violation.tal` | ToolError | ToolError | ToolError | **Counterexample** | ToolError |
| fixed key set in `init` | `missing_initial_key.tal` | ToolError | ToolError | ToolError (place 1:1) | **Counterexample** | ToolError |
| function argument in a step | `range_function_argument_violation.tal` | ToolError | ToolError | ToolError | **BoundedHolds** | ToolError |
| function argument read by an invariant | `range_function_argument_property.tal` | ToolError (both jobs) | ToolError (both) | `p` ToolError, structural BoundedHolds | **BoundedHolds** (both) | ToolError (both) |
| the invariant fails only in the bad state | `range_invariant_bad_state.tal` | ToolError (both) | ToolError (both) | ToolError (both) | **Counterexample** (both) | ToolError (both) |
| the invariant fails in the state before the error | `range_invariant_same_state.tal` | structural ToolError, `small` Counterexample | as native (since fault 1) | as native | Counterexample (both) | as native (since fault 1) |
| the error comes first, the invariant would fail later | `range_invariant_later.tal` | ToolError (both) | ToolError (both) | ToolError (both) | not measured | ToolError (both) |
| a check guarded by a function that reads a state | (model above, point 7) | ToolError (both) | ToolError (both) | `p` ToolError, structural BoundedHolds | **BoundedHolds** (both) | ToolError (both) |
| a parameter `Option(0..3)` passed `Some(5)` | (model only) | ToolError, text "value is outside" | ToolError "v is outside" | the same | **BoundedHolds** | ToolError "v is outside" |
| a range and a divisor in one step | `range_write_order.tal` | range | range | range | **divisor** | range |
| a check found first in `init` | `shared_check_order.tal` | `b` divisor (15:10) | the same | the same | **`f` divisor (4:23)** | 15:10 |
| zero divisor in a refinement mapping | `refinement/mapping_error/division.tal` | ToolError (both) | ToolError (both) | `a` ToolError, structural BoundedHolds | **BoundedHolds** (both) | ToolError (both) |
| twins | `range_function_argument_holds.tal`, `range_holds.tal`, `mapping_error/division_holds.tal` | Holds | Holds | BoundedHolds | BoundedHolds | BoundedHolds |

Bold: a wrong result. Every Apalache ToolError after the change has the native
text and place. `range_invariant_same_state.tal` is the X4 class.
The rule of 2026-11-11: the native rule on every engine. A run-time error
stops the jobs of its scenario that have no result yet; a job whose invariant
failed in an earlier state keeps its counterexample. `shared_apalache.rs` and
`shared_tlc.rs` gave the error to every job of the scenario, also to a job that
an earlier run of the same exploration had finished (that run stopped at the
earlier failure). Now only jobs with no result take it; after the TLC loop, a
job of another exploration keeps a violation whose trace has no more states
than the error trace.
Open on Z3 (src/symbolic, not changed here): an argument range read only by a
property, and a mapping error, are not reported for the structural job; a fixed
key set in `init` names 1:1.

The changed expectations (Counterexample to the located error on Apalache):
`apalache::apalache::tool_apalache::live_declared_ranges_are_located_errors`
(was `..._are_type_invariant_predicates`), `check::meaning_faults::tool_apalache::a_range_failure_is_a_located_error`
(was `a_range_failure_is_a_counterexample`), and the Apalache text tests
`apalache::apalache::declared_ranges_emit_apalache_int_types_and_checks` and
`backend_tla::backend::range_types_emit_boundary_assertions_and_recursive_type_invariants`
(the range messages are now run-time checks), and
`apalache::engines::tool_apalache::a_range_left_is_no_counterexample_of_another_property`
(the error of `nonneg` on Apalache is now the located range error, not the
text that names the types job). `cases.json` records the native
outcome only; its rows for these fixtures did not change; six new rows.
New tests: `apalache::engines_ranges::*`.

The cost (`talia compile --apalache` of the 908 `.tal` files under
`tests/fixtures` and `examples/public/ports`, base against this change): 248 the
same, 284 fail on both with the same message, 376 differ, 0 differ in exit
code. 306 files gain 664 flags (3,157 -> 3,821); no file loses one. The 376
texts grow from 1,054,641 to 5,654,101 lines. The largest: `mcboulanger.tal`
(two copies) 420,156 -> 2,730,123 (its base text already repeats a derived map
of records in each flag; each new field check is one more such flag),
the Paxos port 1,705 -> 9,138, `paxos-view.tal` 1,062 -> 7,819,
`recursion_symbolic.tal` 358 -> 2,569. Part 2 (point 3, same files and
script): 203 the same, 284 fail on both, 421 differ (the sharing also changes
base flags), 0 differ in exit code; the same flags and configs as part 1. The
421 texts go from 1,070,917 to 165,371 lines (x0.15): `mcboulanger.tal`
420,156 -> 8,231, the Paxos port 1,705 -> 2,433 (x1.43), `paxos-view.tal`
1,062 -> 1,897 (x1.79), `recursion_symbolic.tal` 358 -> 579. Part 1 alone on
Apalache (load 8 to 20;
not timing numbers): `graphs-engine-agreement.tal` (`--length 1`) BoundedHolds
in 152 s before, 177 s after; the Paxos port (`agreement`, `--length 3`)
ToolError "Expected a constant integer range" (an Apalache limit) in 39 s
before, Timeout at 900 s after; `mcboulanger.tal` (`mutual_exclusion`,
`--length 1`) out of JVM heap (2 GB) before (73 s) and after (146 s).
The Paxos Timeout was the type checker: Snowcat had not ended after 420 s on
the part 1 text (the base reaches the model checker in 46 s). After part 2
(alone, not timing numbers): `graphs-engine-agreement.tal` BoundedHolds in 223
s before, 24 s after; the Paxos port the same Apalache limit ("Expected a
constant integer range") in 52 s before, 92 s after; `chang_roberts`
(`correctness`, `--length 3`) the same limit in 205 s before, 55 s after; YoYo
(`type_ok`, `--length 2`) a SANY error ("This duplicates ...") in 4 s before,
out of 4 GB after 411 s; `mcboulanger.tal` out of heap in 46 s before, Timeout
at 900 s after. None of the last two has a result before or after.

### `--engine parity` (TLC against native), read for the same hole

`compare_tlc_native` tests `tlc_job.matched` on every pair (comparison.rs:81) and
`native_job.matched` on every pair (comparison.rs:118). It has no inconclusive
pair: a Timeout on either side fails the run. The one excused pair,
`tlc_cannot_check`, excuses only the TLC side, which is then a ToolError (no
definite result); the native side is still tested at line 118. So a TLC timeout
with a native Counterexample, the reverse, and a `tlc_cannot_check` pair with a
native Counterexample against the expect all exit 1 today. No hole, no change.
Unit test: `parity_fails_every_side_against_its_expect`.

The differences between the two parity modes:

| # | Case | `parity` | `parity-symbolic` | Intended |
| --- | --- | --- | --- | --- |
| Diff 1 | A Timeout on one side | fails (matched is false) | inconclusive; the other side is held to its expect | yes: cli.md:129; a Z3 query timeout is common and strict TLC/native parity is the conformance gate (cli.md:107-112) |
| Diff 2 | One engine cannot check the job | `tlc_cannot_check`: TLC excused, native still tested | temporal: not compared; before the fix Z3 was not tested (F2b) | the skip yes, the hidden Z3 result no (fixed) |
| Diff 3 | State counts | compared on complete explorations | not compared (bounded engines report none) | yes |
| Diff 4 | Trace lengths | finite safety traces | Counterexample and Witness traces | yes, both give shortest bounded traces |
| Diff 5 | No pair compared | no rule (every pair is compared) | exit 1 when `definite_count` is 0 | yes, cli.md:129 |
| Diff 6 | JSON lists the disagreements | `engines_disagree` | not listed; only the job rows and the exit code show it | no: a gap in the report, not a wrong exit code. Not changed (a contract change for the docs session) |
| Diff 7 | An interrupt of the first engine | native is not run (`interrupted_jobs`) | Apalache still starts and sees the interrupt flag | harmless: exit 130 either way |
| Diff 8 | Both sides NotChecked | fails (TLC not matched) | not compared | yes for parity-symbolic: only after an interrupt, which exits 130 |

## Inventory: every way a run can end early

Verdict and exit code are read from the code path to the report and to `main.rs`.
"Forced" names the repro that ran on the real binary. "Read only" names how the
path was checked.

### Native (direct worker path, ordered path, parallel publication, spill, liveness)

| # | Stop | Where it is detected | Flag and branch | Verdict | Exit | Checked by |
| --- | --- | --- | --- | --- | --- | --- |
| N1 | `--timeout` during expansion or publication | `search_lifecycle.rs:45-75` (`stop_reason`), polled in `worker_search.rs:254-262` and `:231`, exact at each level end (`worker_levels.rs:61`); ordered: `expansion.rs:31,53,85,121,152` and `ordered_search.rs:55,184` | `graph.timed_out`; `reporting.rs:111` (`after_stop`) gives `Timeout` to a job with no recorded fact; a found result keeps `matched` for an expected own counterexample or witness (since the stop rule of 2026-11-14; before: cleared) | `Timeout`, or the found result with "search stopped" | 1 | forced: `wide.tal` n07-n11; model row `SearchTimeout` |
| N2 | `--timeout` during a disk compare | `storage.rs` `equals_until` returns `None`; `worker_search.rs:341-353` | `stop_with_shared` sets `timed_out` (the spill bug of `../spill/` is fixed here) | as N1 | 1 | read only (needs the timing of `../spill/repro`); model row `CompareTimeout`, mutation m10 |
| N3 | `--timeout` during a spill write | `memory.rs:113-144` | `incomplete` and `timed_out` (or `interrupted`) | as N1 | 1 | read only; model row `SpillTimeout`, mutation m11 |
| N4 | `--timeout` in the liveness check | `liveness/lifted.rs:143` (`timed_out`), every phase: `checking.rs:100,174,306,312,354,466,474,481,484`, `acceptance.rs:70-225`, `atoms.rs:32,128,235`, `product.rs:37,46,124`, `components.rs:113,130`, `lasso.rs:69,179`, `tableau.rs:20,52` | each returns `timeout()` | `Timeout` | 1 | forced: `liveness_cut.tal` n05; model row `LivenessTimeout` |
| N5 | `--timeout` in the scan of `always` (after a deadlock or a stop) | `liveness/checking.rs:83`, `liveness/stopped.rs:46`: `break` | none | `Deadlock` (F1) | 0 with `expect Deadlock` | forced: `scan_cut.tal` n01-n04; model row `ScanTimeout` |
| N6 | `--max-states` | `budget.rs:94-114` sets the flag at once; `worker_store.rs:18`, `ordered_search.rs:192`, `search_setup.rs:154` | since the stop rule of 2026-11-14: `Stop::Budget` (`checking.rs`, `stopped`); `after_stop` keeps a recorded counterexample, witness or deadlock of a job that is not temporal with the note "the state budget"; any other job `check_budget::stopped` | the kept result, else `NotChecked`, reason "budget exhausted" | 1 | forced: n13 (before), n24, n27; model row `StateBudget` |
| N7 | `--max-millis` | the search reads the clock; the deadline thread sets the flag (`budget.rs:143-167`) | as N6 ("the time budget"); a deadline after the search: `after_late_stop` for the jobs reported after it; `checking.rs:359-371`: the budget report only to a job with no result (fault 2 fixed); race of fault 1 fixed | the kept result, else `NotChecked` / `NotRun` | 1; 0 when the deadline passed after the last report | forced: n14; model rows `TimeBudget`, `LateBudget` (a deadline after a complete search) |
| N8 | Ctrl-C, SIGTERM | `trace/interrupt.rs:8,25` | `graph.interrupted` (`search_level.rs:13`, `stop_reason`); since the stop rule of 2026-11-14 `Stop::Interrupt` and `after_stop`, after the search `after_late_stop`; exit 130 from `trace::interrupted_by_signal` | the kept result with "an interrupt (Ctrl-C or SIGTERM)", else `ToolError`, reason "interrupted" | 130 | forced: n19; existing test `sigint_stops_native_exploration_with_a_nonmatching_partial_report`; model row `Interrupt` |
| N9 | memory watch over the limit | `memory.rs:178-180` calls `stop_for_memory` (`interrupt.rs:87`) | as N8, cause "the memory limit", reason "memory limit" | the kept result, else `ToolError` | 1; 0 under `--tlc-parity` when each job kept its expected first event (C) | forced: n15; model row `MemoryStop` |
| N10 | memory watch, last resort or a phase that does not end | `memory.rs:182-186` | `process::exit(1)`, no report | none | 1 | read only; model row `WatchExit` |
| N11 | ordered path: the level does not fit the memory left | `expansion.rs` `transient_limit`; `search_level.rs:18-23` | `graph.error` "memory limit reached" | `ToolError` or the found result, "search stopped" | 1 | read only; model row `EngineError` |
| N12 | spill root or directory cannot be created; spill disk budget; a failed write or flush | `storage.rs:315-345`, `storage.rs:347-350`, `memory.rs:97-131`; `worker_levels.rs:57-59`, `worker_search.rs:171-174`, `ordered_search.rs:66-71,128-134,209-222`, `search_setup.rs:144-151` | `graph.error` | `ToolError` or the found result, "search stopped" | 1 | forced: n16 (root), n17 (write, `ulimit -f`); model row `EngineError` |
| N13 | a runtime error in the model | `search_level.rs:52-56,74-77,104-107`, `worker_search.rs:fail` | `graph.error` (`reporting.rs:171`, `result_order.rs:229`) | as N12 | 1 | forced: n22; `../result_logic/` |
| N14 | a failed read of a spilled row | trace reads use `.expect` (`trace_values.rs:19,48,83`, `ordered_search.rs:400`) | panic | none | 101 | read only (`../spill/NOTES.md`); model row `Panic` |
| N15 | a worker panics | `worker_pool.rs:46,223` (`assert!(!panicked)`), `expansion.rs` `expect("native exploration worker panicked")`, `parallel_publication.rs` join `expect`, `checking.rs:89` | panic through `main.rs:91` | none | 101 | read only; model row `Panic` |
| N16 | a worker ends early | a worker leaves `expand_level` only at `should_stop` or `fail` (`worker_levels.rs:136-175`) | the flags of N1, N8, N13 | as those | as those | read only |
| N17 | `--stop-at-first` | `search_lifecycle.rs:123`; `search_level.rs:42-101`; `worker_search.rs:320-327,388-412` | `graph.stopped_job`; `reporting.rs:103` gives other jobs `NotChecked`; the winner may pass (cli.md:139) | the found result; others `NotChecked` | 1 unless every job is the winner | forced: n18; model row `StopAtFirst` |
| N18 | `--tlc-parity`: no later event can change a job | `search_lifecycle.rs:135`, `ordered_search.rs:105` | no flag; every job's first event is the deadlock or earlier | the first event (option A) | 0 when matched | read only; `../result_logic/`; model row `ParityDecided` |
| N18b | `--tlc-parity` with a budget, Ctrl-C, SIGTERM or the memory watch (since the stop rule of 2026-11-14) | `result_order.rs:Facts::new`: the stop has no rank | a budget: the note on a kept job, `matched` kept (since 2026-11-15); an interrupt: no note; `fail_stopped_run` does not run | the first event of a job that is not temporal, else NotChecked / ToolError (finding B fixed 2026-11-15) | 1, 130; 0 after the memory watch or a budget when each job kept its expected first event (C) | forced: n25, n26; model rows `StateBudget`, `Interrupt`, `MemoryStop` on NativeParity |
| N19 | `--simulate` with `--timeout` | `simulation.rs:82,92` | `result.timed_out` | `Timeout` | 1 | forced: n20; model row `SimTimeout` |
| N20 | `--simulate` with Ctrl-C, SIGTERM or the memory watch | before the fix: not read (F3); now `simulation.rs:82,96` and `checking.rs:137-143` | `mark_interrupted` | `ToolError`, reason "interrupted" or "memory limit" | 130 / 1 | forced: n21, n23 before and after the fix; model row `Interrupt` on `Simulation`, mutation m26 |
| N21 | state count past `u32` | `expect("native state count exceeds u32")` | panic | none | 101 | read only |
| N22 | `ExploreLimit` (state cap, time cap, cancel) | `search_lifecycle.rs:12-21`, `worker_levels.rs:23`, `worker_search.rs:131`, `worker_store.rs:16-34` | `graph.incomplete` only | `NotChecked` or the found result, matched kept | no exit code | read only: only `serve/events.rs:94` uses it, not `talia check` |
| N23 | fairness dependency check above 200,000 states | `liveness/checking.rs:347-351`, `trace/diagnosis.rs:180` | no flag; a note | `Holds` stays; `depends_on` empty | as matched | read only: the check does not decide the verdict, it lists the fairness groups that a `Holds` needs |
| N24 | disk append error in `merge_states` (`worker_store.rs:178-190`, spilled table, direct worker path) after a violation was recorded for a later ID of the same level | the IDs after the failed append have no parent; the report reads `graph.parents[witness]` (`graph_read.rs:34`) | panic "index out of bounds", no report | 101 | found by the concurrency self-model: `tests/self/spill/repro/append_error_witness.sh` (on main). Not a false Holds. Fixed in part B (see above) |
| N25 | disk read error while a trace is read (spilled `states.bin`) | `trace_values.rs:19` `expect`; also the orbit read at `ordered_search.rs:421` | panic, no report | 101 | found by the concurrency self-model: `tests/self/spill/repro/trace_read_error.sh` (on main). Not a false Holds. Fixed in part B (see above) |
| N26 | disk read error in the scan of `always` over the found states | `liveness/checking.rs` `fails` read the error as "holds" | `Open`, then `Deadlock` | 0 if `expect Deadlock` | read only; fixed in part B: `AlwaysFault`, `ToolError` |

### TLC

| # | Stop | Where | Verdict | Exit | Checked by |
| --- | --- | --- | --- | --- | --- |
| T1 | process timeout (`--timeout`) | `process.rs:172` kills the process group; `tlc_output.rs:70` | `Timeout`; a job whose run ended at its first event keeps it (cli.md:239) | 1; 0 if every job was decided | forced: t01, t03 |
| T2 | `--max-millis` | `tlc.rs:301-314`: the time left, or zero | `Timeout` | 1 | forced: t02 |
| T3 | Java heap exhausted | `tlc.rs:349`, `tlc_output.rs:294` | `Timeout` | 1 | forced: fake `oom` |
| T4 | killed by a signal (cgroup OOM killer) | `returncode` is `None`; no branch of `classify_parsed` matches | `ToolError` "TLC exited with no status" | 1 | forced: fake `killed` (complete messages, then SIGKILL) |
| T5 | unknown exit code | `classify_parsed:209` | `ToolError` | 1 | forced: fake `exit99` |
| T6 | unknown message | severity 1 makes `errors` nonempty; `classify_parsed:209` | `ToolError` | 1 | forced: fake `unknown_message` |
| T7 | output with no final messages, or a cut message | `messages()` stops at the first incomplete message; `Holds` needs exit 0, 2193 and 2186 (`tlc_output.rs:81`) | `ToolError` | 1 | forced: fakes `no_finish`, `half`, `nothing` |
| T8 | output not collected before the deadline | `process.rs:183-200` | Err, every later job `unavailable_job` `ToolError` | 1 | read only |
| T9 | Java or the jar missing, bad checksum | `tlc.rs:99-104`, `files.rs:37-76` | `ToolError` | 1 | existing test `missing_java_bad_jar_and_missing_apalache_are_tool_errors` |
| T10 | Ctrl-C, SIGTERM | `process.rs:169`; `tlc.rs:127,273-276` | `ToolError` "interrupted", later jobs `NotChecked` | 130 | existing tests `sigint_kills_tlc_and_apalache...`, `sigterm_kills_tlc_process_group` |
| T11 | dependency check timeout or interrupt | `tlc.rs:222-240` | `Timeout` / `ToolError` | 1 / 130 | read only |
| T12 | dependency check skipped above 200,000 states | `tlc.rs:186-193` | `Holds` with a note | as matched | read only; as N23 |
| T13 | message 2115 under `allow Deadlock` | `tlc_output.rs:97-114` does not read the exit code | `Holds` / `Unreachable` | 0 if matched | forced: fake `killed_2115` (prints 2115, then SIGKILL). See "Doubts" |
| T13b | message 2253 (tautology) | `tlc_output.rs:78`, `tautology_parsed` did not read the exit code | `Holds` | 0 if matched | forced: fake `killed_2253`; fixed with T13 |

### Apalache (bounded and `--inductive`)

| # | Stop | Where | Verdict | Exit | Checked by |
| --- | --- | --- | --- | --- | --- |
| A1 | timeout | `apalache_output.rs:10` | `Timeout` | 1 | existing test `apalache_timeout_is_reported_and_cleans_up` |
| A2 | Java heap or cgroup SIGKILL | `apalache_output.rs:18-28` | `Timeout` "exceeded its memory limit" | 1 | forced: fake `oom` |
| A3 | unknown exit code | `apalache_output.rs:66-87` | `ToolError` | 1 | forced: fake `exit99` |
| A4 | systemd scope cannot start | `apalache_memory.rs:157-170` | Err, `ToolError` | 1 | read only |
| A5 | binary missing | `files.rs:93-107`, `apalache.rs:31-42` | `ToolError` | 1 | existing test |
| A6 | Ctrl-C, SIGTERM | `apalache.rs:88-92,142-149`, `apalache_inductive.rs:110-133` | `ToolError` "interrupted" | 130 | existing test |
| A7 | the length reached | exit 0 (`apalache_output.rs:41`) | `BoundedHolds` / `BoundedUnreachable`, informative | 0 (cli.md:144, 244) | forced: a05, control a06; fake `nothing` (exit 0 with no output) |
| A8 | `--inductive`: a stop in the init run or the step run | `apalache_inductive.rs:98-173`: `InductiveHolds` only when both runs exit 0 | `Timeout` / `ToolError` | 1 | forced: fake `step_wait` (a04) |
| A9 | a temporal job | `apalache.rs:50-76` | `NotChecked` | 1 | read only |

### Native Z3 engine

| # | Stop | Where | Verdict | Exit | Checked by |
| --- | --- | --- | --- | --- | --- |
| Z1 | Z3 `unknown`, reason timeout | `solver.rs:284-289`, `jobs.rs:252` (`is_inconclusive`) | `Timeout` | 1 | forced: fake `timeout` (bounded and `--inductive`) |
| Z2 | Z3 out of memory, or exit 101 | `solver.rs:207,218,317` | `Timeout` | 1 | forced: fake `memory` |
| Z3 | Z3 `unknown`, any other reason | `limit_message` "Z3 returned unknown" | `ToolError` | 1 | forced: fake `other` |
| Z4 | Z3 crash or early exit | `solver.rs:196-229` | `ToolError` "Z3 exited unexpectedly" | 1 | forced: fake `crash`; unit test `unexpected_solver_exit_preserves_status_and_stderr` |
| Z5 | Ctrl-C, SIGTERM | `solver.rs:58-88`, `mod.rs` after each job | `ToolError` "interrupted" | 130 | existing test `sigint_kills_z3_and_emits_a_nonmatching_partial_report` |
| Z6 | the length reached | `jobs.rs:96-104`, `temporal/jobs.rs:109,281` | `BoundedHolds` / `BoundedUnreachable` | 0 (documented) | forced: z06, control z07 |
| Z7 | `--inductive` proved | `jobs.rs:214`: only on `unsat` of the step query | `InductiveHolds` | 0 | `../../` existing symbolic tests; model |
| Z8 | Z3 that never answers | no wall clock in talia; only Z3's `-t:` and `:timeout` | the run waits | none | forced: fake `hang` (z05). See "Doubts" |

### Differential engines

| # | Stop | Where | Verdict | Exit | Checked by |
| --- | --- | --- | --- | --- | --- |
| P1 | `parity`: any TLC or native stop | `check_command.rs:257-334`, `comparison.rs:67-132`: every TLC job and every native job must match and agree | as each engine | 1 (130 on an interrupt) | forced: t13 |
| P2 | `parity-symbolic`: a timeout on either side | `comparison.rs` `compare_symbolic_apalache` | the pair is inconclusive; before the fix it was skipped with the other side's `matched` | 0 only if the other side meets its expect and one other pair compares definitely; before: 0 also when it failed (F2) | forced: p01, control p02; `parity_symbolic_repros_fail`, `parity_symbolic_decision_table` |
| P3 | `parity-symbolic`: no pair compares definitely | `comparison.rs` `definite == 0` | not matched | 1 | model, mutation m23; row `none_definite` |

## Documented passes

These cases give exit 0 after a stop, and the docs state them. Spec `documented`
shows that the strict form of P2 fails on them.

- `--stop-at-first`: the winning job keeps its result (cli.md:139).
- TLC and `--tlc-parity`: a job decided before the timeout (cli.md:149, 239).
- `parity-symbolic`: a pair with a timeout is inconclusive (cli.md:129). Since the
  fix of F2 this holds only when the other side meets its expect.
- A bounded run that reaches its length: `BoundedHolds`, exit 0 (cli.md:144, 244).

## The model

`init` enumerates one stop, the facts and one or two jobs. One step computes the
reports and the exit code. Each function copies the branch order of the code and
names it.

| Rust | Model function |
| --- | --- |
| explore/reporting.rs job_result | job_result |
| explore/result_order.rs mark_stopped_search | native_matched |
| explore/result_order.rs Facts::new (parity) | parity_job, parity_scenario_error |
| explore/checking.rs check_with_limit 191-296 | native_loop_job, native_reports, native_final |
| budget.rs expired, details | flag_at |
| explore/liveness/checking.rs start_decision, check | n_own, liveness_check |
| explore/simulation.rs simulate | simulation_reports |
| trace/tlc.rs check_with_execution_options | tlc_job, tlc_reports |
| trace/tlc_output.rs classify_parsed | tlc_classify |
| trace/apalache.rs, apalache_output.rs classify_apalache | apalache_job |
| trace/apalache_inductive.rs | apalache_inductive_job |
| symbolic/encode/jobs.rs check_job, check_inductive_job; solver.rs | symbolic_job, symbolic_inductive_job, z3_stop |
| trace/report_wire.rs Report::matched | all_matched |
| trace/comparison.rs compare_tlc_native | parity_matched |
| trace/comparison.rs compare_symbolic_apalache | symbolic_matched, definite_pair, unsupported |
| trace/comparison.rs answers_its_expect | side_ok |
| cli/check_command.rs run_check | primary, secondary, tlc_side, native_side, symbolic_side, apalache_side |
| main.rs main | exit_code |

### Facts

| Fact | Values |
| --- | --- |
| engine | Native, NativeParity (`--tlc-parity`), Simulation, Tlc, Apalache, ApalacheInductive, Symbolic, SymbolicInductive, Parity, ParitySymbolic |
| stop | one row of the inventory, or NoStop |
| seen | for `--max-millis`: the first point of `checking.rs` where the flag of the deadline thread is visible |
| deadlock, own | Found (seen before the stop), Missing (exists only in the part that the stop cut off, or deeper than the length), Never |
| kind | Safety (invariant, structural, assert), Reach, Temporal, Tautology, Fairness (`refinement_fairness`: no own fact in the search, `lasso` is its fairness counterexample; native scenarios only) |
| first | the job's fact comes before the deadlock in breadth-first order |
| lasso, cti | a lasso failure of a temporal job; a failed induction step |
| in_step | the stop hits the step run of an inductive check |

### Reductions

- A stop hits every job of the engine that it stops. On `parity` and
  `parity-symbolic` it hits one engine; the other sees each Missing fact as
  Found. A length stop hits both, because the length is shared.
- A run that ends at its first event ends before a TLC timeout or a memory stop.
- The order between jobs, the ranks inside one level and the TLC merge of jobs
  into one run are in `../result_logic/`, not here.
- Constraints, symmetry, views, refinements, step invariants and asserts are not
  modeled apart: an assert and a step invariant take the Safety chain, and the
  stops do not depend on them.

### Properties

| Property | Statement |
| --- | --- |
| p1_no_complete_claim_after_stop | A job that a stop hit (not a tautology) is never Holds, Unreachable or InductiveHolds, on either side. |
| p2_no_exit_zero_after_stop | A stop that hits a job that is not decided gives exit != 0. Decided: native B only by `--stop-at-first` or by a liveness phase that decided the job before its deadline; the others, by the first event before the stop (A); `parity-symbolic`, also by the documented skip. |
| p2_strict_no_exit_zero_after_stop | The same with no documented case. Fails (spec `documented`). |
| p3_stop_hides_no_definite_failure | `parity-symbolic`: a definite result that fails its expect never passes after a stop. Holds with `fix_compare` (spec `main`); fails on `parity_symbolic_bug` (F2, spec `finding_parity_symbolic`). |
| p3_temporal_failure_not_hidden | The same with no stop. Holds with `fix_compare`; fails on `parity_symbolic_temporal_bug` (F2b). |
| p6_parity_symbolic_exit_zero_needs_three | `parity-symbolic`, the decision table: exit 0 needs a definite pair, no disagreement, and no side against its expect (a definite result that is not the expect, or a tool error). Stated from the outcomes, not from `matched`. Holds with `fix_compare`; fails on both bug scenarios. |
| p7_parity_symbolic_three_exit_zero | The converse: a run that meets the three conditions (no interrupt, panic or last-resort exit) exits 0. The fix does not fail more than the table says. |
| p4_interrupt_exits_130 | Ctrl-C or SIGTERM exits 130, on every engine (with the fix of F3). |
| p5_no_stop_exit_zero_means_matched | With no stop, exit 0 means every job matched or is informative. Since the fix of F2b also on `parity-symbolic` (before, it was left out). |
| p9_found_result_kept_after_stop | (2026-11-14) Native: after a stop of the search, a job that is not temporal reports the counterexample or witness, else the deadlock, that the search recorded. |
| p10_kept_deadlock_never_matched, p10_kept_match_after_stop | (2026-11-14) Native: after a stop a kept deadlock is not matched; with no error, a kept counterexample or witness that the job expects is matched unless each job is one (then `fail_stopped_run` fails the run, P2). |
| p11_parity_first_event_kept_after_stop | (2026-11-14; strict since 2026-11-15) `--tlc-parity`: after a budget or an interrupt, a job that is not temporal reports its first event. Before the fix of finding B the strict form failed (spec `finding_parity_budget`, removed). |
| p13_no_stop_report_replaces_a_result | (2026-11-15) Native, stop `LateBudget` (the time budget after a complete search): a job reported before the deadline keeps its complete result; a job after it keeps what the search recorded. |

## Other points from reading and from the runs

- The liveness deadline flag is made at the first poll (`liveness/lifted.rs:146`).
  The first poll after the deadline makes the flag thread and reads `false`, so
  one more step of the phase runs. The first repro of F1 had a cheap second
  state and was not cut for this reason; `scan_cut.tal` now makes every state
  expensive. Not a wrong result alone. It cannot give a false pass: a `false`
  read makes the phase do one more step, never fewer, so the phase ends with a
  complete answer or at a later poll with `Timeout`. It can give a correct pass
  one step after the deadline. Fixed in part B anyway (one line in
  `DeadlineFlag::new`), since it costs nothing.
- (Fixed 2026-11-10: Apalache now reports `Deadlock`; see
  "Deadlock on the bounded engines".) Bounded Apalache reported a reachable
  deadlock as `ToolError` "Found a deadlock" (run p01, first form of
  `ps_hidden.tal`). cli.md:144 says that
  bounded Apalache does not report a deadlock. A doc mismatch, not a stop.
  Which is right: the TLC rule covers TLC only and says nothing on Apalache. The
  only statement of intent is cli.md:144 ("Z3 and bounded Apalache do not report
  a deadlock. A bounded run with a reachable deadlock can report `no violation`
  and exit 0"). Talia passes no deadlock option, so Apalache 0.62.3 checks
  deadlocks by default and stops with the error line "Found a deadlock";
  `apalache_output.rs` has no rule for it and gives `ToolError`. By the docs this is a code fault
  (either turn Apalache's deadlock check off, or read the outcome as `Deadlock`
  and change cli.md:144). The present code is the safer of the two (exit 1, never
  a pass). Not fixed, as asked.
- A Z3 that never answers is bounded only by Z3's own `-t:` (row Z8): talia has
  no wall clock for the symbolic engine.
- TLC message 2115 under `allow Deadlock` gives Holds with any exit code (row
  T13). Real TLC prints 2115 when its search has ended, so this is not a cut;
  only a kill after the message reaches the branch.

## Item: `always { x < 2 } || False` at a stopped state

`tlc_keeps_its_answers_at_stopped_states` (case a3) and
`parity_agrees_on_the_six_forms_at_stopped_states` fail with real TLC. The cause
is the TLA+ text, not the result logic and not the test:

- Entry 1 records TLC Holds for `always { x < 2 } || False`: TLC
  checks a top-level `[]P` at every generated state, a stopped one too, but a
  disjunction goes to the liveness graph, which leaves stopped states out.
- The change of 2026-11-07 ("Emitter rules from the IR scan: simplify, ...")
  added the `K::Or` rule of `src/backend/lower/passes/simplify/rewrite.rs`
  (now about line 183): a disjunct whose truth is `FALSE` is dropped, and a
  single disjunct left stands for the whole. So `[](x < 2) \/ FALSE` is emitted
  as `[](x < 2)`, and TLC checks it at the stopped state: Counterexample. The
  rule is not in the rule list of `simplify.rs`. The test came on 2026-11-06,
  one day before.
- `--tlc-parity` does not normalize, so native under parity says
  Holds and TLC says Counterexample: `parity` disagrees on 1.
- Smallest model: `repros/or_false.tal`. Runs i00-i05 compare the text and the
  results with and without `--disable-opt tla-simplify`.

The rule is owned by the emitter, so this change does not change it. The fix is
there: the `K::Or` rule must not drop a disjunct of a temporal formula (or the
emitter keeps `\/ FALSE` under a temporal operator), or the TLC rule is changed to
follow the new text and native `--tlc-parity` normalizes `|| False` too. It is
not a stop fact (the check is complete; a constraint stops the state by design),
so it is not in the model.

## Item: tool children that outlive talia

TLC and Apalache run through `run_command_configured` (`src/trace/process.rs`).
Each child gets its own process group (`setpgid` before exec), so a Ctrl-C in a
terminal does not reach it directly. Talia polls every 20 ms. On Ctrl-C, SIGTERM,
the memory watch or `--timeout`, it sends SIGKILL to the group and reaps it, and
the temporary directory is removed when its guard drops.

Nothing ends the child when talia itself ends without that loop:

- SIGKILL of talia (a test harness at its limit: `tests/generated/harness.rs:332`
  kills talia with `child.kill()` after `TALIA_GEN_RUN_LIMIT`, and
  `tests/generated/engines.rs` runs `--engine tlc` and `--engine apalache` there;
  `timeout -s KILL`; the kernel OOM killer);
- the last-resort `std::process::exit(1)` of the memory watch (`memory.rs:185`);
- a panic that ends the process while the child runs.

The child is in its own group, Java ignores the closed stdout pipe, and TLC has
no deadline of its own, so the JVM runs on and its states fill the temporary
directory. The temporary directory stays after a SIGKILL in any case.

Fix (Linux): the `pre_exec` of `run_command_configured` also sets
`PR_SET_PDEATHSIG` to SIGKILL, and checks `getppid()` against the pid of talia
taken before the spawn (a talia that died before `prctl` ran). The kernel sends
the signal when the spawning thread ends. That thread waits for the child in the
same function, so the signal comes only when talia dies or the thread unwinds.
The flag stays across exec (the Apalache launcher and `systemd-run --scope` exec
in place). It does not pass to grandchildren: a launcher that forks Java instead
of exec would leave Java. macOS has no such flag; there a SIGKILL of talia still
leaves the child. Z3 (`PipeSolver`, no own group) ends at EOF on its stdin after
its current query, bounded by `-t:`; it is not changed.

Test: `tests/it/cli/stops/tool_tlc.rs` `tlc_child_ends_with_killed_talia`
(Linux, needs the pinned jar): a fake Java writes its pid and execs `sleep 60`;
the test kills talia with SIGKILL and asserts that the pid is gone within 5 s.
Repro on real TLC: `repros/children.sh`.

## Results

All runs on a Linux machine, release build of this worktree (the base build with
the F3 fix; the children runs also before and after the fix of item 3).

### The model

`talia check tests/self/stops/stops.tal --engine native --workers 4`: exit 0,
7 s. All 25 spec/scenario jobs as expected: every `finding_*` and `documented`
spec finds its counterexample, every `controls_*` witness is reachable, and
`main` and `race_no_claim` hold. States (transitions are half): native_one 6,688;
native_two 96,930; parity_native 3,810; parity_native_two 28,314; tlc_one 10,840;
bounded_one 1,882; simulation_one 338; parity_symbolic_two 5,600;
parity_symbolic_temporal 18,144; scan_bug 120; budget_bug 2,424. TLC was not run
on the model.

### Mutations

`run_mutations.sh` on the final model: 24 of 26 caught (specs `main` or
`race_no_claim` fail). Not caught: m07 (the check at `checking.rs:223` removed;
equivalent, line 250 reads the same flag) and m08 (the check at `checking.rs:292`
removed; equivalent under `fix_budget`, it matters only in the race of fault 1). The
failing properties of each caught mutation are in `out/mutations/summary.txt`.
m26 (the old simulation that ignores the interrupt) fails p4 on simulation_one.

### Repros (`repros/run.sh`)

exit / ms / per job `engine:property=actual/matched`.

| Case | Exit | ms | Result |
| --- | --- | --- | --- |
| n01 scan_cut `--timeout 1` | 0 | 15,806 | `small=Deadlock/true` "not checked". **F1 confirmed** |
| n02 scan_cut complete | 1 | 7,166 | `small=Counterexample/false` |
| n03 scan_cut `--tlc-parity --timeout 1` | 0 | 4,532 | `small=Deadlock/true`. **F1 confirmed** |
| n04 same, complete | 1 | 7,495 | `small=Counterexample/false` |
| n05 / n06 liveness cut / complete | 1 / 0 | 2,700 / 10,503 | `Timeout` / `Counterexample/true` |
| n07-n09 timeout direct 1w, 4w, ordered | 1 | ~2,100 | `far=Timeout`, `early=Counterexample/false` "search stopped" |
| n10 timeout `--tlc-parity` | 1 | 2,051 | `early=Counterexample/true`, `far=Timeout` |
| n11 / n12 `--property early`, default / parity | 1 / 0 | ~2,060 | parity exit 0 is documented (cli.md:239) |
| n13 / n14 `--max-states` / `--max-millis` | 1 | 149 / 1,535 | all `NotChecked/null` "budget exhausted" (before the stop rule of 2026-11-14; since: see "The stop models") |
| n15-n17 memory limit, spill root, spill write | 1 | <600 | all `ToolError` "memory limit" (n15 before the stop rule of 2026-11-14) |
| n18 `--stop-at-first` | 1 | 40 | `early=Counterexample/true`, others `NotChecked` |
| n19 SIGTERM native | 130 | 2,056 | all `ToolError` "interrupted" (before the stop rule of 2026-11-14) |
| n20 simulation timeout | 1 | 1,020 | `Timeout` |
| n21 / n23 simulation SIGTERM (after the fix) | 130 | 1,019 / 1,011 | `ToolError` "interrupted". Before: exit 1 / exit 0 after 5.3 s (a run before the fix, not in the repository). **F3 confirmed, fixed** |
| n22 runtime error | 1 | 24 | `ToolError`, `small=Counterexample/false` "search stopped" |
| t01 / t02 TLC `--timeout 10` / `--max-millis 6000` | 1 | 12,115 / 6,119 | `far=Timeout`, `early=Counterexample/true` |
| t03 TLC `--property early` | 0 | 1,520 | decided before the stop |
| t_fake oom / killed / no_finish / half / exit99 / unknown_message / nothing | 1 | <150 | `Timeout` (oom), `ToolError` (others) |
| t_fake_killed_2115 | 1 | 81 | `<structural>=Holds/true` after SIGKILL (T13; exit 1 only from `early`/`far`) |
| t13 parity timeout | 1 | 22,533 | both sides `far=Timeout` |
| a_fake oom / exit99 | 1 | <110 | `Timeout` / `ToolError` |
| a_fake_nothing, a05 | 0 | 57 / 5,505 | `BoundedHolds` (A7, documented) |
| a04 inductive step timeout | 1 | 5,061 | `Timeout` |
| a06 length past the violation | 1 | 11,741 | `Counterexample/false` |
| z_/zi_ fake other, crash / timeout, memory | 1 | <30 | `ToolError` / `Timeout`, for `--length` and `--inductive` |
| z05 Z3 that never answers, `timeout 30` around talia | 124 | 30,007 | killed from outside; Z8: no wall clock in talia |
| z06 / z07 | 0 / 1 | 98 / 139 | `BoundedHolds` / `Counterexample/false` |
| p01 parity-symbolic, Apalache timeout | 0 | 65,679 | `symbolic:zzbadzz=Counterexample/false`, `apalache:zzbadzz=Timeout`. **F2 confirmed** |
| p02 symbolic alone | 1 | 355 | same failure |
| p03 parity-symbolic, temporal | 0 | 4,856 | `symbolic:reaches_nine=Counterexample/false`, Apalache `NotChecked`. **F2b confirmed** |
| p04 symbolic alone | 1 | 213 | same failure |
| i00 TLA+ text | - | - | `def_a3 == ([](v_x < 2))` |
| i01 / i02 TLC, default / `--disable-opt tla-simplify` | 1 / 0 | 3,201 / 1,726 | `a3=Counterexample` / `a3=Holds` |
| i03 / i04 parity, same | 1 / 0 | 3,545 / 1,837 | TLC as above, native `Holds` |
| i05 native `--tlc-parity` | 0 | 21 | `a3=Holds` "stopped states not checked" |

The first form of `ps_hidden.tal` (no `stay` action) gave Apalache `ToolError`
"Found a deadlock" (see "Other points"); p01 above is the fixed form.

### Children (`repros/children.sh`, real TLC on `wide.tal`, 2 workers)

Stop after about 8 s; 3 s later, list every process with the case's `TMPDIR`.

Before the fix of item 3:

| Case | Exit | ms | Processes left | Temporary directory |
| --- | --- | --- | --- | --- |
| c01 SIGTERM | 130 | 8,159 | none | empty |
| c02 SIGINT | 130 | 8,125 | none | empty |
| c03 `--timeout 8` | 1 | 11,423 | none | empty |
| c04 SIGKILL | 137 | 8,023 | the TLC JVM (`tools/jdk/bin/java -Xss256m ...`) | 1 entry, 29 MB |

After the fix (same cases): c01 130 / 8,167 ms, c02 130 / 8,211 ms, no process
left, temporary directory empty. c04 SIGKILL: exit 137, 8,017 ms, **no process
left**; the temporary directory stays (2 entries, 70 MB), as it must after a
SIGKILL.

### Part B (release build with the part B fixes, a Linux machine)

| Case | Before | After |
| --- | --- | --- |
| `scan_cut_many.tal --timeout 1`, default | exit 0, `small=Deadlock/true`, 1,038 ms | exit 1, `small=Timeout` "native liveness checking timed out", 10 of 10 runs, 1,019-1,054 ms |
| same, `--tlc-parity` | exit 0, `small=Deadlock/true`, 1,056 ms | exit 1, `small=Timeout`, 10 of 10 runs |
| n01 / n03 (`scan_cut.tal`, `--timeout 1`) | exit 0 `Deadlock`, 15,806 / 4,532 ms | exit 1 `Timeout`, 2,592 / 2,498 ms |
| n02 / n04 (complete) | exit 1 `Counterexample` | the same |
| t_fake_killed_2115 | `<structural>=Holds/true` | all `ToolError` |
| `append_error_witness.sh` | panic at `graph_read.rs:34`, exit 101 | exit 1; `never_last=ToolError` "cannot read the trace to state 14000: state 14000 has no stored row; the state table stopped at an error: ... cannot append native spilled state: File too large (os error 27)"; types `ToolError` with the same disk error |
| `trace_read_error.sh` | panic at `trace_values.rs:19`, exit 101 | exit 1; `never_last=ToolError` "cannot read the trace to state 12000: ... cannot read native spilled state 0: failed to fill whole buffer" |

Message form since 2026-11-10 (a decision; text from the unit test
`a_state_without_a_row_has_no_trace_and_no_rank`, the two repros above were not run
again): the error keeps what was found, then the read error, for example
"a Counterexample of never_last was found at state 14000, and its trace cannot be
read: state 14000 has no stored row; the state table stopped at an error: ...".

Real TLC 2.19 (pinned jar), `repros/t13_exit.sh`: message 2115
(`tests/fixtures/parity/p10-empty-dependent-step.tal`) comes with exit 75; message
2253 (`result_logic/repros/tautology_deadlock.tal`) with exit 77. A model with no
successor from init and a plain `require` gives exit 0 and message 2193, not 2115.

Tests (debug, a Linux machine): `cli::stops` 8 of 8 passed (20.8 s);
`explore::trace_values::missing_row_tests` passed;
`scan_cut_by_the_deadline_is_timeout` passed 10 of 10 separate runs.
`cargo fmt --check`, `cargo check --tests` (no warning) and
`scripts/ci/check_file_sizes.sh` pass.

### The symbolic parity fix (2026-11-10): F2, F2b and the Apalache Deadlock

Debug build of this worktree, a cloud machine, 2 cores, `TALIA_REQUIRE_TOOLS=1`.

- `cargo fmt --check`, `cargo check --tests` (no warning), `scripts/ci/check_file_sizes.sh`: pass.
- Unit tests `trace::tests::comparison` (4) and `trace::tests::reports::human_` (11): 15 of 15 pass.
- `cli::stops::tool_apalache` (real Z3 and Apalache): `parity_symbolic_repros_fail` passes
  (`ps_hidden.tal`: exit 1, definite 2, inconclusive 2; `ps_temporal.tal`: exit 1, definite 2);
  `table::parity_symbolic_decision_table` passes, 13 rows (mm_agree 0, ff_agree 1, mt 0, ft 1, tf 1,
  tt 0, et 1, te 1, me 1, fu 1, eu 1, tu 0, none_definite 1). `parity_symbolic_apalache_deadlock`:
  md_expected exit 0 and md_unexpected exit 1 as predicted; the third row, first run as F against D,
  gave Apalache Counterexample (X4) and was changed to the measured `first_event` row; the changed
  row has not run again.
- Existing tests: `apalache::apalache::tool_apalache` (21), `both_symbolic_run_reports_both_budgeted_engine_slots`,
  `apalache_stops_never_pass`, `z3_stops_never_pass`, `z3_reports_no_deadlock_and_native_does`,
  `native::native_parity` (3): 26 pass, 2 failed before the `State 0:` rule
  (`live_choice_domains_and_partial_operations`, `live_declared_ranges_are_type_invariant_predicates`);
  both pass after it, with the expectation of `empty_choice` changed from ToolError to Deadlock (X5).
- The model (release binary of the base; the model does not depend on the change): exit 0 in 7 s,
  every spec as expected.
- Mutations: 26 of 28 caught; m07 and m08 not caught (equivalent, as before). m23, m27 and m28 are
  caught by P2, P3, P5 and P6 on the two parity-symbolic scenarios.

### Job leftover (2026-11-11): the result rules of the day

The model read the rules before 2026-11-11. Now it follows the code:

- Bounded miss (`report_types.rs:bounded_miss`). A bounded engine
  that did not find the counterexample, witness or deadlock that a job expects fails
  the job; Z3 checks no deadlock, so its BoundedHolds against `expect Deadlock` fails
  at any length. `informative` takes the expect; new property P8
  (`p8_bounded_miss_fails`) and control `c_z3_expect_deadlock_fails`.
- Option B (`result_order.rs:mark_stopped_search`, `fail_unshown_error`). After a
  run-time error, a native job whose own counterexample or witness, or a tautology,
  meets its expect stays matched while another job shows the error; the run still
  fails. In `native_reports`; control `c_error_keeps_match` (spec
  `controls_native_two`).
- `--tlc-parity` (`result_order.rs:Facts::new`). The error goes to
  each job whose first event does not come before it, not to every job of the
  scenario (`parity_error_first`).

Debug build of this change: `talia check tests/self/stops/stops.tal --engine native
--workers 4`: exit 0, 96 s, every spec as expected.
Mutations changed or added by this change, each caught: m21 (P2), m28 (P3, P6), m29
`fail_unshown_error` gone (P2 on native_one and native_two), m30 the bounded miss gone (P8).
The other 26 did not run again.

### The stop models (2026-11-14): the stop rule of 2026-11-14

The merge of the stop rule ("A found safety counterexample is final. Each stop reports
it with its trace, as --timeout does today.") changed the native rule. The model now follows
the code (release binary of the change):

- `job_result`: after a timeout, a budget seen right after the search, Ctrl-C, SIGTERM or the
  memory watch (`n_search_stop`), a job keeps the counterexample, witness or deadlock that the
  search recorded (`after_stop`); its kind test names only temporal jobs (Temporal,
  Tautology), so a `Fairness` job keeps a recorded deadlock (finding A). Any other job gets
  the result of the stop (`undecided`): Timeout, NotChecked or ToolError ("interrupted" for a
  signal, "memory limit" for the watch). Before: a budget gave NotChecked and an interrupt
  ToolError to every job.
- `native_matched`: after a stop `matched` stays only for a kept counterexample or witness
  that the job expects (`kept_match`; before, a timeout cleared it). A kept deadlock is never
  matched.
- `native_reports`: `fail_stopped_run` (each job matched and a stop came: each kept job loses
  `matched`); the budget report of the last job goes only to a job that no stop kept.
- `native_late_job`: a budget seen after a job's report (only in the race scenario of fault 1
  `budget_bug`; with the fix the budget is seen right after the search) keeps a
  counterexample, witness or deadlock of a job that is not temporal.
- `parity_job`, `parity_reports`: under `--tlc-parity` a budget or an interrupt keeps the
  first event of a job that is not temporal; when no job is NotChecked after a budget stop,
  the last job gets the budget report (finding B). NativeParity now has the stop
  StateBudget (the CLI allows `--tlc-parity` with a budget; the model left it out).
- `run_exit`: Ctrl-C and SIGTERM exit 130 from the signal flag (`check_command.rs:486`,
  `trace::interrupted_by_signal`), also when each job kept a result.
- Kind `Fairness` (`refinement_fairness`) in native_one, native_two and parity_native.
  native_two also has Interrupt and MemoryStop; parity_native_two has StateBudget and
  MemoryStop.

A deadline that passes after a complete search, while the jobs are reported, is the stop
`LateBudget` since 2026-11-15: with `fix_budget` the row `TimeBudget` sees
the flag right after the search, so it never had such a deadline. See "Fix of 2026-11-15".

New properties (spec `main`): P9 `p9_found_result_kept_after_stop`, P10
`p10_kept_deadlock_never_matched` and `p10_kept_match_after_stop`, P11
`p11_parity_first_event_kept_after_stop`, P12 `p12_simulation_interrupt_has_no_result`. P9
and P10 read the stop from the facts (`stopped_search`), not from the model's functions.
Spec `finding_parity_budget`: `p11_parity_strict_first_event_kept_after_stop` fails (finding
B). Controls: `c_native_budget_keeps_counterexample` (spec `controls_native_two`: with one
job, `fail_stopped_run` always clears the kept match), `c_native_interrupt_keeps_deadlock_and_exits_130`,
`c_native_stopped_run_fails_with_each_job_kept`, `c_fairness_keeps_deadlock_after_budget`
(spec `controls_native`), `c_parity_budget_replaces_last_job`, `c_parity_memory_stop_passes`
(spec `controls_parity_native`).

The model: `talia check tests/self/stops/stops.tal --engine native --workers 6`: exit 0, 195 of
195 jobs as expected, 8 s. States: native_one 7,020; native_two 131,286; parity_native 4,426;
parity_native_two 47,430; the other scenarios as before.

Mutations (every one run, specs `main` and `race_no_claim`): 37 of 38 caught. m08 is not
caught (equivalent under the fix of fault 1). Changed patterns: m01 (native reads no interrupt:
P1, P2), m02 (P1), m03 (now: a timeout keeps the match of a kept deadlock: P10), m04 (P2),
m05 (P1), m07 (the budget read right after the search gone: P10), m08, m25 (P2, P10). New:
m31 (the budget replaces each result, the older stop rule: P9), m32 (an interrupt replaces
each result: P9), m33 (a stop clears the match: P10), m34 (a kept deadlock matched: P10), m35
(exit 130 needs a job with the reason "interrupted": P4), m36 (`fail_stopped_run` gone: P2),
m37 (the old `--tlc-parity` rule: P11), m38 (the written limit (2): a fairness job keeps no
deadlock: P9). m26 (the old simulation) is now caught by P12: P4 no longer catches it,
because the exit 130 also comes from the signal flag.

Repros on the release binary of the change (`repros/run.sh`, `STOPS_LOCKS` set to the run
folder; exit, per job actual/matched/reason; the milliseconds are not timing numbers):

| Case | Exit | Result |
| --- | --- | --- |
| n13 `--max-states 10000` | 1 | `early` Counterexample/true "search stopped"; `<structural>`, `far` NotChecked/null "budget exhausted" |
| n14 `--max-millis 1500` | 1 | the same |
| n15 `--memory-limit 40` | 1 | `early` Counterexample/true "search stopped"; the others ToolError "memory limit" |
| n19 SIGTERM after 2 s | 130 | `early` Counterexample/true "search stopped"; the others ToolError "interrupted" |
| n24 `--property early --max-states 10000` | 1 | `early` Counterexample/false "search stopped" (`fail_stopped_run`) |
| n25 the same with `--tlc-parity` | 1 | `early` NotChecked/null "budget exhausted": FINDING B (after the fix of 2026-11-15: exit 0, `early` Counterexample/true "search stopped") |
| n26 `--property early --memory-limit 64 --tlc-parity` | 0 | `early` Counterexample/true, no note: POINT C |
| n27 `fairness_deadlock.tal --max-states 2000` | 1 | `<structural>`, `a`, `a.fairness` Deadlock/false "search stopped: no failure found"; `grows` NotChecked/null: FINDING A |

Tests (release, `--profile full`, bare metal): `cli::stops` 25 (5 + leftovers 5 + tool_tlc 6 +
tool_apalache 5 + tool_z3 4), `cli::result_logic` 28 (with tool_tlc 8), `cli::stop_verdict` 10,
`check::budget_bound` 18, `cli::color` 5: 86 passed. `native_stops_never_pass` now asserts the
kept, matched `early` after `--timeout` and `--max-states`, the `fail_stopped_run` case
(`--property early`) and `--tlc-parity` with `--max-states`.

## Fix of 2026-11-15: the budget report never replaces a result

`checking.rs:359-371` gives the budget report (`incomplete`) to one job when the budget ran out
and no job has it. Before, it took the last job that no stop had marked
(`!search_stopped()`). That job could have a result: under `--tlc-parity` a kept first event
(finding B: no job has the mark there), and on the default path a complete result of an earlier
graph or of a job reported before a `--max-millis` deadline. Now it takes only the last job
with no result (`result_order.rs:takes_budget_report`: NotChecked or NotRun). When each job has a
result no job carries `incomplete`, and the note of each kept job names the stop, as on the default
path before. Under `--tlc-parity` a job that a budget kept now has the same note
(`mark_parity_budget`) and keeps `matched`: its first event decides it, as on TLC. An interrupt or
the memory watch under `--tlc-parity` adds no note (point C, an open question).

Model changes: stop `LateBudget` (native: the time budget after a complete search, seen at
AtJob0, AtJob1 or AtEnd) in native_one and native_two; `takes_budget_report` in `native_reports`;
`parity_reports` with no replacement; `hits_at` in P1 and P2 (a job reported before a late
deadline is not hit by it: its result is complete); P11 is strict (the spec
`finding_parity_budget` is removed); new P13 `p13_no_stop_report_replaces_a_result`; controls
`c_parity_budget_keeps_each_first_event`, `c_parity_budget_passes` (spec
`controls_parity_native`), `c_late_budget_after_a_complete_report` (`controls_native_two`),
`c_late_budget_at_end_passes` (`controls_native`). New mutations: m39 (the older filter:
caught by P13), m40 (the parity replacement: caught by P11).

Run (release binary of the change, bare metal, native, 6 workers): exit 0, 203 of
203 jobs as expected, 8 s. Mutations, every one run, specs `main` and `race_no_claim`: 39 of 40
caught; m08 not caught (equivalent, as before); m38 is now also caught by P13.
Repros n24, n25, n26: see the table above.
