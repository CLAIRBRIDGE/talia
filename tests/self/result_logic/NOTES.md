# TALIA result logic model

Models include `result.tal`, `parity_summary.tal` and `ordered_batch.tal`.
`mutations.py` generates their mutations. The `repros/` directory contains
cases for the real binary. The rank model ends at one graph. For reason text, trace availability
and the proof of completion when a stop cuts only liveness, see
`../stops/report_paths.tal`.

## Rules (2026-11-19)

- A published failure of an outer `always` with a state-only body has the
  safety verdict after a stop. A mixed temporal conjunction does not get
  that rule. `always_stop.rs:28–45,74–84,87–134` and
  `stopped_reporting.rs:19–35`. The `stopped_always`
  scenario assumes a readable published failure. It does not cover a race
  inside its publication.
- A configured memory refusal cuts only the worker search. The local stop
  retains recorded results and does not set exit 130. `seen_error.rs:47–61`. The configured-memory scenario excludes `--tlc-parity`, which
  uses the ordered search, not the worker search (`search.rs:75–97`).
- TLC retries an unread state clause after message 2253 (`tlc.rs:170–200`,
  `tlc_guard.rs:16–52`). The `guarded_always` scenario tests a
  satisfying and a failing clause. `no_guard` retains the historical error for
  an unusable retry, such as a second 2253 (`tlc.rs:235–247`). The model does
  not enumerate guard setup or tool failures.

## The original m15 and the parity summary

`m15_parity_skips_compare` removes only `left[i] == right[i]` from the
exit-code projection. For one job, a passing TLC outcome equals its expect
and a passing native outcome equals the same expect. Equality follows
without the removed test. If either report fails its expect, the exit result
already fails. The original mutation was rerun and remains equivalent.

The corresponding exit check in Rust is also redundant on paired, supported
jobs. The CLI gives both engines the same compiled jobs (`check_command.rs:268–275,
300–320`). If TLC refuses, the branch with the equality test does not run.
Rust separately lists outcome disagreements in `comparison.engines_disagree`
(`comparison.rs:101–110,137–157`). State counts and trace lengths can also
produce disagreements. Removing the redundant exit check does not remove any
of those comparisons.

`parity_summary.tal` models the actual disagreement list. Its companion
`m52_parity_omits_outcome_disagreements` fails the list invariant and loses the
outcome-mismatch witness. On the sealed binary, `--engine parity`
on `tests/self/view/merge_count.tal` lists `never_three` in `with_cap`: TLC
reports Holds, native reports ToolError for a proved-unsafe view, and both
report three states and no trace. This pair differs only in outcome for the
comparison; the run already exits 1.

`ordered_batch.tal` models the ordered-route batch/publication handoff
(`expansion_batch.rs`, `search_level.rs`, `ordered_publish.rs`) into
`reporting.rs` / `result_order.rs`: sequential stop on an earlier error,
retaining a runtime error alongside a concurrent clock stop, keeping
`--max-states` cuts ahead of later errors, and recording deadlock before a
failed `assert` under `--stop-at-first`. With an earlier error and a concurrent
timeout, `--tlc-parity` reports `ToolError` and the native default can report
`Timeout`. An expired `--max-millis` budget can leave the job `NotChecked`
in either mode.

Run `just test-unit report_models` to check the original models and mutations.
`m53_ordered_timeout_drops_earlier_error` and
`m55_ordered_stop_at_first_assert_beats_deadlock` each violate an invariant
and lose a reach witness. `m54_ordered_one_worker_continues_after_error`
violates `one_worker_error_is_not_masked_by_later_timeout`.

The tables below retain the results and findings from earlier revisions.

The model states how `talia check` turns search facts and `expect` clauses into
the result of each job and the exit code, on native, on native with `--tlc-parity`,
on TLC and on `--engine parity`. This is logic, not concurrency, so `init`
enumerates the facts, and the single action `run_check` computes each result. Each
engine step is one pure function with the branch order of the code. The parallel
search is in `../parallel_search/`.

Since 2026-11-05 the default keeps option B (it goes on after a
deadlock). `--tlc-parity` is option A (the first event in search order decides each
job). `--engine parity` runs TLC and native with native under A. A stopped run
never passes under B.

## Modeled Rust functions

| Rust file | Function | Model function |
| --- | --- | --- |
| src/plan/jobs.rs | Planner::jobs | planner_jobs |
| src/check/specifications.rs | valid_outcome | allowed_outcomes |
| src/explore/search_level.rs | candidates | first_finding, native_end, native_deadlock_found, native_error_found, native_fact_found |
| src/explore/ordered_search.rs | the step property stop in the level loop | first_finding |
| src/explore/search_lifecycle.rs | stop_job | stopped_job |
| src/explore/search_lifecycle.rs | check_stop | native_stop_reached |
| src/explore/reporting.rs | job_result | report_job, result_chain, parity_job |
| src/explore/result_order.rs | Facts::new, own_rank, types_rank | native_own, parity_own, parity_types, parity_deadlock, parity_scenario_error, parity_job |
| src/explore/result_order.rs | mark_stopped_search | native_stopped, native_job_matched |
| src/explore/result_order.rs | Stop::of, after_stop, undecided (2026-11-14) | noted_stop, native_cut, after_stop, undecided, search_job |
| src/explore/result_order.rs | after_late_stop; checking.rs, the late stop | native_late, after_late_stop, report_job, parity_report |
| src/explore/result_order.rs | mark_stop, fail_stopped_run | kept_match, native_matches |
| src/explore/checking.rs | the budget report of the last job after the loop | parity_results |
| src/explore/liveness/checking.rs | start_decision | decided_at_start, has_always, native_always_found |
| src/explore/result_order.rs | start_decision (which stop pays for the scan of `always`) | native_scans_found_states |
| src/explore/liveness/checking.rs | holds_at_2253 (`explore::holds_at_message_2253`) | holds_at_2253 |
| src/trace/shared_tlc.rs | run, the 2253 branch | shared_2253, ends_at_2253 |
| src/trace/tlc.rs | check_with_execution_options, `TLC_UNCHECKED_ALWAYS` | classify_parsed, the 2253 branch |
| src/cli/args.rs | CheckArgs::check_tlc_parity | tlc_parity_possible |
| src/trace/shared_tlc.rs | located_runtime_error and the `failures` map in run | tlc_scenario_error, tlc_keeps_own |
| src/explore/graph_read.rs | allows_deadlock | the `allow` fact |
| src/explore/checking.rs | check_with_limit | report_job, first two branches |
| src/explore/check_budget.rs | stopped | report_job, first branch |
| src/explore/liveness/checking.rs | check | liveness_check |
| src/trace/tlc.rs | check_with_execution_options | classify_parsed, the interrupt branch |
| src/trace/tlc_output.rs | classify_parsed | classify_parsed |
| src/trace/tlc_output.rs | tautology_parsed | classify_parsed, the Tautology branch |
| src/trace/report_jobs.rs | interrupted_jobs | classify_parsed, the interrupt branch |
| src/trace/report_wire.rs | Report::matched | native_report_matched, tlc_report_matched |
| src/trace/comparison.rs | compare_tlc_native | compare_tlc_native |
| src/cli/check_command.rs | run_check | run_check |
| src/main.rs | main, the Check arm | exit_code |

## Facts

A fact has a rank, or `never`. The rank is the place of the fact in breadth-first
order. It is not the depth. The repros `order_deadlock_first.tal` and
`order_failure_first.tal` have the same depths and differ in TLC's result.

| Fact | Values |
| --- | --- |
| allow | `allow Deadlock` or not |
| stop_at_first | `--stop-at-first` or not |
| stop | NoStop, TimedOut, Interrupted (Ctrl-C, SIGTERM), BudgetStop (`--max-states`, `--max-millis`), LimitStop (`ExploreLimit`, not a CLI option) |
| stop_rank | the rank of a TimedOut, a LimitStop, an Interrupted or a BudgetStop. An Interrupted or a BudgetStop that the search does not reach (an error or `--stop-at-first` ends it first), or with the rank `never`, comes after the search, while its jobs are reported (the late stop) |
| selected | `--property` selects the jobs: no structural job is checked or counted. Only with no `--stop-at-first` and no failure of types (`selected_choices`) |
| deadlock | the rank of the first deadlock |
| structural | the rank of the first `structural` result that is false |
| failure | the rank of the first runtime error, such as a range failure |
| kind of job | Invariant, StepInvariant, Temporal, TemporalAlways, AlwaysTautology, Tautology, Reach, Assert, Refinement; the planner adds Structural. A Tautology is a temporal job whose own formula is always true. An AlwaysTautology has a state-level `always` clause, and the rest of it is always true (`repros/tautology_inside_always.tal`) |
| expected | each outcome that `valid_outcome` accepts for the kind; Holds only for Refinement |
| rank of job | its violation or witness; for Temporal, 0 is a state-level failure in the initial state, and 1 is a lasso; for TemporalAlways (a property with a state-level `always` clause, alone or next to other clauses) and for AlwaysTautology, the failing state |

## Reductions

- One action computes all results. Each function has no state and depends only on
  the facts, so more steps add no behaviors.
- Native and TLC share one rank order. This is sound for the comparison, because
  the comparison uses only runs with no stop, where the native order has no effect
  on the result. Every order of the ranks is in the enumeration, so each order that
  TLC can choose, with one worker or several, is covered.
- One deadlock fact. Only the first deadlock has an effect (`graph.deadlock` keeps
  the first one, and TLC stops at the first one).
- One job in `full` and `deep_order`, two in `two_properties`, plus the structural
  job. Jobs share only the facts, the structural expectation, the stopped job and
  the scenario error, so two jobs show each interaction. A run of one property with
  `--property` has one job and no structural job. The per-job properties in P2 cover
  it, and the repro `error_after_violation.tal --property small` shows the scenario
  error with no structural job. The model does not plan that run.
- The rank is the rank of `graph_read::check_rank`: the state being expanded. The
  model does not hold levels, so it cannot state the two limits of A in
  `result_order.rs` (order within a level, an event from an earlier state of the
  level of a stop) or the early stop of `search_lifecycle::parity_decided`. These
  come from reading the code and from the repros.
- An interrupt stops all TLC jobs from the first job on. An interrupt at a later TLC
  job leaves the earlier results, and the run still exits 130.
- A late stop (Interrupted or BudgetStop after the search) reaches every job of the
  search. In the code it reaches only the jobs reported after it (`checking.rs`, `late`
  is read after each job): a job reported before it keeps its result with no note.
  The run still fails: exit 130 for a signal; for the budget, `fail_stopped_run` or the
  budget report of the last job. The race is not modeled (see "Rules of 2026-11-14").
- The memory watch gives the results of Interrupted with another cause text and exit 1
  (not 130). It is in `../stops/` (MemoryStop), not here.
- Within one rank, native uses the order of `search_level.rs:candidates`:
  structural, properties, timeout, successors. An error in the same rank counts as
  found, because `report_job` tests the error before the facts.

## Bounds

| Scenario | Ranks | Stops | Kinds | Jobs | Initial states |
| --- | --- | --- | --- | --- | --- |
| full | 0, 1, never | all five; Interrupted and BudgetStop at 0, 1 or after the search | all nine | 1; `selected` or not | 43,560 |
| deep_order | 0, 1, 2, never | NoStop, TimedOut | Invariant, Reach | 1 | 5,120 |
| two_properties | 0, 1, never | NoStop, TimedOut | Invariant, Temporal | 2 | 11,664 |
| tautology_jobs | 0, 1, never; the error at 1, 2 or never | NoStop, TimedOut | TemporalAlways, AlwaysTautology, Tautology | 2 | 23,814 |

`tautology_jobs` has no `--stop-at-first` and no failure of types. Its error rank 2 is one
rank after the last search rank, so an `always` can fail in a state before the error.

## Left out

- `refinement_fairness` jobs. They run the same chain as the other jobs, and the
  early timeout branch does not name them. Not modeled here; `../stops/` has them (kind
  `Fairness`, finding A of 2026-11-14).
- The fairness dependency check of TLC (`assumption_dependencies`). It can change
  only a `Holds` to `Timeout` or `ToolError`, and neither can match.
- State counts and trace lengths in `compare_tlc_native`, and the 32-bit integer
  range rule (`tlc_cannot_check`). `--engine parity` can only exit 1 more often for
  these.
- Symbolic and Apalache engines, `BoundedHolds`, `informative`. Z3 has the rule of P9 too
  (`src/symbolic/encode/temporal/jobs.rs`: on a reachable step error it asks the `always`
  bodies at each state up to the depth of the error). The model has no Z3 engine. The test
  `tlc_gives_each_temporal_job_its_own_result_beside_a_tautology` runs
  `tautology_always_error.tal` on native, TLC and Z3.
- A job that holds at message 2253 on TLC and that native does not decide before the search
  (`temporal sure { eventually { True } }`: `holds_at_2253` is true, and the negation is not
  folded to false). The model has one kind `Tautology` for both engines. Two probes on the
  real binary (2026-11-12, 3 states each) show no difference: beside a deadlock `sure` is
  Deadlock on native, `--tlc-parity`, TLC and `--engine parity`; beside a division error it
  is ToolError on each of them and on Z3. Not probed: beside a timeout.
- The order inside the level of an error. The model says that native finds a failing state
  at the rank of the error (`job.rank <= native_end`), as for every other fact. When the
  failing state is a successor of the state whose expansion has the error, native has not
  stored it, and each engine reports the error (probe of 2026-11-12, 2 states: `early` is
  ToolError on native with 1 and 8 workers, `--tlc-parity`, TLC, Z3 and `--engine parity`).
  P9 is stated for a failing state strictly before the error.
- The periodic liveness check of TLC. A long TLC run can find a lasso before it
  reaches a deadlock, and the model says Deadlock. Reasoned from TLC, not tested.
- TLC memory exhaustion: `run_tlc_job` makes it a timeout, which the model has.
- Message 2115 with `allow Deadlock` when no initial state has a successor. On an
  invariant or a `reach` the result is the same as a complete search. On a temporal
  job TLC does not report it: the repro `tlc_temporal_terminal_init.tal` gives
  `Counterexample` on both engines.
- The text report and the hint of `result_order.rs:mark_deadlock_knowledge`. They do
  not change `actual` or the exit code, so they are outside this model. Tests in
  `tests/it/cli/result_logic.rs` cover them.
- `--simulate`, `--fingerprint`, symmetry and constraints. `--tlc-parity` refuses
  `--simulate` and `--stop-at-first`.
- A budget with `--tlc-parity`: `check_budget::stopped` replaces the report first,
  so the first event does not decide. The model has this branch for
  `parity_job`, and no TLC form of it.

## Results

The run of 2026-11-14 (the stop rule) is in "Rules of 2026-11-14". The model of 2026-11-12 (the scan of `always` and message 2253) ran on native with 4 workers only (debug build,
exit 0 in 107 s). It did not run on TLC or with `--engine parity`. The model before it
(19,152 initial states in `full`, no `tautology_jobs`) ran on native with 1 and 8 workers,
on TLC with 8 workers, and with `--engine parity`, and all counts and results agreed.

| Spec, scenario | Initial states | States | Native transitions | Native (4 workers) |
| --- | --- | --- | --- | --- |
| main, full | 22,176 | 44,352 | 22,176 | as expected |
| main, deep_order | 5,120 | 10,240 | 5,120 | as expected |
| main, two_properties | 11,664 | 23,328 | 11,664 | as expected |
| main, tautology_jobs | 23,814 | 47,628 | 23,814 | as expected |
| findings, full | 22,176 | 44,352 | 22,176 | as expected |
| findings_two, two_properties | 11,664 | 23,328 | 11,664 | as expected |
| findings_tautology, tautology_jobs | 23,814 | 47,628 | 23,814 | as expected |

| Property | Result |
| --- | --- |
| p1_native_exit, p1_parity_exit, p1_tlc_exit, p1_engine_parity_exit, p1_interrupt_exit | hold |
| p2_native_no_false_holds, p2_tlc_no_false_holds, p2_parity_no_false_holds | hold |
| p2_native_match_is_exact, p2_native_witness_match_is_exact | hold |
| p3_no_result_never_exits_zero, p3_stopped_search_claims_nothing | hold |
| p3_tlc_stop_claims_nothing, p3_parity_stop_claims_nothing (new, m18) | hold |
| p3_stopped_run_never_exits_zero, p3_timeout_never_exits_zero | hold |
| p4_allow_means_no_change | holds |
| p5_expect_deadlock_exits_zero | reachable |
| p5_native_exact, p5_tlc_exact, p5_parity_exact, p5_blockers | hold |
| p6_only_known_classes (`class_deadlock_first` reads the ranks, m16) | holds |
| p6_only_v1_143 | FAILS: finding 5 |
| p7_parity_equals_tlc, p7_parity_equals_tlc_on_timeout (each with the class `class_tlc_cannot_check`), p7_engine_parity_passes_if_each_engine_passes | hold |
| p7_strict_parity_equals_tlc (no class) | FAILS: finding 9 |
| p8_native_pass_means_tlc_pass | holds, with the two exceptions below |
| p9_native_always_before_error, p9_always_before_error_on_each_engine (new, m37) | hold |
| p10_tlc_job_keeps_its_result_beside_a_tautology (new, m38), p10_tlc_2253_holds_only_its_own_formula (new, m39) | hold |

The spec `findings` expects the two failures, so a clean run of the model exits 0.
The `c_` reach properties show that each case occurs.

P7 on a timeout: TLC reports `Timeout` when the timeout is first, and P7 leaves out
an error in the rank of the timeout, because the order of those two depends on
timing.

The exceptions of P8, when native exits 0 and TLC does not:

| Class | Control | Repro | Native | TLC |
| --- | --- | --- | --- | --- |
| class_deadlock_first | c_p8_deadlock_first | `reach_deeper.tal`: the `reach` keeps its default `expect Witness`, and the other job expects the deadlock | Witness, exit 0 | Deadlock, exit 1 |
| class_tlc_cannot_check | c_p8_tlc_cannot_check | `tautology_inside_always_holds.tal` | Holds, exit 0 (also `--tlc-parity`) | Holds, exit 0, after the guarded retry. Before: ToolError. The current model limits this class to the `no_guard` scenario. |

Each difference between native (B) and TLC, with the same inputs:

| Class | Native | TLC | Control |
| --- | --- | --- | --- |
| class_deadlock_first | Counterexample or Witness, also for a state-level `always` | Deadlock | c_class_deadlock_first |
| class_error_ends_scenario | the result found before the error, exit 1 | ToolError | c_class_error_ends_scenario |
| class_type_failure | the result of the job | ToolError | c_class_type_failure |
| class_tlc_cannot_check | the result of the `always` part | ToolError: TLC says 2253 and reads no state | c_class_tlc_cannot_check |

## Findings

The repros are in `repros/`. Each one ran on the real binary on native, native with
`--tlc-parity`, TLC and `--engine parity`.

| # | Finding | Repro | State |
| --- | --- | --- | --- |
| 1 | A timed-out native search could exit 0 and did not say that it stopped. | `expect_deadlock_timeout.tal --timeout 1` | Fixed: exit 1, and the text says it |
| 2 | A tool error deeper than a deadlock or a violation replaced every native result. | `error_after_deadlock.tal`; `error_after_violation.tal --property small`; `structural_deeper.tal` | Fixed: results stay, the error is beside them, exit 1 |
| 3 | A tautology with a reachable deadlock reported Deadlock on native. | `tautology_deadlock.tal` | Fixed: Holds |
| 4 | A state-level temporal property that failed in the initial state, with a reachable deadlock, reported Deadlock on native. | `temporal_init_violation_deadlock.tal`, `temporal_always_init_deadlock.tal` | Fixed: Counterexample |
| 5 | A step invariant or an assert that fails deeper than a deadlock gives the known difference between native and TLC. That difference is listed only for an invariant and a `reach`. | `step_invariant_deeper.tal`, `assert_deeper.tal` | Stays under B. `--tlc-parity` matches TLC |
| 6 | A state-level `always` that fails after the initial state, with a reachable deadlock, reported Deadlock on native and Counterexample on TLC. | `temporal_always_before_deadlock.tal`, `temporal_always_after_deadlock.tal` | Fixed. Native scans the found states only when a deadlock is reachable. Under `--tlc-parity` the search order decides |
| 7 | New. A located runtime error that one TLC job reaches ends the scenario for every job (`shared_tlc.rs`). The model before this change said one job. | `error_after_violation.tal` | The model and `--tlc-parity` now follow it. Native B keeps the result beside the error. Changed 2026-11-11: see "Rules of 2026-11-11" |
| 8 | New (2026-11-11). A tautology job beside a located runtime error: native B and `--tlc-parity` report Holds and match (option B names a tautology); TLC gives it the error (`shared_tlc.rs` keeps only a job with a named violation no deeper than the error). | `tautology_error.tal` | Fixed 2026-11-12: `shared_tlc.rs` keeps a tautology's own result, as an earlier violation. In the model: `tlc_keeps_own` keeps a `Tautology`, P7 is strict, control `c_tlc_keeps_tautology_before_error`, mutation m36 |
| 9 | TLC used to stop at message 2253 without checking the state clause. TLC now checks that clause in a second run with a guard (`src/trace/tlc_guard.rs`). The error stays if the second run also ends with 2253. | `tautology_inside_always.tal` gives Counterexample, and `tautology_inside_always_holds.tal` gives Holds. | Fixed in TLC and modeled under `guard_retry`. `findings_no_guard` retains the old control for an unread clause. |

A property with an `always` clause next to other clauses
(`mixed_always_eventually.tal`): native reports the `always` part. TLC checks that
part as an invariant and names it by its location, and `classify_parsed` now reads
that form as a `Counterexample`. Before this, TLC reported `ToolError` for it. A
temporal job with no state-level `always` clause keeps Deadlock.

Model only, no repro: `class_type_failure`. If `structural` returns false, the
code says TLC reports `ToolError` on each other job. No `.tal` file reached this
branch in this work. Every range failure tried gives a located `ToolError` on both
engines. The class stays in `p6_only_known_classes` from reading the code, and
`--tlc-parity` follows it (`types_rank`).

Other behavior, confirmed on the real binary:

- `--stop-at-first` exits 1 on a model that passes, when an expected `reach`
  witness wins (`stop_at_first_reach.tal`). `docs/reference/cli.md` states this
  behavior. Intended, but a reader can be surprised.
- `allow Deadlock` with `expect Deadlock` can never pass, and the checker accepts
  it (`allow_and_expect_deadlock.tal`, exit 1 on each engine).
- A refinement with a reachable deadlock can never pass. `expect Deadlock for` a
  refinement is an error: `unknown property mapped` (`refinement/`). This closes
  the gap "not tested with a deadlock".

## Doc statements that the code does not match

| Place | Statement | What the code does | Repro |
| --- | --- | --- | --- |
| states-and-actions.mdx, "The native engine keeps searching" | TLC stops at the deadlock, so a job that fails deeper reports Deadlock | Only when TLC expands the deadlock state first. A failure one level deeper can come first | `order_failure_first.tal`: TLC Counterexample, exit 1 |
| states-and-actions.mdx, "The engines still differ" | With `expect Deadlock`, TLC exits 0 | Same exception | `order_failure_first.tal` |
| states-and-actions.mdx, "On both engines, these jobs report Deadlock" | A temporal property that holds or fails reports Deadlock | Not on TLC for a tautology or a state-level failure | `tautology_deadlock.tal`, `temporal_init_violation_deadlock.tal` |
| states-and-actions.mdx, "Only `invariant` and `temporal` properties accept it" | Only those two kinds | An `assert` accepts it too | `assert_expect_deadlock.tal`, exit 0 on each engine |
| states-and-actions.mdx, "The run can exit 0 if each invariant and temporal property" | Lists what must expect Deadlock | An `assert` also needs its own clause, and a refinement blocks exit 0 | `assert_deadlock_default.tal`, `refinement/concrete.tal` |
| language.md, outcome table | Three kinds | `assert` is missing; it accepts `Holds`, `Counterexample`, `Deadlock` | `assert_expect_deadlock.tal` |
| language.md, "Each `(spec, scenario)` pair is one checker job" | One job per pair | One search per pair, with one job per property and a structural job (`jobs.rs`) | code |
| language.md, "Actual outcomes also include" | `Timeout`, `ToolError`, `NotChecked` | Also `NotRun` after a budget stop (`check_budget.rs`) and the bounded outcomes | code |
| states-and-actions.mdx, "`talia check` reports every deadlock" | Every deadlock | The first one in breadth-first order (`graph.deadlock`) | code |

## Mutations

`mutations.py OUT_DIR` writes one changed copy of the relevant model per bug.
The historical run below used the native engine for all scenarios and specs.

45 of 46 mutations are caught (run of 2026-11-14, every mutation). m15 is equivalent.
The table below names the properties of the earlier runs; m02, m09, m11, m20 and m24
have a new pattern since 2026-11-14, and m40 to m46 are new: see "Rules of 2026-11-14". The list names the properties
that fail. A `c_` property that becomes unreachable also counts.

| Mutation | Code bug that it copies | Caught by |
| --- | --- | --- |
| m01_structural_expects_holds | The old bug: the structural job always expects Holds | p5_expect_deadlock_exits_zero, p5_native_exact, p5_tlc_exact, p5_parity_exact |
| m02_no_timeout_branch | No early timeout branch | p2_native_no_false_holds, p2_native_match_is_exact, p2_native_witness_match_is_exact, p3_stopped_search_claims_nothing |
| m03_timeout_hides_found_fact | A stop forgets a found fact | p6_only_known_classes, c_native_result_with_error |
| m04_allow_ignored | Native ignores `allow Deadlock` | p2_native_match_is_exact, p4_allow_means_no_change, p6_only_known_classes, p8_native_pass_means_tlc_pass |
| m05_deadlock_before_violation | The chain tests the deadlock first | p2_native_match_is_exact, p6_only_known_classes, p8_native_pass_means_tlc_pass |
| m06_chain_drops_fact | A step invariant or assert fact is lost | p2_native_no_false_holds, p2_parity_no_false_holds, p3_stopped_search_claims_nothing, p7_parity_equals_tlc, others |
| m07_reach_ignores_deadlock | A `reach` with no witness ignores a deadlock | p2_native_no_false_holds, p2_native_witness_match_is_exact, p3_stopped_search_claims_nothing, p6_only_known_classes |
| m08_timeout_matches | A timeout can match | p1_parity_exit, p3_no_result_never_exits_zero, p5_blockers |
| m09_report_any_job | `Report::matched` uses any | p1_native_exit, p3_no_result_never_exits_zero, p3_timeout_never_exits_zero, p8_native_pass_means_tlc_pass |
| m10_exit_match_first | `main` tests the match before the interrupt | p1_interrupt_exit |
| m11_stopped_job_branch_gone | Other jobs are not `NotChecked` after a stop | p2_native_no_false_holds, p2_native_match_is_exact, p3_stopped_search_claims_nothing, p3_timeout_never_exits_zero |
| m12_incomplete_branch_gone | No incomplete branch in the chain | p2_native_no_false_holds, p3_stopped_search_claims_nothing, p5_blockers, p8_native_pass_means_tlc_pass, others |
| m13_temporal_incomplete_gone | No incomplete branch for temporal jobs | p3_stopped_search_claims_nothing |
| m14_temporal_ignores_deadlock | Liveness runs with a deadlock | p3_stopped_search_claims_nothing, p5_native_exact, p6_only_known_classes, p8_native_pass_means_tlc_pass |
| m15_parity_skips_compare | Removes the outcome equality test from the exit-code projection | Equivalent. The companion m52 tests the separate disagreement list |
| m16_tlc_tie_goes_to_deadlock | TLC reports a deadlock before a violation in one rank | p6_only_known_classes, p7_parity_equals_tlc, p7_parity_equals_tlc_on_timeout, p8_native_pass_means_tlc_pass. The old gap is closed: `class_deadlock_first` reads the ranks |
| m17_tlc_allow_ignored | TLC ignores `allow Deadlock` | p4_allow_means_no_change, p6_only_known_classes, p7_parity_equals_tlc, p8_native_pass_means_tlc_pass |
| m18_tlc_timeout_ignored | TLC ignores a timeout | p3_tlc_stop_claims_nothing, p7_parity_equals_tlc_on_timeout. The old gap is closed |
| m19_tlc_error_is_holds | TLC reports Holds on a located error | p2_tlc_no_false_holds, p3_tlc_stop_claims_nothing, p5_blockers, p6_only_known_classes, p7_parity_equals_tlc |
| m20_interrupt_ignored | Native ignores an interrupt | p1_native_exit, p3_stopped_search_claims_nothing |
| m21_error_replaces_results | Fix 1 gone: an error replaces every result | p6_only_known_classes, c_native_result_with_error |
| m22_initial_temporal_hidden | Fix 2 gone: a deadlock hides a failure in the initial state | p2_native_match_is_exact, p6_only_known_classes, p8_native_pass_means_tlc_pass |
| m23_tautology_reports_deadlock | Fix 3 gone: a tautology reports the deadlock | p6_only_known_classes, p8_native_pass_means_tlc_pass, c_tautology_holds_with_deadlock |
| m24_stopped_run_can_pass | The stopped-run rule gone: a stopped search can pass | p1_native_exit, p3_stopped_run_never_exits_zero, p3_timeout_never_exits_zero |
| m25_parity_deadlock_always_first | A: the deadlock always wins over the job's own event | p7_parity_equals_tlc, p7_parity_equals_tlc_on_timeout |
| m26_parity_later_error_counts | A: a later error replaces the job's event | p7_parity_equals_tlc, p7_parity_equals_tlc_on_timeout, c_parity_passes_with_later_error |
| m27_parity_later_timeout_counts | A: a later timeout replaces the job's event | p7_parity_equals_tlc_on_timeout, c_parity_passes_after_timeout |
| m28_parity_no_type_stop | A: a failure of types and ranges does not stop the other jobs | p7_parity_equals_tlc, p7_parity_equals_tlc_on_timeout |
| m29_engine_parity_uses_default_path | `--engine parity` runs native under B | p1_engine_parity_exit, p5_parity_exact, p7_engine_parity_passes_if_each_engine_passes |
| m30_tlc_error_stays_with_one_job | TLC: the error of one job does not end the scenario | p6_only_known_classes, p7_parity_equals_tlc, p7_parity_equals_tlc_on_timeout |
| m31_parity_error_stays_with_one_job | A: the error of one job does not end the scenario | p3_parity_stop_claims_nothing, p7_parity_equals_tlc, p7_parity_equals_tlc_on_timeout |
| m32_always_hidden_by_deadlock | A deadlock hides an `always` that fails after the initial state | p6_only_known_classes, p7_parity_equals_tlc, p8_native_pass_means_tlc_pass, c_always_counterexample_with_deadlock |
| m33_parity_always_ignores_order | A: the failure of `always` wins also after the deadlock | p5_parity_exact, p7_parity_equals_tlc, p7_engine_parity_passes_if_each_engine_passes |
| m34_lasso_replaces_deadlock | A lasso failure also replaces the deadlock | p5_native_exact, p5_parity_exact, p6_only_known_classes, p7_parity_equals_tlc, p8_native_pass_means_tlc_pass, c_lasso_keeps_the_deadlock |
| m35_tlc_error_replaces_violation | TLC: the error replaces a violation found before it | p7_parity_equals_tlc, p7_parity_equals_tlc_on_timeout, c_tlc_keeps_violation_before_error, c_tlc_keeps_tautology_before_error |
| m36_tlc_error_replaces_tautology | TLC: the error replaces a tautology (finding 8) | p7_parity_equals_tlc, c_tlc_keeps_tautology_before_error |
| m37_error_pays_no_scan | Native, the rule before 2026-11-12: only a deadlock pays for the scan of `always`, so an error hides an `always` that fails before it | p9_native_always_before_error, p9_always_before_error_on_each_engine, p6_only_known_classes, p7_parity_equals_tlc, c_always_counterexample_before_error (all in `tautology_jobs`) |
| m38_tlc_2253_goes_to_each_temporal_job | TLC, the rule before 2026-11-12: the 2253 result of a shared run goes to each temporal job | p10_tlc_job_keeps_its_result_beside_a_tautology, p6_only_known_classes, p7_parity_equals_tlc, p7_parity_equals_tlc_on_timeout, p8_native_pass_means_tlc_pass, p9_always_before_error_on_each_engine, c_tlc_always_fails_beside_tautology |
| m39_tlc_2253_always_holds | TLC, the rule before 2026-11-12: a job that ends with 2253 holds, also with an `always` part that TLC did not check | p10_tlc_2253_holds_only_its_own_formula, p2_tlc_no_false_holds, p3_tlc_stop_claims_nothing, p6_only_known_classes, P7 (three), p8_native_pass_means_tlc_pass, c_class_tlc_cannot_check |

m38 and m39 together are the fault found on 2026-11-12 (a false Holds for an `always`
job beside a tautology). `mutations.py` makes one change per copy, so that pair did not run.

So the model does not prove the order within one level on the real engines. It
proves the result logic for a given order of ranks. `order_failure_first.tal` and
`order_deadlock_first.tal` test the order across ranks on the real binary, with 1
and 8 workers under `--tlc-parity` in `tests/it/cli/result_logic.rs`.

## Rules of 2026-11-11 (a found result beside a run-time error)

The model now follows these rules of the code:

- Option B on native (`result_order.rs:mark_stopped_search`, `fail_unshown_error`):
  after a run-time error, a job whose own counterexample or witness, or a tautology,
  meets its expect stays matched while another job of the search shows the error
  (`native_job_matched`). A stopped run still never exits 0 (P3 holds). Control
  `c_found_before_error_matched`.
- TLC (`shared_tlc.rs:run`, the `failures` map): a job whose own run ended at its own
  violation before the error keeps it, and from 2026-11-12 a tautology (message 2253)
  keeps its result too; every other job of the scenario gets the error
  (`tlc_keeps_own`). Controls `c_tlc_keeps_violation_before_error` and
  `c_tlc_keeps_tautology_before_error`.
- `--tlc-parity` (`result_order.rs:Facts::new`): the error goes to each job whose first
  event (own, types, deadlock) does not come before it (`parity_error_first`), not to
  every job of the scenario.

The corrected model found one difference between the rule and the code (finding 8):
a tautology job beside a located error was Holds on native and `--tlc-parity` and the
error on TLC. Fixed 2026-11-12 (the scope rule): TLC keeps the tautology, so P7 is strict
(`parity == tlc`) and holds in spec `main`; `class_tautology_error` and
`p7_strict_parity_equals_tlc` are gone. Run of that change (debug build): the model
exit 0 in 24 s; m19, m30, m35 and the new m36 are caught.

Mutations changed with the model: m19 (new text), m24 (new text), m31 (now the old
rule: the error goes to every job), m35 (new: TLC error replaces an earlier violation).
Run of this change (debug build): the model exit 0 in 46 s; m19, m24, m31 and m35
are caught (m19: P2, P3, P5, P6, P7; m24: P1, P3; m31: P7, `c_parity_passes_with_later_error`;
m35: P7, `c_tlc_keeps_violation_before_error`). The other 31 mutations did not run again.

## Rules of 2026-11-12 (the scan of `always` and message 2253)

The merge of those fixes changed three rules of the code. The model now follows them:

- Native (`result_order.rs:start_decision`): a run-time error pays for the scan of `always`
  over the found states, as a reachable deadlock does. A state that breaks `always` before
  the error decides the job: Counterexample (`native_scans_found_states`,
  `native_always_found`). Before: only a deadlock. A timeout alone still pays for no scan.
  Properties `p9_native_always_before_error` and `p9_always_before_error_on_each_engine`;
  control `c_always_counterexample_before_error`; mutation m37. Repro:
  `tautology_always_error.tal` (`early`).
- TLC (`shared_tlc.rs:run`, the 2253 branch): message 2253 names no property. A job takes
  the 2253 result of a shared run only when it holds then (`holds_at_2253`); any other
  temporal job runs alone (`shared_2253`, `ends_at_2253`). Before: each temporal job of the
  run held as a tautology. Property `p10_tlc_job_keeps_its_result_beside_a_tautology`;
  control `c_tlc_always_fails_beside_tautology`; mutation m38. Repros:
  `tautology_beside_always.tal`, `tautology_before_always.tal`, `tautology_two.tal`,
  `tautology_and_reach.tal`.
- TLC (`tlc.rs`, `TLC_UNCHECKED_ALWAYS`): a job that ends with 2253 and that does not hold
  then (it has an `always` part that TLC did not check) is a tool error, not Holds. Beside
  an error only a job that holds at 2253 keeps its result (`tlc_keeps_own`). Property
  `p10_tlc_2253_holds_only_its_own_formula`; mutation m39. Repro:
  `tautology_inside_always.tal`.

Old and new statement of each changed function of `result.tal`:

| Function | Before | Now |
| --- | --- | --- |
| native_always_found | a `TemporalAlways` job, its rank found, and a deadlock found that is not allowed | a job with an `always` part (`has_always`), its rank found, and a deadlock found that is not allowed or a run-time error found |
| decided_at_start | Tautology, or Temporal or TemporalAlways with rank 0 | Tautology, or Temporal or a job with an `always` part with rank 0 |
| is_search_kind | not Temporal, TemporalAlways, Tautology | also not AlwaysTautology |
| tlc_violation | never for a Tautology | never for each job that TLC ends alone with 2253 (`alone_2253`) |
| tlc_scenario_error | a job that is not a Tautology reaches the error | a job that TLC does not end alone with 2253 reaches the error |
| tlc_keeps_own | a Tautology, or an own violation before the error | a job that holds at 2253, or an own violation before the error |
| classify_parsed, the 2253 branch | a Tautology: Holds | a job whose run ends at 2253 (`ends_at_2253`): Holds when it holds at 2253, else ToolError |
| p5_tlc_exact, p5_parity_exact | each job passes `expect Deadlock` | and TLC can check each job (`tlc_can_check`) |
| p6_only_known_classes | three classes | four: `class_tlc_cannot_check` |
| p7_parity_equals_tlc, p7_parity_equals_tlc_on_timeout | `parity == tlc` | per job, with `class_tlc_cannot_check`; the old statement is `p7_strict_parity_equals_tlc` and fails (finding 9) |
| p8_native_pass_means_tlc_pass | one class | two: `class_tlc_cannot_check` |

The corrected model found one difference between a rule and the code (finding 9): P7 for a
job that TLC cannot check. It found no false Holds and no new difference between native
and TLC outside the classes.

Mutations changed with the model: m23, m34, m36 (new text of the pattern), and the new m37,
m38, m39. Run of this change (debug build, native, 4 workers): the six are caught (m23:
P6, P8, `c_tautology_holds_with_deadlock`; m34: P5, P6, P7, P8, `c_lasso_keeps_the_deadlock`;
m36: P7, `c_tlc_keeps_tautology_before_error`; m37, m38, m39: see the table). The other 33
mutations did not run again.


## Rules of 2026-11-14

The merge of the stop rule (option B: "A found safety counterexample is final.
Each stop reports it with its trace, as --timeout does today.") changed the native stop rule.
The model now follows the code:

- `result_order.rs:after_stop`: after a timeout, a budget or an interrupt, in the search or
  after it, a job keeps the counterexample, the witness or the deadlock that the search
  recorded (`found_before_stop`). The kind test names only "temporal": a temporal job keeps
  a result only after a timeout. Any other job gets the result of the stop (`undecided`):
  Timeout, NotChecked (budget, `incomplete`) or ToolError (interrupt).
- `checking.rs`, the late stop: an interrupt or the time budget that comes after the search
  goes through `after_late_stop`: a counterexample, a witness or a deadlock of a job that is
  not temporal stays, a result that a run-time error already marked stays, any other job
  gets the result of the stop.
- `result_order.rs:mark_stop`: `matched` stays only for a kept counterexample or witness that
  the job expects (before: a timeout cleared it). A kept deadlock is never matched.
- `mark_stopped_search`: a budget or an interrupt comes before a run-time error. Then no job
  shows the error, and `fail_unshown_error` clears each complete match.
- `fail_stopped_run`: when a stop came and each job matched, each kept job loses `matched`:
  a stopped run never exits 0 on the default path. A run reaches it with `--property`
  (the structural job is then "not selected"); the model has `selected` for it.
- `--tlc-parity`: an interrupt and the budget have no rank. A job that is not temporal keeps
  its first event (its own counterexample or witness, or the deadlock) when that came before
  the stop; no note, `fail_stopped_run` does not run. Before: every job NotChecked or
  ToolError.
- `checking.rs:359-370`: when the budget ran out and no job has `incomplete`, the last job
  that no stop marked gets the budget report. Under `--tlc-parity` no job has the mark, so
  when each job kept its first event the last job loses it (FINDING B below, fixed
  2026-11-15: see the last section). On the default path the replacement changes no outcome
  in this model.

Old and new statement of each changed function of `result.tal`:

| Function | Before | Now |
| --- | --- | --- |
| stop_rank_options | a rank for TimedOut and LimitStop | also for Interrupted and BudgetStop, with `never` (after the search) |
| planner_jobs | the structural job first | no structural job when `selected` |
| report_job | BudgetStop: NotChecked, Interrupted: ToolError, for every job | `search_job`, then `after_late_stop` for a late stop |
| search_job (was report_job) | `timed_out && !found_before_stop`: Timeout | `(timed_out or native_cut) && !after_stop`: `undecided` |
| parity_job | BudgetStop: NotChecked, Interrupted: ToolError, for every job | a cut keeps the first event of a job that is not temporal; `parity_report` applies the late stop; `parity_results` replaces the last job |
| native_job_matched | a timeout clears each match | `kept_match` after any stop; with a run-time error and a budget or an interrupt, no match |
| native_matches (new) | - | `fail_stopped_run` |
| native_stopped | an error, or a timeout reached | an error, a timeout reached, a budget or an interrupt |
| p1_parity_exit | exit 0 iff each job equals its expect | and no interrupt (a kept first event can match, exit 130) |

New properties (spec `main`) and the mutation that puts the old rule back:

| Property | Statement | Caught mutation |
| --- | --- | --- |
| p11_found_result_kept_after_stop | after every stop a job that is not temporal reports its recorded counterexample, witness or deadlock | m40 (budget: NotChecked), m41 (interrupt: ToolError), m03, m06, m07, m21 |
| p11_parity_first_event_kept_after_stop | under A the same for the first event (strict since 2026-11-15) | m46 (the old parity rule), m47 (the budget report replaces the last job), m06, m25 |
| p12_kept_deadlock_never_matched | after a stop a kept deadlock is not matched | m43 |
| p12_kept_match_after_stop | after a stop with no error a kept, expected counterexample or witness is matched unless each job is one | m42 (the old `mark_stop`) |
| p13_stopped_run_has_an_unmatched_job | a stopped run has an unmatched job (JSON) | m24 (`fail_stopped_run` gone) |
| p14_temporal_undecided_after_cut | a budget or an interrupt in the search decides no temporal job | m44 (`after_stop` without the kind test), m02 |

`p11_parity_strict_first_event_kept_after_stop` (spec `findings`, expected Counterexample)
states the rule under A with no exception: it fails, FINDING B. Controls (spec
`findings`): `c_budget_keeps_counterexample`, `c_interrupt_keeps_deadlock`,
`c_late_stop_keeps_result`, `c_stopped_run_fails_with_each_job_kept`,
`c_parity_interrupt_keeps_first_event`, `c_parity_budget_replaces_last_job`. m45 (the late
stop gone) is caught by `p3_stopped_search_claims_nothing`. m20 now means: native reads no
interrupt.

FINDING B (the code against the rule). `--tlc-parity` and a budget: when each checked
job kept its first event, `checking.rs:359-370` gives the last job the budget report
(NotChecked "budget exhausted", no trace). Probe on the release binary of the stop-rule change:
`--engine native --property early --max-states 2000 --tlc-parity` on the WIDE model of
`tests/it/cli/stops.rs` (`early` fails at depth 3): `early` NotChecked, `matched` null, exit
1; without `--tlc-parity`: Counterexample with its trace and the note, exit 1. By reading
the same replacement can hit the default path in a race: the time budget passes while the
jobs of the last search are reported, after an earlier job of it was reported with no note
and each later job kept a result; the earlier job then loses its result. Not modeled (a late
stop here reaches every job), not run.

POINT D. An earlier note says that no CLI run reaches `fail_stopped_run`.
`--property early --max-states 2000` reaches it (probe: `early` Counterexample with the note,
`matched` false, exit 1). Test: `tests/it/cli/stops.rs` `native_stops_never_pass`.

Run (release binary of the stop-rule change, bare metal, native, 6 workers): exit 0, 189 of 189 jobs as
expected, 5 s. Initial states: full 43,560 (87,120 states); deep_order 5,120;
two_properties 11,664; tautology_jobs 23,814. Not run on TLC (no test runs this model on TLC).

## Fix of 2026-11-15: FINDING B fixed

`checking.rs:359-371` gives the budget report only to the last job with no result
(`result_order.rs:takes_budget_report`); under `--tlc-parity` a job that a budget kept has the
note of the stop and keeps `matched` (`mark_parity_budget`). In this model `parity_results` has no
replacement, and `p11_parity_first_event_kept_after_stop` is the strict form (the strict copy
and its `expect Counterexample` in spec `findings` are removed). Controls in `findings`:
`c_parity_budget_keeps_each_first_event` and `c_parity_budget_passes` (under `--tlc-parity` a
budget stop in which each job kept its expected first event exits 0, as the memory watch does:
an open question). New mutation m47 (the replacement back): caught by P11 and both
controls. The default-path form of the same fault (a complete result of an earlier graph, or of
a job reported before a late deadline) needs more than one search or a deadline between two job
reports; it is modeled in `../stops/` (stop `LateBudget`, P13).

Run (release binary of the change, bare metal, native, 6 workers): exit 0, 189 of
189 jobs as expected, 5 s. Mutations, every one run: 46 of 47 caught; m15 not caught
(equivalent, as before).
