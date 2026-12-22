# What is true of a check and of a trace under `view`

This is a historical investigation, not a description of every current verdict.
In particular, W1 below was fixed: refinement fairness now reads
the generated successor when it is available. Current checks also reject a
view with an unsafe witness and mark an unproved view as conditional.

Revision: the view-trace branch. Investigation only: no `src/` change.
Models: the `.tal` files beside this file; `run_checks.sh` holds the commands (the runs
were made in three batches with these commands, on a Linux machine, release build). The
expectations E1-E8 were written from the code before any run; each section gives the
measured result after them. Two expectations were wrong (E3 for one TLC temporal
verdict, E8 for the same job under `--engine parity`; both marked WRONG) and one was
not met (E7, marked NOT SHOWN).

## Findings, wrong results first

W1. **Wrong verdict, native only: refinement fairness under a view.** Native reports a
false Counterexample for `target.fairness` in `refine_view.tal` (with
`refine_abstract.tal`): the model's only action is the abstract action, so the abstract
fairness holds. TLC with VIEW: Holds. `--engine parity`: `engines disagree:
target.fairness`. Without the view (`refine_plain.tal`): Holds on both. Cause, by
reading and confirmed by the trace: `refinement_edge_matches`
(`src/explore/liveness/refinement_conditions.rs:193-210`) reads the stored target of an
edge, not `concrete_successor`, so a step to a merged state is judged on the wrong
state. The temporal path had the same fault and was fixed (judged on the generated successor); this path
was not. No port is touched (Q7). Details: Q4.

W2. **Native and TLC disagree on a temporal verdict under one view.**
`merge_count.tal`, spec `with_cap`, `reaches_three`: native Counterexample (a run that
the model does not have), TLC Holds. `--engine parity` reports it. Both engines see the
same graph; the only cycle is an edge from the stored x = 2 to itself (the model's step
2 -> 3). Native counts it as a fair `inc` step for both temporal properties of the spec;
TLC counts it as fair for `returns_to_one` and not for `reaches_three` (direct TLC runs,
Q4). Nothing in the design decides what that edge is. DECISION (options V2).

W3. **Verdicts under a view are verdicts of the merged graph, on native and on TLC.**
Measured, each against the same model without the view: missed invariant and `reach`
violations (`merge_count.tal`, `view_multi.tal`), a missed deadlock
(`tests/fixtures/constraints/view.tal`), missed liveness violations (`merge_count.tal`
`with_parity` `returns_to_one`, `fair_enabled.tal`) and false liveness alarms
(`merge_count.tal` `reaches_three`, both specs). Native and TLC agree on all of them
except W2. `merge_count.tal` gets no warning: its view reads x but is not one-to-one on
x, and the warning compares variable names only (Q3, Q8). The design records the
safety part for TLC (035 lines 83-84); the docs record it for native and TLC
(`semantics.md:28-30`). The liveness false alarm and the missing warning are new.

W4. **A run option changes a verdict under a view.** `kept_order.tal`: default
Counterexample, `--deterministic` Holds (TLC: Counterexample). `kept_race_slow.tal`:
`--workers 4` Counterexample in 30 of 30 runs, `--workers 1` Holds in 10 of 10 (TLC:
Holds; the model without view: Counterexample). Both models get a `view_hides_state`
warning. `--engine parity` sees neither (Q5, Q6).

T1. **Traces.** Only lasso traces (temporal and refinement fairness, prefix and cycle)
can show a step to the kept state (`append_edge` reads the stored target, R6). BFS
traces (invariant, `reach`, deadlock, step invariant, `assert`) show only real steps
(R4). Measured: FiniteMonotonic `in_sync` has 6 such steps in 20, all in the cycle,
each to the stored state of the generated state's view value (Q1); `trace_steps.tal`
shows one in a prefix, with `h: 2 → 1` under an action that does not write h (Q2).
TLC shows the same kind of step ("Back to state 1" after a step whose generated state
has that view value, Q4).

S1 (side, not about `view`). A file with two specs that each `refines` one instance
gives TLC a module with duplicate definitions; TLC: ToolError "Parsing or semantic
analysis failed." No repository file does this (Q4).

## Options

The facts give these. Costs are estimates by reading; nothing was built.

For the trace:

- T-1. Rebuild the real path after the search. Replay the lasso from the initial
  state: at each edge, take the successor of the current real state by the edge's
  action and arguments whose view value is the edge target's. Cost: moderate; a replay
  by fingerprint exists for `--fingerprint` (`graph_read.rs:46-86`), and a view-key
  variant is needed, plus a new trace end, because the cycle then closes only on the
  view value (FiniteMonotonic: the logs grow at every lap and never repeat, Q1). When
  the merged graph is not a bisimulation the replay can fail: in `merge_count.tal`
  `with_parity` the replay reaches x = 3, where `inc` is not enabled. That failure is
  itself proof that the lasso is not a run of the model (W3). Protects: the user sees
  only real steps, and a false alarm can be detected. Does not find a missed violation.
- T-2. Keep the trace and mark each view step with both states. Each edge already holds
  the generated successor of the shown source (`concrete_successor`), so each marked
  step is true as printed: "the model reaches A; the search goes on from B, which has
  the same view value". Cost: small (`trace_edges.rs`, the report types, the JSON, the
  docs). Protects: no step is mistaken for a step of the model. Does not say whether
  the whole lasso is a run of the model.
- T-3. No change; a docs sentence. As TLC does (Q4). Protects nothing in the report.

For the verdict:

- V1. Make refinement fairness read the generated successor, as the temporal path does
  (W1). Cost: small, local to `refinement_conditions.rs`, with `refine_view.tal` as the
  regression model. Protects: a false Counterexample that TLC does not give.
- V2. Decide what an edge from a stored state to itself (a merged successor with the
  same view value) is in liveness: (a) a step of its action, as native does now
  (consistent for every property; disagrees with TLC on `reaches_three`); (b) a
  stutter, as TLC does for `reaches_three` (then `returns_to_one` would hold on native
  while TLC gives Counterexample: TLC is not consistent, so no choice matches TLC on
  both). A docs sentence in either case; `--engine parity` will report such models.
- V3. Refuse `view` together with a temporal property or `refines` fairness. Cost: the
  FiniteMonotonic port can no longer check `all_extending` and `in_sync` (without the
  view it has no state bound); ewd998 `mc_ewd998_chan_id` loses its view for
  `ewd998_live` and the `refines` fairness (its state count without the view was not
  measured). Protects: every liveness false alarm and miss of W3, at the cost of the
  models where the view is sound.
- V4. A check that the view is sound for the spec: the view is one-to-one on what it
  reads (a tuple of state variables or fields, no computed value), and no guard, kept
  write or property reads hidden state (the existing warning). When both hold, two
  states of one view value have the same successor view values and the same property
  values, so every verdict is the model's (by reading). When they do not, a warning (or
  a refusal) that says the verdicts are those of the merged graph. Cost: small to
  moderate (extend `view_warnings.rs`). Protects: closes the `merge_count.tal` gap.
  FiniteMonotonic and ewd998 would get the warning although, by reading, their verdicts
  are right.
- V5. Check invariants and `reach` on every generated successor, merged or not. Cost:
  one evaluation per transition instead of per state. Protects: a violation IN a merged
  state (`with_cap` `never_three` and `three`), not one below it. Native then differs
  from TLC on such models, and parity must accept it.
- V6. A report line for every spec with a view, on native and TLC, like the bounded
  line: "view V: applied; results are for the graph with one state per view value".
  Cost: small. Protects: information only.
- V7. Make the kept state independent of the run options: `--deterministic` keeps the
  generation order inside one source (as the default and TLC), and the worker search
  keeps the candidate that comes first in that order, not the first claim. Cost: the
  first is done: the ordered search publishes in discovery order; the second moderate (resolve the claim at
  publication, as the ordered search does). Protects: W4.
- V8. Docs only: the trace step, the false alarm, the order dependence.

Recommendation, by merits (the maintainers decide): V1 now, because it is a wrong verdict that
TLC does not share and its fix follows the rule that judges a step on its generated successor. For the trace, T-1 with T-2
as its fallback: T-1 shows real steps whenever the view is sound (FiniteMonotonic) and
turns a false alarm into a visible failure of the replay; T-2 marks the step where the
replay fails, so the user sees exactly where the trace leaves the model. For the verdict,
V4 plus V6, because they tell the user when a verdict is about the merged graph without
taking the view away from the ports where it is sound; V3 is the safest and costs the
FiniteMonotonic port its liveness checks. V7 because a flag named "deterministic" should
not change a verdict. V2: keep (a) and document it, because it treats every property
the same way.

## What is NOT covered

- TLC's source was not read; the cause of TLC's split treatment of the self-loop (W2)
  is not known. TLC documentation on VIEW was not read; the claim "no VIEW warning" is
  from the strings of the jar (TLC2 2.19, file `tla2tools-1.7.4.jar`).
- The ports were not checked in full in this work: ewd998 `mc_ewd998_chan_id` and
  NanoBlockchain only to their warnings (`--max-states 1`); FiniteMonotonic only for
  `in_sync`. The Q7 verdict column for them is by reading; the bisimulation argument for
  FiniteMonotonic and ewd998 is not a proof. Whether NanoBlockchain's hidden state is a
  function of its view value is not decided.
- Not run: `--fingerprint`, spill to disk, `--simulate` (by reading it does not use the
  view: `src/explore/simulation.rs` has no reference to it), `--stop-at-first`, the
  refinement step-mismatch trace under a view, strong fairness under a view,
  `parallel_search` as a separate path.
- The worker race was shown only with an artificially slow guard; without it
  (`kept_race.tal`), 0 of 20 runs at 4 workers gave Counterexample.
- Z3 and Apalache ran only on `merge_count.tal`.
- No Rust test was added or run.

## Expectations written before the runs

### The code read (no run)

- R1. A state is stored with the key of its view value
  (`src/explore/successor.rs:123-128`, `Classification::key`; `:236` and `:265`). A
  state that a constraint or an action constraint stops is keyed by its full value,
  not by its view value (`!stopped` in `key`).
- R2. Invariants and `reach` are evaluated only when a stored state is expanded
  (`src/explore/expansion.rs:52-84`). A successor whose view value is already stored
  is never checked, never expanded, and never stored (`ordered_search.rs:188-256`:
  `claim.id()` exists, `new_state = false`).
- R3. A step invariant and an `assert` are evaluated on every generated step, merged or
  not, on the generated successor (`ordered_search.rs:279-368`, `transition.successor`).
- R4. The BFS parent of a stored state is the state that generated it, and the stored
  value is that generated successor (`ordered_search.rs:202-244`, `:312`;
  `worker_store.rs:42-78`). So `read_graph_trace` (`trace_values.rs:11-97`) shows only
  real steps. `graph_step_trace` (`trace_values.rs:99-131`) adds the generated
  successor of the witness step.
- R5. A liveness edge stores the target id of the KEPT state and, under a view, the
  generated successor in `concrete_successor` (`ordered_search.rs:422-435`,
  `mod.rs:345-347`). Temporal step atoms read `concrete_successor`
  (`liveness/atoms.rs:137-151`). State atoms read the kept state of each vertex
  (`liveness/atoms.rs:36-38`). Fairness: `enabled` reads the edges of the kept state
  (`liveness/components.rs:22-26`); `changed_variables` and `changes_state` compare the
  kept source with the generated successor (`ordered_search.rs:377-394`, `:425`).
- R6. A lasso trace shows the stored target of each edge:
  `counterexample_trace` -> `append_edge` -> `graph_state(target)`
  (`liveness/counterexample.rs:41-74`, `liveness/trace_edges.rs:93-96`). It never reads
  `concrete_successor`. The prefix and the cycle both go through `append_edge`. A
  stuttering end appends no step (`counterexample.rs:55-60`).
- R7. Refinement fairness (`liveness/refinement_check.rs:3-80`) matches an edge against
  the abstract action with `refinement_edge_matches`
  (`liveness/refinement_conditions.rs:193-210`), which reads the STORED target
  (`graph_state(target)`), not `concrete_successor`. The temporal path was changed to
  read the generated successor (`tests/fixtures/liveness/view-step-successor.tal`); this
  path was not. Its trace is a lasso (R6).
- R8. Which state is kept: in the ordered search (liveness, `--deterministic`,
  `--tlc-parity`, `--graph`) the first candidate of a level in candidate order.
  Without `--deterministic` that order is the order of the frontier, then the order in
  which a state's steps are generated (`expansion.rs`). With `--deterministic` the
  order is the same: the ordered search publishes in discovery order. The safety worker search (default for safety) keeps the state
  of the first worker that claims the key (`worker_successor.rs:69-81`), which depends
  on timing with more than one worker.
- R9. Warnings (`src/check/view_warnings.rs`): a property, a guard, or a write to a
  state that the view reads gets `view_hides_state` when it reads a state variable
  that the view does not read. The test is on variable names only: a view that reads
  x but is not one-to-one on x (`x % 2`) hides nothing by this test.
- R10. TLC gets `VIEW TaliaView_<spec>` in its config (`src/plan/jobs.rs:163-165`).
  Apalache's config drops the line (`src/backend/mod.rs:262-275`). Z3 never reads a
  view. Both print `view NAME: not applied (bounded search does not merge states)`
  (`src/symbolic/mod.rs:377-389`, `src/trace/report_jobs.rs:100-112`). Native prints
  no line for a view (`src/explore/checking.rs:344-350` prints constraint lines only).

(The sections below are filled in order: expectation first, then the measured result.)

### Expected results, written before any run (2026-11-11, from R1-R10)

E1 (Q1, `examples/public/ports/FiniteMonotonic/mc_distributed_replicated_log.tal`,
`in_sync`, native). Values = {V}, so a log is V repeated, and a state is the three
log lengths. The view drops the common prefix, so two states have one view value when
their lengths differ by the same number d on each server. Expected: the state shown
at step 3 is not a `copy` successor of the state shown at step 2. One real `copy`
successor of step 2 has the view value of the shown state; the shown state is that
successor with d more (or fewer) V at the start of every log, and it is the kept
(stored) state of that view value. Code path: R6 (`append_edge`, the stored target).

E2 (Q2, `trace_steps.tal`, native, default options).
- `with_view`: `not_three` Counterexample, trace (0,0) -up(1)-> (1,1) -join-> (3,1),
  each step real (R4). `at_three` Witness, the same trace. `join_from_one`
  Counterexample, trace (0,0) -up(2)-> (2,2) -join-> (3,2): the last state is the
  generated one (R3, R4), so the trace is real. `avoid_two` Counterexample, a lasso:
  (0,0) -up(2)-> (2,2) -join-> shown (3,1), then a stuttering end. The `join` step is
  NOT real: the model reaches (3,2); h changes from 2 to 1 in a step that does not
  write h. This is a view step in the prefix of a lasso.
- `deadlock_with_view`: `x_known` Deadlock, trace (0,0) -> (1,1) -> (3,1), real (R4).
- `without_view`: the same verdicts; `avoid_two` shows (3,2) at its last step.
- One warning: `join_from_one reads h, which view shown hides`.

E3 (Q3 and Q4, `merge_count.tal`, native).
- `with_parity`: 2 states. `never_three` Holds, `three` Unreachable,
  `returns_to_one` Holds: three missed violations. `reaches_three` Counterexample, a
  false alarm, with the lasso 0 -inc-> 1 -inc-> shown 0 (a view step: the model
  reaches 2), loop.
- `with_cap`: 3 states. `never_three` Holds, `three` Unreachable (missed);
  `reaches_three` Counterexample (false alarm): 0, 1, 2, then a cycle step `inc` from 2
  to the shown 2 with no change (the model reaches 3), loop. `returns_to_one`
  Counterexample (true verdict).
- `without_view`: 4 states. `never_three` Counterexample, `three` Witness,
  `reaches_three` Holds, `returns_to_one` Counterexample.
- No warning (R9).
- TLC with VIEW: the same safety verdicts as native with the view. Temporal: not
  known before the run; expected the same verdicts as native.
  WRONG (measured after): the safety verdicts and three of the four temporal verdicts
  agree, but TLC gives Holds for `with_cap` `reaches_three` where native gives
  Counterexample (W2, Q4).

E4 (Q4, `fair_enabled.tal`, native). `with_view`: `returns` Holds, a missed violation:
`back` is enabled at the kept (1,1), and the model's (1,2) is never stored.
`without_view`: Counterexample (stays at (1,2)). One warning: a guard of `back` reads
y.

E5 (Q4, `refine_view.tal`, native). `with_view`: `advances` Holds (step read on the
generated successor); `target` (refinement safety) Holds; `target.fairness`
Counterexample, a FALSE ALARM (R7): the edge 1 -> stored 1 is judged "not an abstract
`advance` step" because `refinement_edge_matches` compares n = 1 with n' = 1 and not
with the generated n' = 2. Trace: 0 -advance-> 1 -advance-> shown 1, loop.
`without_view`: all Holds. TLC with VIEW: `target.fairness` Holds (TLC evaluates the
action of WF on the generated successor). If so, `--engine parity` reports a
disagreement.

E6 (Q5, `kept_order.tal`). Native default (worker search for safety, ordered search
for the temporal job, both in generation order): `never_two` and `stays_low`
Counterexample (`zeta` first, (1,2) kept). `--deterministic`: both Holds (`alpha`
sorts first, (1,1) kept). The same at 1 and 4 workers (one source state, one worker
expands it). TLC (1 worker): Counterexample (TLC generates the first disjunct first).
One warning: a guard of `fire` reads y.

E7 (Q5, `kept_race.tal`). 1 worker: Holds in every run ((2,0,1) kept). 4 workers,
default: a mix of Holds and Counterexample over 20 runs is possible (the first worker
that claims (2,0) wins); not certain to show. `--deterministic` at 4 workers: Holds
in every run.

E8 (Q6). `--engine symbolic` and `--engine apalache` on `merge_count.tal`: the line
`view parity: not applied (bounded search does not merge states)` (and the same for
`capped`), and `never_three` a bounded Counterexample in `with_parity` (no merge).
`--engine parity-symbolic` compares Z3 with Apalache, both without the view: no
disagreement caused by the view. `--engine parity` compares TLC with VIEW against
native with the view: on `merge_count.tal` they agree (both check the merged graph);
on `refine_view.tal` they disagree if E5 holds. WRONG for `merge_count.tal`
(measured after): parity reports `engines disagree: reaches_three (spec with_cap)`
(W2).

## Q1. The first cause (FiniteMonotonic, `in_sync`)

Run: `talia check examples/public/ports/FiniteMonotonic/mc_distributed_replicated_log.tal
--property in_sync --workers 1` (and `--json --graph`). Native: 37 states, 196
transitions, `in_sync` Counterexample (expected Counterexample). The trace has 20 steps
and ends `loops to step 1`. A state is written below as the three log lengths
(N1, N2, N3); every entry of every log is `V`, so the lengths are the whole state. The
view value is the lengths less their minimum.

The real successors of each step were computed by the rules of `copy` and `extend`
(a `copy(i, j, l)` step adds l entries to log i; an `extend(i, s)` step adds the
entries of s to log i) from the shown state before the step and the action and the
arguments that the trace names. A script in the run folder did this (a reading
aid, not a test; it is not in the repository).

Step 2 shows (2, 3, 0). Step 3 is `copy(N3, N2, 3)`: N3 takes 3 entries from N2, so the
generated state is (2, 3, 3), view value (0, 1, 1). The trace shows (0, 1, 1): logs
[], [V], [V]. The shown state is not a successor of step 2 (the step "removes" two
entries from N1 and N2, and `copy` changes only N3). It has the view value of the
generated state, and it is the state stored for that view value. The real `copy`
successors of (2, 3, 0) are (3, 3, 0) and (2, 3, 0) (N1 from N2, l = 1 or 0),
(2, 3, 1) and (2, 3, 2) (N3 from N1, l = 1 or 2), and (2, 3, 2) and (2, 3, 3) (N3 from
N2, l = 2 or 3), with view values (3, 3, 0), (2, 3, 0), (1, 2, 0), (0, 1, 0) and
(0, 1, 1).

Measured, all 20 steps: 14 are real, 6 are view steps (steps 3, 5, 9, 13, 17 and 19).
Each view step shows a state with the view value of the generated state, never a
state with another view value. All 6 are in the cycle of the lasso (prefix: step 1;
cycle: steps 2 to 20). The graph (`--graph`) has 37 states and 37 distinct view values,
and each shown state is one of the 37 stored states. E1: CONFIRMED.

Code path: `liveness::counterexample_trace` (`liveness/counterexample.rs:41-74`) calls
`append_edge` for each prefix and cycle edge; `append_edge`
(`liveness/trace_edges.rs:90-96`) reads `graph_state(target)`, the stored state of the
edge's target id. The edge was built in `ordered_search.rs:422-435` with `target =
successor_id`, the id of the state already stored for that view value
(`claim.id()`, `ordered_search.rs:188-190`), and with the generated state in
`concrete_successor`, which the trace never reads.

If the trace showed the generated states (option 1 below), the steps would be (0,0,0),
(0,3,0), (2,3,0), (2,3,3), (2,3,4), (4,3,4), ... The logs grow at each lap, so the
cycle does not close on a state: the model has no state bound (the report says
`unbounded (c_logs: Map(Server, List(Value)))`). It closes only on the view value.

## Q2. Which traces can show a step to the kept state

Decided by reading (R4, R6), then measured on `trace_steps.tal` (native, `--workers 1`;
spec `with_view` 4 states, `without_view` 5 states):

| Trace | Built by | Can show a view step? | Measured |
| --- | --- | --- | --- |
| Invariant counterexample | BFS parent chain, `read_graph_trace` | No: each stored state is the generated successor of its parent (R4) | `not_three`: (0,0) up(1) (1,1) join (3,1), real |
| `reach` witness | same | No | `at_three`: the same real trace |
| Deadlock trace | same | No | `deadlock_with_view`: (0,0) (1,1) (3,1), real |
| Step invariant or `assert` | parent chain + the generated successor of the witness step (`graph_step_trace`) | No | `join_from_one`: (0,0) up(2) (2,2) join (3,2): the last state is the generated one, (3,2), which is not stored |
| Lasso prefix (temporal) | `counterexample_trace` -> `append_edge` (stored target) | YES | `avoid_two`: (0,0) up(2) (2,2) join shown (3,1); the model reaches (3,2). The report prints `h: 2 → 1` under `join`, which does not write h |
| Lasso cycle (temporal) | same | YES | `merge_count.tal` `with_parity` `reaches_three`: 0 inc 1 inc shown 0 (the model reaches 2), loop; FiniteMonotonic: 6 cycle steps (Q1) |
| A cycle step that looks like no step | same; edge with `changes_state = true` and target = source | YES | `merge_count.tal` `with_cap`: step 3 `inc` "(no state changes)" from 2 to the shown 2 (the model reaches 3), loop to step 2 |
| Stuttering end | `counterexample.rs:55-60`: appends no step | The end itself: no. Its prefix: yes | `avoid_two` ends `stutters forever from step 2` after the view step |
| Refinement fairness trace | `fair_counterexample` -> `counterexample_trace` | YES (same code) | `refine_view.tal`, below (Q4) |
| Refinement step mismatch | step witness (a step property), `graph_step_trace` | No | not built: R3/R4 by reading only |
| `--graph` export | stored states and edges to stored targets | It shows the quotient, as `docs/reference/report-format.md:96` says | FiniteMonotonic graph: 37 states, 37 view values |

`without_view` gives the same verdicts; its `avoid_two` trace ends at (3,2), the real
state. E2: CONFIRMED, each verdict and each trace as written. Warnings: exactly one,
`join_from_one reads h, which view shown hides`.

The views do not reach the BFS traces for a reason that the code states only in
passing: a stored state is stored from the candidate that first claimed its key, and
that candidate's parent is recorded with it (`ordered_search.rs:202-244` and `:312`,
`worker_store.rs:42-78`). With `--fingerprint` the state is rebuilt by
`replay_successor`, which matches the fingerprint of the full generated state
(`graph_read.rs:46-86`), not of the view; by reading, the trace stays real there too
(not run).

TLC with VIEW on `trace_steps.tal` (`--engine tlc --workers 1`): the same verdicts as
native. TLC reports `avoid_two` (`always { x != 2 }`) with a finite trace that ends at
(2,2), so TLC's trace has no `join` step and no view step there. The other TLC traces
are the native ones.

## Q3. Safety verdicts under a view

Code (R2): an invariant and a `reach` are evaluated only on a stored state, when it is
expanded. A generated successor whose view value is already stored is not checked and
not expanded. TLC does the same: it checks a state only when its fingerprint (of the
view) is new.

Smallest models, measured:

| Model | Native with view | Native without view | TLC with VIEW |
| --- | --- | --- | --- |
| `merge_count.tal` `with_parity`, `never_three` (fails below a merged state) | Holds, 2 states | Counterexample, 4 states | Holds, 2 states |
| `merge_count.tal` `with_cap`, `never_three` (fails IN a merged state: 3 is generated from the stored 2 and merged into it) | Holds, 3 states | Counterexample | Holds, 3 states |
| `merge_count.tal`, `three` (reach) | Unreachable | Witness | Unreachable |
| `tests/fixtures/meaning/view_multi.tal`, `x_not_2` (guard reads hidden y; warning) | Holds, 2 states | Counterexample, 202 states | not run |
| `tests/fixtures/constraints/view.tal`, the deadlock at 4 | not seen (3 states, "types and ranges hold") | Deadlock (5 states) | not run |

What is known and what is new, against the earlier design note on the ports:
the design records that a bounded Apalache or Z3 run, which does not apply the view,
"may find a counterexample that TLC with the view misses". Known: TLC with VIEW misses a
violation that lies only in a merged state or below it. Measured new facts:

1. Native with the view misses the same violations as TLC (`never_three`, `three`
   above): the two engines agree, and `--engine parity` reports agreement. The
   docs say so already (`docs/reference/semantics.md:28-30`).
2. The miss also happens with no warning: `merge_count.tal` has a view that reads x but
   is not one-to-one on x, and R9 then sees nothing hidden.
3. A deadlock can be missed in the same way (`constraints/view.tal`: no deadlock with
   the view, `Deadlock` without it; the fixture has no `allow Deadlock`).
4. A state that a constraint stops is keyed by its full value, not by its view value
   (R1), so the view never merges a stopped state (`constraints/combined.tal`: the
   stopped state is stored and its invariant fails, Counterexample, as expected).

### The first model: a view that is not one-to-one (`merge_count.tal`)

Native, `--workers 1`, measured (E3: CONFIRMED in every job):

| Spec | States | `never_three` | `three` | `reaches_three` | `returns_to_one` |
| --- | --- | --- | --- | --- | --- |
| `with_parity` (view x % 2) | 2 | Holds (missed) | Unreachable (missed) | Counterexample (false alarm), trace 0, 1, shown 0, loop to 0 | Holds (missed) |
| `with_cap` (view min(x, 2)) | 3 | Holds (missed) | Unreachable (missed) | Counterexample (false alarm), trace 0, 1, 2, `inc` with no change, loop to 2 | Counterexample (true) |
| `without_view` | 4 | Counterexample | Witness | Holds | Counterexample, stutters from step 3 |

No warning on any spec: the view reads x, and every guard and property reads x (R9).

## Q4. Liveness verdicts under a view

Both directions occur. All runs `--workers 1`.

| Model, property | Native with view | TLC with VIEW | True verdict (no view) |
| --- | --- | --- | --- |
| `merge_count.tal` `with_parity`, `reaches_three` | Counterexample (FALSE ALARM): 0, 1, shown 0, loop | Counterexample: 0, 1, "Back to state 1" | Holds |
| `merge_count.tal` `with_cap`, `reaches_three` | Counterexample (FALSE ALARM): 0, 1, 2, `inc` with no change, loop | **Holds** | Holds |
| `merge_count.tal` `with_parity`, `returns_to_one` | Holds (MISSED) | Holds | Counterexample |
| `merge_count.tal` `with_cap`, `returns_to_one` | Counterexample, loop at 2 | Counterexample, "State 4: Stuttering" at 2 | Counterexample |
| `fair_enabled.tal`, `returns` | Holds (MISSED) | Holds | Counterexample |
| `refine_view.tal`, `target.fairness` | Counterexample (FALSE ALARM) | Holds | Holds |

Why a false alarm: a lasso in the stored graph closes on a kept state. The edge 1 -> 0
of `with_parity` stands for the model's step 1 -> 2; the model never returns to 0. So the
cycle 0 -> 1 -> 0 is a run of the merged graph and not of the model.

Why a missed violation: the run of the model that violates the property goes through a
state that is never expanded (2 in `with_parity`; (1,2) in `fair_enabled.tal`).

Fairness: `enabled` is read on the edges of the kept state (`components.rs:22-26`), and
`changed_variables` and `changes_state` compare the kept source with the generated
successor (`ordered_search.rs:377-394`, `:425`). So an action is enabled in the merged
graph exactly when it is enabled at the kept state; the other states of that view value
never count (`fair_enabled.tal`).

Native against TLC on the same view. TLC 1.7.4 (the jar reports "TLC2 Version 2.19 of 08
August 2024") has no warning for VIEW with liveness: its jar holds the warnings
"Declaring state or action constraints during liveness checking is dangerous" and
"Declaring symmetry during liveness checking is dangerous", and no VIEW warning (read
from the strings of the jar's classes; no TLC documentation was read). On
`merge_count.tal` `with_cap` the two engines disagree on `reaches_three`, and
`--engine parity` reports it: `engines disagree: reaches_three (spec with_cap)`, `tlc
Holds, native Counterexample`. Direct TLC on the emitted text (`talia compile`, then
`tlc2.TLC -workers 1`): `reaches_three` "Model checking completed. No error has been
found." (4 states generated, 3 distinct); `returns_to_one` "Temporal properties were
violated", 0, 1, 2, "State 4: Stuttering". In both jobs the only cycle that avoids the
goal is the edge from 2 to the stored 2 (the model's step 2 -> 3, labelled `action_inc`).
TLC counts that edge as fair for `returns_to_one` and not for `reaches_three`; native
counts it as fair for both. The cause inside TLC was not looked for (no TLC source was
read). Against the model, TLC is right on both jobs and native is wrong on
`reaches_three`; against the merged graph, native is consistent and TLC is not.

### Fairness: `fair_enabled.tal`

Native: `with_view` 2 states, `returns` Holds; `without_view` 3 states, `returns`
Counterexample, trace (0,0) set(2) (1,2), stutters from step 1. TLC with VIEW: the
same two verdicts. Warning on both: `a guard of back reads y, which view shown hides`.
E4: CONFIRMED. The enabledness of `back` is read on the kept state (1,1)
(`components.rs:22-26` reads the edges of the stored state; the stored state is the
only state of that view value that is ever expanded). The model's state (1,2), where
nothing is enabled, is never expanded, so its deadlock-like end is missed. Native and
TLC miss the violation in the same way.

### Refinement fairness: a wrong verdict of the native engine (`refine_view.tal`)

Measured (`--workers 1`):

| File, spec | Engine | `target` | `target.fairness` | `advances` | States |
| --- | --- | --- | --- | --- | --- |
| `refine_view.tal`, `with_view` (view `n == 0`) | native | Holds | **Counterexample** | Holds | 2 |
| same | TLC with VIEW | Holds | Holds | Holds | 2 |
| same | `--engine parity` | | `engines disagree: target.fairness` (`tlc Holds, native Counterexample`) | | |
| `refine_plain.tal`, `without_view` | native | Holds | Holds | Holds | 4 |
| same | TLC | Holds | Holds | Holds | 4 |

The model has one action, `advance`, and it is the abstract `advance`; every step of
every run is an abstract `advance` step, so the abstract fairness holds. Native says
Counterexample with this trace:

```text
✗ target.fairness: expected Holds, got Counterexample     refine_view.tal:39
  0 init (refine_view.tal:20)
     refine_view.n: 0
  1 refine_view.advance (refine_view.tal:22)
     refine_view.n: 0 → 1
  2 refine_view.advance (refine_view.tal:22)
     (no state changes)
  ↺ loops to step 1
```

The step 2 edge goes from the stored n = 1 to the stored n = 1; the model's step goes to
n = 2. `refinement_edge_matches` (`src/explore/liveness/refinement_conditions.rs:193-210`)
evaluates the abstract action on (`graph_state(source)`, `graph_state(target)`) =
(1, 1), finds that `n' = (n + 1) % 4` is false, and so counts the edge as "not an
abstract `advance` step". The cycle then takes no abstract step while the abstract
action is enabled, which `refinement_fairness_counterexample`
(`refinement_check.rs:27-79`) reports as a weak-fairness violation. The same claim as a
temporal property, `advances`, Holds, because `liveness/atoms.rs:137-151` reads
`concrete_successor`. E5: CONFIRMED, including the TLC verdict and the parity
disagreement.

History: the temporal path had the same fault (a parity fault,
fixed on 2026-11-01 with `tests/fixtures/liveness/view-step-successor.tal`).
The refinement fairness path came later and reads the stored target.
No `view` port with `refines` is touched (Q7: in `ewd998/mc_ewd998_chan_id.tal` the
mapped state is a function of the view value).

The `expect` of `refine_view.tal` cannot record this: the refinement fairness job always
expects Holds (`src/plan/jobs.rs:316-321`), so the file reports one mismatch
(`target.fairness`) on native today. Its comment says so.

Side finding S1 (not about `view`): a file with two specs that each `refines target`
(the first form of `refine_view.tal`, with `with_view` and `without_view` in one file)
gives a TLA+ module that TLC cannot load: `target == INSTANCE
TaliaRefinementModule_target WITH ...` is written twice, and so is
`TaliaRefinementFairness_with_view__target__fairness` (the second copy should be named
for `without_view`). TLC: `ToolError` "Parsing or semantic analysis failed." on all 8
jobs. Native: no error. No file in the repository has two specs that refine one
instance (checked with grep over `git ls-files '*.tal'`: no file names one
instance in two `refines` clauses; two files have two `refines` clauses, for two
different instances). Repro: put the
`spec without_view` of `refine_plain.tal` into `refine_view.tal` and run `talia check
--engine tlc`.

## Q5. Which state is kept, and can two runs differ

`kept_order.tal` (one source state, two actions to one view value). Measured:

| Run | States | `never_two` | `stays_low` |
| --- | --- | --- | --- |
| native `--workers 1` | 3 | Counterexample (via `zeta`, (1,2) kept) | Counterexample |
| native `--workers 4` | 3 | Counterexample | Counterexample |
| native `--deterministic --workers 1` | 2 | Holds ((1,1) kept) | Holds |
| native `--deterministic --workers 4` | 2 | Holds | Holds |
| TLC with VIEW, 1 worker | 3 | Counterexample | Counterexample |

E6: CONFIRMED. `--deterministic` ("Keep native reports repeatable across worker
counts", `src/cli/args.rs`) changes the verdict of a model with a view, and then
disagrees with TLC. The cause is R8: `--deterministic` sorts the candidates of one key
by source id, then by action name (`alpha` before `zeta`); the default order is the
order in which `step` generates them (`zeta` first), which is also TLC's order of the
disjuncts of `Next`. `--engine parity` runs native with `tlc_parity` (arrival order,
`src/explore/search.rs:46-55`), so it compares the default order, not the
`--deterministic` one. A warning was given: `a guard of fire reads y, which view shown
hides`.

`kept_race.tal` (200 source states in one level, one view value below them). Measured
20 runs each: `--workers 1` 20 of 20 Holds; `--workers 4` 20 of 20 Holds; `--workers 4
--deterministic` 20 of 20 Holds; TLC Holds. 202 states in each native run. E7: NOT SHOWN: the race
was not shown. By reading it is possible (the safety worker search stores the state of
the first worker that claims the key, `worker_successor.rs:69-81`,
`worker_store.rs:42-96`); these 60 runs do not show it. This is a measured absence, not a
proof.

`kept_race_slow.tal` is the same model with one change: the guard of `gather` counts the
subsets of 1..16 at the state (1,1,1) only, so the worker that holds (1,1,1) is late.
Measured (written after the runs of `kept_race.tal`; the expectation was "the race
shows"):

| Run | Runs | `never_three` | States |
| --- | --- | --- | --- |
| native, default worker count (16 cores) | 5 | Counterexample in 5 | 203 |
| native `--workers 4` | 30 (20 + 10) | Counterexample in 30 | 203 |
| native `--workers 1` | 10 (5 + 5) | Holds in 10 | 202 |
| native `--workers 4 --deterministic` | 5 | Holds in 5 | 202 |
| TLC with VIEW, 1 worker | 1 | Holds | 202 |
| `--engine parity --workers 4` | 1 | Holds on both ("tlc and native agree") | 202 |

So the number of workers changes the verdict. `--engine parity` does not see it: it runs
native on the ordered search (`tlc_parity`), never on the worker search. Without the
view the model has a counterexample, so here the 4-worker verdict is the true one and the
1-worker, `--deterministic` and TLC verdicts are the missed violation. Two warnings were
given (guards of `fire` and `gather` read y).

Summary of Q5: the kept state is decided by the order of the candidates of a level
(ordered search) or by the first claim (worker search, timing). Measured: the verdict
of one model changes with `--deterministic` (`kept_order.tal`) and with the number of
workers (`kept_race_slow.tal`). Each of the two models gets a `view_hides_state`
warning; a model whose guards and kept writes read only what the view reads, and whose
view is one-to-one on what it reads, has one successor set per view value, so the kept
state cannot change the merged graph (by reading).

## Q6. Z3, Apalache and the two parity engines

`merge_count.tal --length 5`. Both bounded engines print, before the results:

```text
view capped: not applied (bounded search does not merge states)
view parity: not applied (bounded search does not merge states)
```

Z3 (`--engine symbolic`): in `with_parity` and `with_cap`, `never_three`
Counterexample and `three` Witness (the true verdicts, different from native and TLC
with the view); `reaches_three` "no counterexample up to 5 steps"; `returns_to_one`
Counterexample. Apalache: `never_three` Counterexample and `three` Witness in the three
specs; the temporal jobs NotChecked (as documented for Apalache). E8: CONFIRMED for
these two engines.

`--engine parity-symbolic` (Z3 against Apalache, `--memory-limit 8000`; a first run with
4000 was refused: "memory budget of 4000 MB is too small for --engine parity-symbolic;
minimum is 4096 MB"): the same two `not applied` lines, and "symbolic and apalache
agree" on each of the three specs. Both run without the view, so this engine compares
two checks of the model; the view is not part of the comparison.

`--engine parity` (TLC with VIEW against native with the view, `--tlc-parity` order):
it compares two checks of the merged graph, never the model. Measured:
`merge_count.tal`: agreement on 14 of 15 jobs and `engines disagree: reaches_three (spec
with_cap)`; `refine_view.tal`: `engines disagree: target.fairness`;
`kept_race_slow.tal --workers 4`: agreement (Holds), although native without
`--engine parity` gives Counterexample at 4 workers. So parity catches a difference in
how the two engines treat the merged graph (Q4), and it cannot catch a verdict that both
engines share (Q3, the false alarm of `with_parity`), a `--deterministic` difference, or
a worker race.

## Q7. Each file with a `view` clause

Count: 19 tracked `.tal` files have a `view` clause (`git ls-files '*.tal'`, grep for a
`view NAME` clause at the start of a line or after `{`); 4 of them are copies (below).
Kinds of property: I invariant, R reach, T temporal, F refinement fairness. "Verdict"
says whether Q3/Q4 can change a verdict of the file; "trace" whether Q2 can change a
trace. "Measured" names the runs of this work; the rest is read only.

| File | View | Properties | Warnings (measured) | Verdict | Trace |
| --- | --- | --- | --- | --- | --- |
| `examples/public/ports/FiniteMonotonic/mc_distributed_replicated_log.tal` | `drop_common_prefix` (not one-to-one; no hidden variable) | I `type_ok`, `bounded_lag`; T `all_extending` (a step), `in_sync` | none | Not by this argument: with `values = {V}` two states of one view value differ by the same number of `V` at the start of every log; every guard, write and property compares lengths or log contents after that prefix, so the merged graph is a bisimulation of the model for these properties (read, not proved; the step of `all_extending` is read on the generated successor) | YES, measured: `in_sync` trace has 6 view steps of 20 (Q1) |
| The internal before and after copies of the FiniteMonotonic ports | the same file (3 copies, `diff` empty) | | | as above | as above |
| `examples/public/ports/ewd998/mc_ewd998_chan_id.tal` | `view` = state without `clock`, inboxes without `vc` and `src` | I `ewd998_safe`, `max_3_token_rounds`; T `ewd998_live`; `refines chan.main` (with fairness) | 3: writes to `id.inbox` read `id.clock` (send_msg, pass_token, initiate_probe) | Not by this argument: `clock`, `vc` and `src` flow only into `clock` and into the `vc`/`src` fields, which the view drops; no guard and no property reads them (read of `ewd998_chan_id.tal:95-260`). The refinement mapping of `chan` reads only view components, so R7 gives the same answer on the kept and the generated state | YES for the lasso of `ewd998_live` and for a refinement fairness trace (clock and vc values of the kept state), by reading; today both hold, so no trace is shown |
| `mc_ewd998_chan_id.tal` in the internal ports folder | the same file (`diff` empty) | | | as above | as above |
| `examples/public/ports/NanoBlockchain/model.tal` | `(distributed_ledger, received)`; hides `hash_function`, `last_hash` | I `type_invariant`, `safety_invariant` | 16 (property, guards and writes read `hash_function` or `last_hash`) | CAN, by reading: guards and kept writes read hidden state. Not decided whether the hidden state is a function of the view value. Same view as the TLC original | No: safety only; BFS traces are real (R4) |
| a parity reproduction model | `x % 2` | T `grows_from_now_on` (a step) | none | No: only a step, read on the generated successor; measured Holds, 2 states | no counterexample |
| `tests/fixtures/liveness/view-step-successor.tal` | `x % 2` | T `grows_from_now_on` | none | No (same model as r18); measured Holds, 2 states | no counterexample |
| `tests/fixtures/constraints/view.tal` | `(counter % 2, counter == 0)` | I `below_five`, T `reaches_four` | none | YES, measured: the deadlock at 4 is missed (with view: 3 states, no deadlock; without: Deadlock, 5 states). `reaches_four` Counterexample is true of the model too (no fairness: stutter) | YES by reading (its lasso), not measured |
| `tests/fixtures/constraints/combined.tal` | `counter >= 0` (true in each reachable state) | I `stopped_state_is_checked` | none | No: the only merged candidate is stopped by the constraint, and a stopped state is keyed by its full value (R1); measured Counterexample, as expected | No: safety |
| `tests/fixtures/constraints/instance-clauses/model.tal` | `c.some_view = count` (one-to-one) | I `c.nonneg` | none | No: nothing is merged; measured Holds, 3 states | No |
| `tests/fixtures/meaning/view_hidden.tal` | `x`, hides y | I `sees_x`, `sees_y`; T `sees_y_later` | 2 (measured) | No: y = x in each reachable state, so nothing is merged (2 states) | No |
| `tests/fixtures/meaning/view_hidden_step.tal` | `x`, hides y | none (structural job only) | 4 (measured) | No: every write stays in range in every state, so the range job cannot fail anywhere | No |
| `tests/fixtures/meaning/view_multi.tal` | `x`, hides y | I `x_not_2` (default expect Holds) | 1 (measured) | YES, measured: Holds with the view (2 states), Counterexample without (202 states). The fixture tests the warning only | No: safety |
| `tests/tlc-regression/test-model/Github1487/model.tal` | `(i, k)` | I `inv` | 1 (measured) | No: the hidden variables never change after `init`, so each view value has one state (256 states) | No |
| `tests/tlc-regression/test-model/LazySetPredDiskStateQueue/model.tal` | `(w, i, k)`, hides v | I `holds` | 1 | No: v never changes (same reason) | No |
| `tests/tlc-regression/test-model/LazySetPredDiskStateQueue__b/model.tal` | same | I `violated` (expect Counterexample) | 1 | No (same reason); measured Counterexample | No |
| `tests/tlc-regression/test-model/LazyValueDiskStateQueue/model.tal` | `(i, k)` | I `inv_s`, `inv_f` | 2 | No (same reason) | No |

Also: 3 Rust test sources build a spec with `view` in a string
(`src/explore/repeated_work_audit_tests.rs:191`, `tests/it/lsp.rs:382`,
`tests/it/native/spec_clauses.rs:313` and `:338`); they test counts and errors, not
verdicts against a model without the view. Not examined further.

## Q8. What a user is told today

Read; the report lines were also seen in the runs above.

- Native and TLC reports: no line about the view. Native prints a line only for a
  constraint (`src/explore/checking.rs:344-350`); TLC prints only
  `constraint NAME: applied (...)` (`src/trace/report_jobs.rs:86-98`). Nothing marks a
  trace step that goes to a kept state.
- Z3 and Apalache: `view NAME: not applied (bounded search does not merge states)`
  (`src/symbolic/mod.rs:377-389`, `src/trace/report_jobs.rs:100-112`).
- Check warnings (`src/check/view_warnings.rs`), kind `view_hides_state`, three forms:
  - `P reads S, which view V hides: the search keeps one state of each view value, so
    the result can depend on the order of the search` (help: `add S to view V, or
    remove it from this property`);
  - `a guard of A reads S, which view V hides: ... so the steps that it takes can
    depend on the order of the search`;
  - `a write to T in A reads S, which view V hides: ... so the value of this write can
    depend on the order of the search`.
  They fire only when a state variable is read and not read by the view. They do not
  fire for a view that reads a variable but is not one-to-one on it (`merge_count.tal`:
  no warning; 7 of the 8 property jobs of its two view specs give a verdict that is not
  true of the model).
- Docs (not edited; quoted from the worktree):
  - `docs/reference/semantics.md:18-19`: "`view v` uses equality of the derived value
    `v` as the visited-state key." Lines 28-30: "Native and TLC use the same
    constrained graph for safety and temporal jobs. Apalache and Z3 can therefore find
    a bounded counterexample that native or TLC misses because a view merged two
    states."
  - `docs/reference/language.md:1305-1313`: "`view name` names one `derived` value;
    states with equal view values count as the same state." (and the rules on
    `symmetric` and a constant view).
  - `docs/learn/scale-up-a-model.mdx`: "A view is an abstraction: it can hide a
    difference that a property needs."
  - `docs/reference/report-format.md:96`: "A view or symmetry quotient uses the
    representatives from that check." (the `--graph` export).
  - `docs/reference/cli.md:221-225`: the three clause lines, "the view line is used by
    Apalache and Z3".
  No page says that a counterexample trace under a view can show a step that the model
  cannot take, that a temporal Counterexample under a view can be a run that the model
  does not have, or that `--deterministic` can change a verdict under a view.
- Design note on the ports: "Such a run may find a
  counterexample that TLC with the view misses, because TLC continues from only one of
  two states with the same view." ("Such a run" is a bounded Apalache or Z3 run, which
  does not apply the view, lines 72-77.)
