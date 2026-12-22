# TALIA refinement model: `refines`

Revision: the first repair (finding 1), plus the second repair (findings 2,
3, 4, 9). Model: `refine.tal`. Runner: `run_checks.sh`. Repros on the real
binary: `repros/` (`repros/run.sh` runs one model on native, TLC and Z3).

The model has the form of `../liveness/`: `init` chooses a small concrete graph,
a mapping, a small abstract model and one fair clause. `compute` runs the pure
functions once and stores the results. The invariants compare the results with
a brute-force definition over all lassos.

## The definition

Sources: `docs/reference/language.md` (`refines`),
`docs/reference/semantics.md` (temporal properties and fairness).

C refines A under the mapping f when these hold:

1. Init: each initial state s of C has f(s) in Init(A).
2. Step or stutter: for each reachable step s -> s' of C, f(s) -> f(s') is a step of
   Step(A), or f(s') = f(s) on every state of A.
3. Fairness: each behavior of C that meets the fair clauses of C (behaviors may
   stutter) meets each fair clause of A after the mapping:
   - `fair t on (F)` is WF_F(t /\ Step(A)): if ENABLED <<t /\ Step(A)>>_F holds from
     some point on, a step of <<t /\ Step(A)>>_F occurs infinitely often.
   - `strong fair t on (F)` is SF_F(t /\ Step(A)): the same with "infinitely often"
     for ENABLED.
   - `t` is the action as the step takes it: a guard on the path
     of the step to `t` counts.
   - No `on`: F is every state of A.
   - `fair t(v)` is one instance. `fair t` with parameters is one clause for each
     instance of `t` in the step of A (`resolve/fairness.rs`, `find_instances`).
4. Temporal properties of A are not part of `refines`: a mapped instance's
   properties are separate jobs (`sequential.nonneg`), not modeled here.

Each `refines` makes two jobs: `a` (points 1 and 2) and `a.fairness` (point 3).

## Where the design and the code differ (findings)

1. Native strong fairness took one accepted component and then asked if it held an
   enabled state (`refinement_check.rs`, both paths). A run that stays in another
   component was never tried: false Holds. Fixed in the first repair (`recurring` passed to
   `accepting_component_with_conditions`). Repro: `repros/sf_first_component/`.
   The second liveness self-model found it too; see M10.
2. TLC reported a failed refinement step as ToolError, not Counterexample. TLC names
   the failed action property by its place in the abstract module ("Action property
   line 31, col 24 to line 31, col 36 of module TaliaRefinementModule_a is
   violated"), and `tlc_output.rs:action_property_named` looked for the operator
   name. Fixed in the second repair: `step_violation` also takes that message for a job of
   kind `refinement`. Repro: `repros/no_abstract_step/` (plain and indexed): `a`
   is a Counterexample with the trace (init, jump) on native, TLC and Z3.
3. The fairness job was not the same job on the engines. On TLC it checked the
   whole abstract spec `A!spec_main` (Init, `[][Next]_vars` and the fair clauses),
   so it failed when the safety failed. Fixed in the second repair as the refinement design says:
   `print/module.rs` makes the job `A!TaliaFairness_spec` (plain) and
   `\A i \in D : A(i)!TaliaFairness_spec` (indexed), the fair clauses only. When
   safety holds the two forms give the same verdict; when it fails, TLC now shows
   `a` Counterexample and `a.fairness` with its own verdict (Holds in the repro),
   as native and Z3 do.
4. The native trace of a fairness failure was not always a behavior of C: a path
   to one state of the component and a stutter there for ever, also when a fair
   clause of C is enabled there. Fixed in the second repair: `refinement_check.rs` builds the
   product with one edge per graph edge, a breadth-first tree from the initial
   states (`breadth_first_tree`), and takes the loop from
   `lasso::lasso_edges_with_conditions` (`fair_counterexample`, both paths), as
   ordinary temporal jobs do. Repros: `repros/trace_stutter/` (now "flip, flip,
   loops to step 0"), `repros/symmetric/model_trace.tal`.
5. Native and Z3 test a step of `t` without `/\ Step(A)` (the helper
   `fair_action`). This equals TLA+ when point 2 holds. It differs only on a run
   that already fails point 2.
6. Native and Z3 report a ToolError or a compile error where TLC gives a verdict
   when they cannot list the instances of `fair t` (not fixed; the reference docs
   do not name these limits). Repros in `repros/fair_values_limits/`:
   - pattern binder (`model_pattern.tal`): native ToolError "cannot find the
     parameter values of fair a.t: the abstract step does not show each instance
     of this action; write the instances as fair action(args)"; Z3 ToolError
     "mapped refinement fairness values is missing" (internal wording); TLC Holds.
   - a choose domain that reads state (`model_state.tal`): the same compile error
     on all engines ("cannot infer parameter domains for t from the step
     choices ...").
   - indexed instance (`model_indexed.tal`): native and TLC Holds; Z3 ToolError
     "Z3 cannot find the parameter values of fair on an indexed instance; write the
     instances as fair action(args)".
7. The refinement design said Z3 reports abstract fairness as not supported. Z3 checks it with
   a bounded lasso since a later change. The design now says so (the second repair).
8. The files `src/explore/refinements.rs` and `src/backend/lower/refinements.rs` sound related.
   Both are about range refinements of types (`state x: 0..3`), not about `refines`.
9. An abstract module with its own instance and a fair clause did not compile on
   any engine: `fair_path.rs:emit_step_accepts` named the next value of state
   `inner__value` `talia_next_inner__value`, and the function of action
   `inner__bump` `..._inner__bump`; a declared name may not hold `__`. Fixed in
   the second repair (the names are `{position}_{name}` with `__` as `_`). Repro:
   `repros/fair_values_limits/model_nested.tal`: Holds, Holds on native, TLC, Z3.
10. A step invariant of a mapped instance that the spec expects
    (`expect Holds for a.by_one`) was a TLC ToolError "The property def_a__by_one
    is not correctly defined." Native Holds, Z3 no violation. Cause:
    `lower/module.rs` keeps an action-level mapped property raw (C28: it is used
    as a predicate inside concrete step invariants), and `plan/jobs.rs` made the
    job `PROPERTY def_a__by_one` of that raw action formula, an action-level
    formula that TLC does not take as a property. On Apalache the same job ran
    `--inv=def_a__by_one` with no `\/ UNCHANGED vars`. Apalache checks an action
    invariant only after a step that changes a state the invariant reads, so a
    failing step that leaves the mapped state as it is was never checked:
    BoundedHolds where native and Z3 give a Counterexample
    (`tests/fixtures/refinement/mapped_step/frame.tal`). Fixed: the job checks
    `TaliaStepProperty_def_a__by_one`, `[][UNCHANGED vars \/ def_a__by_one]_vars`
    on TLC and `def_a__by_one \/ UNCHANGED vars` on Apalache
    (`lower/step_properties.rs`); `def_a__by_one` stays raw. Tests:
    `refinement_jobs/mapped_step.rs`. Repro: `repros/mapped_props/`.
11. `inst a[i in ids]` with `const ids = 1..2` is rejected ("indexed instance
    domain must be a finite param set, enum, or range"); `a[i in 1..2]` works. A
    usability gap, not a wrong result.

## Modeled Rust functions

The definition (`def_*`) is TLC's meaning: TLC checks the abstract module through
`INSTANCE` with its own lowering (`print/module.rs`: `A!TaliaSafety`, `A!spec_main`).
Native and Z3 share the generated helpers (safety relations, fair guard, fair
action, fair values); their graph checks differ, so the model has one function for
each.

| Rust file | Function | Model | Engines |
| --- | --- | --- | --- |
| `src/explore/search_setup.rs` (202-240) | the init check of a `refinement` job | `refinement_init_ok` | native, Z3 |
| `src/modules/guards.rs` | `relation_for_init` | `refinement_init_ok` | native, Z3 |
| `src/modules/mapped/properties.rs` | `emit_properties` (step or stutter) | `refinement_step_ok`, `stutter_rel` | native, Z3 |
| `src/modules/relations.rs` | `relation_for_statements`, `relation_for_update_set` | `relation_for_statements` | native, Z3 |
| `src/modules/mapped/fair_values.rs` | `emit_fair_values`, `fair_values` | `fair_values` | native, Z3 |
| `src/explore/liveness/refinement_conditions.rs` | `refinement_fair_conditions`, `fair_values` | `refinement_fair_conditions` | native |
| `src/symbolic/encode/temporal/refinement_fairness.rs` | `refinement_fair_instances`, `fair_value_instances` | `refinement_fair_conditions` | Z3 |
| `src/modules/mapped/fairness.rs` | `emit_framed_fairness` (guard, fair action, frame) | `refinement_guard_enabled`, `refinement_edge_matches`, `nat_frame` | native, Z3 |
| `src/modules/guards.rs` | `framed_guard_for_statements` | `refinement_guard_enabled` | native, Z3 |
| `src/modules/relations.rs` | `frame_change_for_updates` | `changed` in `refinement_guard_enabled` | native, Z3 |
| `src/modules/mapped/fair_path.rs` | `emit_step_accepts`, `StepPath::statements` | `step_accepts` | native, Z3 |
| `src/explore/liveness/refinement_conditions.rs` | `refinement_guard_enabled`, `refinement_edge_matches` | same names | native |
| `src/explore/liveness/refinement_check.rs` | `refinement_fairness_counterexample` (plain path) | `prod`, `accepted`, `picked`, `cond_violated`, `nat_fair` | native |
| `src/explore/liveness/refinement_check.rs` | `annotated_refinement_fairness_counterexample` (symmetry path: the annotated quotient, lifted) | `orbit_rep`, `lcs`, `lstep`, `lgo`, `lifted_all`, `lreached`, `ledges`, `pverts`, `pedges`, `cv`, `conc` | native |
| `src/explore/liveness/refinement_check.rs` | `breadth_first_tree`, `min_by_key` on the distance of a component | `dist_from`, `pdist`, `comp_key`, `first_min` | native |
| `src/explore/liveness/refinement_check.rs`, `lasso.rs` | `fair_counterexample`, `lasso_edges_with_conditions`, `counterexample_trace` | `lasso_real` (what the loop needs, not how it is built), `trace_ok` | native |
| `src/explore/liveness/acceptance.rs` | `accepting_component_with_conditions` (no property clause) | `accept` | native |
| `src/explore/liveness/components.rs` | `strongly_connected`, `has_cycle`, `enabled`, `edge_matches` | `strongly_connected`, `dfs`, `emit`, `has_cycle`, `cen` | native |
| `src/explore/search_setup.rs` | `finish` (a stutter at each state) | `edges` | native |
| `src/symbolic/encode/temporal/refinement_fairness.rs` | `define_refinement_fairness`, `assert_refinement_unfair` | `z3_viol`, `z3_fair` | Z3 |
| `src/backend/print/module.rs` | the `TaliaRefinement*` operators; the fairness job `TaliaFairness_spec` | `def_*` | TLC |

## The abstract model of the bound

Abstract state a = 2x + y, x and y in 0..1, init (0, 0). `t(k)` flips x (k = 1) or
y (k = 2) under an inner guard (`gt_set`: all, x = 0, y = 0, a = 0, x = 1; the last
one is not enabled at the abstract init), and can have a
branch that changes nothing (`nc`). The step is `choose k in K { gated(k) }` with an
outer guard (`go_set`: all, x = 0, y = 1) and a second path (`uset_of`: none, the
effect of `t(1)` everywhere, back to 0 everywhere). K is {1} or {1, 2}. The clause
is `fair t` or `fair t(1)`, WF or SF, with no `on` or `on (x)`.

These choices give each class to be checked: the safety step check and init (any
mapping), a stutter (two concrete states with one image), a concrete step with no
abstract step, an abstract instance that the concrete model never names (K = {1, 2}
and a concrete model that never flips y), a step of `t` that does not change the
frame (`nc`, or `t(2)` under `on (x)`), WF and SF, and an outer guard on the path to
`t` (`go_set`, with the second path that has the effect of `t`).

## Bounds

- 2 or 3 concrete states; state 0 is initial. Any set of edges between distinct
  states; a stutter at each state.
- Any mapping to the 4 abstract states (f(0) = 0 in the fairness scenarios).
- Concrete fairness: none, WF(c) or SF(c), where c is a set of edges (any subset,
  or every edge with `cact_all`).
- One abstract clause per configuration.
- `safe_only`: the fairness scenarios keep the graphs whose safety holds by the
  definition (the fairness invariants read only those).
- Symmetry (`sym`): 3 states, the permutation swaps states 1 and 2; the graph, the
  concrete fair edges and the mapping are invariant under it (f(1) = f(2)). The
  search stores states 0 and 1; a lifted vertex is (stored state, permutation).

## Reductions, and why each is sound

- One concrete graph state per model state, and state ids by number, not by BFS.
  Tarjan's order (it sets which component the old code took) uses this numbering
  and takes the edges of a state by target, then the stutter. The real order is the
  order of the step's transitions; repro `sf_first_component` shows both orders.
- Components: mutual reachability for the members; the order of emission is the
  order in which the root ends in the walk. A root ends after each member of its
  component, so the root is the member that ends last.
- A component lists its members in reverse order of discovery, as Tarjan pops
  its stack (`components.rs`, both branches).
- The action predicate `t(k)` is a set of pairs. This is what
  `relation_for_statements` builds: each path of `t` with its guards, its writes, and
  the other states unchanged.
- The values of `fair t` from the concrete clauses (M1) are the fixed set {1}: the
  old code took the arguments of the concrete fair clauses with the same arity.
- Z3: the bound of 12 steps covers each lasso of 3 states, so the model reads every
  lasso.

## Results

Release binary of this tree (the second repair) on a cloud machine, native and TLC at 4
workers, TLC with 4 GB. A state count is 2 x the configurations (one state before
`compute`, one after). TLC gave the same count as native in each scenario.

| Scenario | Bound | Native states | TLC states | Result |
| --- | --- | --- | --- | --- |
| `two_safety` | 2 states, every mapping, every abstract choice but frame and clause | 23,040 | 23,040 | all hold |
| `three_safety` | 3 states, f(0) = 0, guards and second paths, K = {1, 2} | 92,160 | 92,160 | all hold |
| `two_wf` | 2 states, safe graphs, every abstract choice, WF | 16,832 | 16,832 | all hold |
| `two_sf` | the same, SF | 16,832 | 16,832 | all hold |
| `two_wf_cwf` | WF, concrete WF(c), c any subset | 32,896 | 32,896 | all hold |
| `two_sf_cwf` | SF, concrete WF(c) | 32,896 | 32,896 | all hold |
| `two_wf_csf` | WF, concrete SF(c) | 32,896 | 32,896 | all hold |
| `two_sf_csf` | SF, concrete SF(c) | 32,896 | 32,896 | all hold |
| `three_wf` | 3 states, `fair t(1)`, guards and second paths, WF | 40,304 | 40,304 | all hold |
| `three_sf` | the same, SF | 40,304 | 40,304 | all hold |
| `three_wf_cwf` | the same, WF, concrete WF on every edge | 40,304 | 40,304 | all hold |
| `three_sf_csf` | the same, SF, concrete SF on every edge | 40,304 | 40,304 | all hold |
| `three_frames_sf` | 3 states, SF, K = {1, 2}, both frames, no-change branch | 54,576 | 54,576 | all hold |
| `sym_wf` | 3 symmetric states, every abstract choice, WF | 33,664 | 33,664 | all hold |
| `sym_sf` | the same, SF | 33,664 | 33,664 | all hold |
| `sym_wf_cwf` | the same, WF, concrete WF(c) | 98,688 | 98,688 | all hold |
| `sym_sf_csf` | the same, SF, concrete SF(c) | 98,688 | 98,688 | all hold |

`safe_agrees`, `fair_agrees`, `z3_agrees` and `trace_real` hold in all 17
scenarios, and every coverage `reach` is found. Before the second repair, `trace_real`
(then: the stutter state is a counterexample) failed in each scenario with
concrete fairness (finding 4).

### Mutations

Native and TLC (`run_checks.sh mut`, `tlcmut`) give the same result in each.

| Id | Seeded fault | Scenario | Caught by |
| --- | --- | --- | --- |
| M1 | before the first fix: the values of `fair t` come from the concrete fair clauses | `m1` | `fair_agrees`, `z3_agrees` |
| M2 | before the first fix: a step of `t` that does not change the frame counts | `m2` | `fair_agrees`, `z3_agrees` |
| M3 | before the second fix: the fair guard has no step test | `m3` | `fair_agrees`, `z3_agrees` |
| M4 | WF used for SF | `m4` | `fair_agrees` |
| M5 | a dropped mapping: the safety relations leave state y out | `m5` | `safe_agrees` |
| M6 | no stutter case in the step property | `m6` | `safe_agrees` |
| M7 | a dropped variable in the frame of a clause with no `on` | `m7` | `fair_agrees`, `z3_agrees` |
| M8 | the concrete fair clauses are left out of the refinement check | `m8` | `fair_agrees`, `trace_real` |
| M9 | strong fairness without the `recurring` rule, the stutter trace: the code before the first repair | `m9`, `m9_three`, `m9_sym` | `fair_agrees` (all three), `trace_real` (`m9`, `m9_sym`) |
| M10 | the fix of the second liveness self-model (below) | `m10_two_sf`, `m10_two_sf_cwf`, `m10_two_sf_csf` | `trace_real` |
| M10 | the same | `m10_three_sf`, `m10_three_frames_sf`, `m10_sym_sf` | not caught: equal verdicts, and there its stutter trace is real |
| M11 | the trace of the first repair: a stutter at the first enabled member (strong) or at the first member | `m11_two_wf_cwf`, `m11_sym_wf_cwf` | `trace_real` |
| M11 | the same | `m11_two_sf` | not caught: with no concrete fairness a stutter at an enabled state is a real counterexample |

`m9_three` and `m9_sym` are caught since the second repair added the guard x = 1 (`gt_set`
4): before, `t` was enabled at the abstract init in each choice, so the nearest
component always held an enabled state. M1, M4 and M7 need concrete fairness:
without it, a stutter at an enabled state breaks every clause at once.

### M10: the fix of the second liveness self-model

The second liveness self-model fixed finding 1 in another way: under strong fairness, an enabled
state has distance 0 and the others 1, so `min_by_key` takes a fair component
with an enabled state if there is one; the trace state stays `component[0]`.
The verdicts are equal on every graph, not only in the bound: each state has its
stutter in the strong product, and a stutter never changes the frame, so it is
never removed as a step of `t`. A component holds an enabled state exactly when it
has an edge from an enabled state. The traces differ: with M10 the stutter can be
at a state where `t` is not enabled, which is no counterexample for strong
fairness. Smallest case: `repros/wf_sf/model_strong_on.tal`.

## Repros on the real binary

Release binary of this tree (the second repair); TLC 1.7.4 at 1 worker; Z3 with
`--length 12`. Pairs are (`a`, `a.fairness`). Z3 "no violation" is "bounded to
length 12: no violation".

| Class | Model | Expected | Native | TLC | Z3 |
| --- | --- | --- | --- | --- | --- |
| safety step | `safety_step/model.tal` | Holds | Holds | Holds | no violation |
| stutter | `stutter/model.tal` | Holds | Holds | Holds | no violation |
| no abstract step | `no_abstract_step/model.tal` | Counterexample, Holds | Counterexample, Holds | Counterexample (trace init, jump), Holds; before the second repair: ToolError, ToolError | Counterexample, no violation |
| the same, indexed | `no_abstract_step/model_indexed.tal` | Counterexample, Holds | Counterexample, Holds | Counterexample, Holds | Counterexample, no violation |
| unnamed values | `unnamed_values/model.tal` | Holds, Counterexample | Holds, Counterexample | Holds, Counterexample | no violation, Counterexample |
| no frame change | `no_frame_change/model.tal` | Holds, Counterexample | Holds, Counterexample | Holds, Counterexample | no violation, Counterexample |
| WF | `wf_sf/model_weak.tal` | Holds, Holds | Holds, Holds | Holds, Holds | no violation, no violation |
| SF | `wf_sf/model_strong.tal` | Holds, Counterexample | Holds, Counterexample | Holds, Counterexample | no violation, Counterexample |
| outer guard | `outer_guard/model.tal` | Holds, Holds | Holds, Holds | Holds, Holds | no violation, no violation |
| SF, two end components | `sf_first_component/model.tal` | Holds, Counterexample | Holds, Counterexample (before the first repair: **Holds**) | Holds, Counterexample | no violation, Counterexample |
| the same, step order swapped | `sf_first_component/model_swapped.tal` | Holds, Counterexample | Holds, Counterexample | Holds, Counterexample | no violation, Counterexample |
| the same, WF | `sf_first_component/model_weak.tal` | Holds, Counterexample | Holds, Counterexample | Holds, Counterexample | no violation, Counterexample |
| SF trace state | `wf_sf/model_strong_on.tal` | Holds, Counterexample at cg true | Holds, Counterexample at cg true | Holds, Counterexample | no violation, Counterexample |
| trace under concrete fairness | `trace_stutter/model.tal` | Holds, Counterexample with a fair run | Holds, Counterexample: flip, flip, loops to step 0 (before the second repair: a stutter at c = 1) | Holds, Counterexample | no violation, Counterexample (loops) |
| symmetry, SF, component not nearest | `symmetric/model.tal`, `model_plain.tal`, `model_fair.tal` | Holds, Counterexample | Holds, Counterexample (loop at x = 2) | Holds, Counterexample | no violation, Counterexample |
| symmetry, trace | `symmetric/model_trace.tal` | Holds, Counterexample; the loop flips c | Holds, Counterexample; the loop flips c | Holds, Counterexample | no violation, Counterexample |
| mapped properties | `mapped_props/model.tal` | `a.small`, `a.stays_low` fail, `a.by_one` holds | as expected | as expected (before the fix of finding 10: `a.by_one` **ToolError**) | as expected (`a.by_one` no violation) |
| fair values limits | `fair_values_limits/` | see finding 6 | | | |
| nested instance | `fair_values_limits/model_nested.tal` | Holds, Holds | Holds, Holds (before: compile error, finding 9) | Holds, Holds | no violation, no violation |

Tests on the real code: `tests/it/modules/refinement_jobs.rs` (the traces of
`trace_stutter`, `wf_sf`, `sf_first_component`, `symmetric`; the nested instance)
and `refinement_jobs/tool_tlc.rs` (finding 2 with fixture
`tests/fixtures/refinement/step_mismatch/`); the first repair:
`component_regressions()` in `tests/it/modules/fair_matrix/listed.rs`.

## What the model leaves out

- How `lasso_edges_with_conditions` builds the loop: the model states what a
  real counterexample loop needs (`lasso_real`: the concrete fair clause is met,
  the abstract clause is broken, no step of `t` on the loop) and checks that the
  picked component has it. The tests in `refinement_jobs.rs` check real traces.
- Tarjan's order of the real code (the model numbers states; see Reductions).
- Indexed mapped instances, nested instances, action groups, `let`, patterns, and
  more than one fair clause of A or C (repros only, no model).
- Symmetry groups larger than one swap of two states.
- The building of the helper expressions from the abstract syntax tree
  (`Rewriter`, `UpdatePaths`, more than 1,000 paths). The model takes their meaning.
- Constraints and stopped states, timeouts, deadlock in the concrete model.
- The trace decoder and the JSON report.
- Mapped properties as jobs (finding 10 is from repros and fixtures).
- Apalache.
