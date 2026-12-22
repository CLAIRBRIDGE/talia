# TALIA liveness models: the default path

Revision: main after the self-model refinement merge. The models of
`algorithm_a.tal` and `symmetry.tal` were made earlier; no file they model
changed since (the change in `src/explore/liveness`
touches only `refinement_check.rs`, `lifted.rs`, `mod.rs` and a `#[cfg(test)]` in
`acceptance.rs`). `refinement.tal` models `refinement_check.rs`.
Models: `algorithm_a.tal`, `refinement.tal`, `symmetry.tal`. Runner: `run_checks.sh`.
Repros on the real binary: `repros/`.

Each model has the same form. The graph is the model state, pure functions
compute the verdicts, and an invariant compares them with a definition. `init`
chooses a graph, labels and a property shape. `compute` runs once and stores the
results. The invariants read the stored results. A state count is 2 x the graph
configurations (one state before `compute`, one after).

## Findings

1. **False Holds: abstract strong fairness in `refines`** (fixed).
   `refinement_fairness_counterexample` builds the graph without the steps of the
   abstract action and asks `accepting_component` for a fair component. That call
   returns one component: the one of the smallest distance. With strong fairness
   the result is a counterexample only if that component has a state where the
   action is enabled. Another fair component with an enabled state was never
   looked at. In the plain check every distance is 0, so the first component in
   Tarjan order wins; on the annotated quotient the nearest one wins.
   Repros: `repros/sf_refinement` (plain) and `repros/sf_refinement_symmetric`
   (quotient). Before the fix native gives Holds, TLC gives Counterexample (the
   stutter at x = 0). The weak control `repros/wf_refinement` gives
   Counterexample on both. The kept fix (found also by the
   refinement self-model) passes `recurring`, an edge from an enabled state, to
   `accepting_component_with_conditions` for a strong clause, so a component
   without an enabled state is dropped before the fairness checks, and the trace
   starts at the first enabled member. The first fix (distance 0 at the
   enabled states, 1 elsewhere) is `fix = 1` in `refinement.tal`. Both fixes give
   the same verdict on every graph: each state has its stutter, which is never a
   step of the abstract action, so a component has an internal edge from an
   enabled state exactly when it has an enabled state; the recurring check drops
   the other components, which the distance only puts last, and the
   decomposition of the components with an enabled state is the same. The fix-1
   trace stays at `component[0]`, which need not be enabled. Test:
   `tests/it/native/refinement_fairness.rs`. Model: `refinement.tal` (`fix = 2`
   is the code), mutation M30 is the code before the fix.
2. **The trace of a `refines` fairness counterexample was not always a real
   lasso** (fixed by the refinement self-model work). Before that fix the plain
   check reported the BFS path to `component[0]` and `TraceEnd::Loop` at its last
   step, so the trace stayed in that state forever. That run can break the
   concrete fairness, and with strong fairness `component[0]` need not be a state
   where the action is enabled. The annotated check took the stutter at the start
   in `component_cycle`, so the concrete fairness could fail there too. The
   verdict was right. After the fix both checks call `fair_counterexample`: the
   prefix is the breadth-first tree path over all graph edges, and the cycle is
   `lasso_edges_with_conditions` on the kept adjacency (the recurring edge for a
   strong clause, then each concrete fair condition, then back to the start).
   Repro: `repros/refinement_trace` (`fair flip`). At the old build and the fixed build
   native shows x 0 -> 1, then "loops to step 1", a run that never flips again;
   TLC loops 0 -> 1 -> 0. Model: property `r_trace` of `refinement.tal`, which
   models the trace after the fix; `refinement_trace_fix1_spec` keeps the old
   trace (fix 1) and fails.

## Properties

| Model | Name | Claim |
| --- | --- | --- |
| `algorithm_a.tal` | `a_agrees` | The default path gives the verdict of the definition. |
| `algorithm_a.tal` | `a_lasso` | Each lasso of the default path is real: a walk from an initial state, a closed cycle, fair for every fair action, and it satisfies a disjunct of the negated property. |
| `algorithm_a.tal` | `paths_agree`, `other_lassos` | The fallback form and `--disable-opt liveness-acceptance` give the same verdict and real lassos. |
| `algorithm_a.tal` | `cover_*` | With `cover = 1`, the scenario uses rule (2), rule (3), the fallback and a failed canonical prefix. With `cover = 2`, the fallback finds a counterexample on one graph and gives Holds on another. |
| `refinement.tal` | `r_agrees` | For each fair component that the search may return, the verdict of `refines` fairness is the verdict of the definition. |
| `refinement.tal` | `r_trace` | The reported trace is a real lasso: the cycle is closed at its start, uses only kept edges inside the component, meets the concrete fairness and breaks the abstract clause. The prefix is real because every state is reachable. |
| `symmetry.tal` | `s_agrees` | When the code uses the annotated quotient, its verdict is the verdict of the definition on the full graph. |
| `symmetry.tal` | `s_lasso` | The quotient lasso, decoded to concrete states and repeated until the coordinate returns, is a real lasso of the full graph. |
| all | `*_holds`, `*_fails`, `both_verdicts_*` | The scenario has graphs with each verdict. |

## Bounds

`algorithm_a.tal`:

- 2 or 3 graph states. One raw edge per ordered pair of distinct states. A
  stutter at every state.
- Up to three fair actions a0, a1, a2 (`fairs`, in spec order, each fair or
  strong fair). Each action is any subset of the raw edges. With `part`, a1 is
  the raw edges outside a0 (each edge is in exactly one action). The step atoms
  read a0.
- Label sets p1, q1, p2, q2, r, read only by the shapes that use them.
- Initial set {0}, or every nonempty set (`multi_init`).
- 25 property shapes, in `dnf()`: `[]<>x`, `<>[]x`, `<>x`, `[]x` over state and
  step atoms, one or two leads-to clauses, `<>(p && []~q)`, and conjunctions and
  disjunctions of these.

`refinement.tal`:

- 2 or 3 graph states, every state reachable from state 0.
- Up to two concrete fair actions (`cf`), each any subset of the raw edges.
- One abstract clause (`strong`): the states where the mapped action is enabled
  (any set) and the edges that are a mapped step of it (any set of raw edges that
  leave an enabled state).

`symmetry.tal`:

- Concrete states 0 (no owner), 1, 2, 3 (owner W1, W2, W3), and with `five` the
  state 4 (done). The group is every permutation of the workers (6), in the order
  of `symmetry.rs:permutations`. Each graph is a union of edge orbits: 8 graphs
  with 4 states, 128 with 5.
- Labels closed under the group: `p_i` by 4 bits (at state 0, at owner i, at
  another owner, at state 4) and the symmetric `r` by 3 bits.
- Fairness: the family `act(w)` for every worker w, fair or strong fair, by a set
  of edge types relative to w (0 -> w, w -> 0, w -> other, other -> w, w -> 4);
  a direct fair action whose edges are a union of orbits; or `act(W1)` alone
  (`one`, not symmetric).
- Initial set: {0}, {1, 2, 3} or all four; with `five` only {0}. The stored representative of the
  worker orbit is W(`rw` + 1).
- Shapes: all i: `[]<>p_i`, `<>[]p_i`, `[]<>p_i or <>[]r`, `[]<>p_i and []<>r`,
  `[]<><<act(i)>>`; `<>[]r` (no index); `[]<>p_W1` (fixed index, not symmetric).

## Reductions, and why each is sound

- A raw self-loop is left out. It changes no state, so it reads as a stutter.
- `pending` in `expand` is a set, not a stack. Each formula expands once and the
  contradiction test is symmetric, so the key set does not depend on the order.
- A root `And` is the set of its clauses. Reduced keys drop `And` in the code too.
- Path 2 checks each disjunct alone. In the code the root holds an `Or`, whose
  expansion is the union of the keys of its sides. The verdict is the same.
- SCCs are mutual reachability, not Tarjan. The set of SCCs is the same.
- The product BFS uses one order (`rev` gives a second one). A tie in
  `min_by_key` or in `.find` takes the smallest vertex.
- `refinement.tal` does not model the order of the components. Every component
  of the smallest key may be returned, and `r_agrees` must hold for each. This is
  stronger than one fixed order.
- `disjoint`: a state in p and q answers its own trigger on each out edge, so it
  acts as a state outside p. Two-state scenarios without `disjoint` keep overlap.
- The definition of `algorithm_a.tal` sums a walk as one bit per clause that
  reads the prefix: seen for `<>x`, pending for leads-to. `[]x` cuts the walk.
  This is exact because each clause reads the prefix only through that bit.
  `a_lasso` reads the real positions and does not use the bits.
- The definition of `symmetry.tal` searches state sets V, not edge sets. Its
  shapes have only `[]<>x` and `<>[]x` clauses. For a set V, take E(V), the edges
  inside V on which every `<>[]x` atom holds. Any lasso cycle with states V that
  meets every `<>[]x` uses only edges of E(V). E(V) has the same states, takes at
  least the same fair edges and hits at least the same `[]<>x` atoms, and the
  enabled states do not change. So a violating lasso with states V exists if and
  only if E(V) is strongly connected over V and violates. `s_lasso` checks the
  decoded lasso position by position and does not use this.
- `refinement.tal` keeps only graphs where every state is reachable: the search
  stores only reachable states, and the check reads every stored state.
- In `refinement.tal` a mapped step of the abstract action leaves only a state
  where the action is enabled; the abstract step relation implies this.
- In `symmetry.tal` the labels, the graph and the fair family are closed under
  the group, as the compiler requires of a `symmetric` spec (constructor names
  are rejected, a rule of the symmetry check rejects order reads). Properties and fairness
  that are not symmetric are the shapes and the `one` mode that the code refuses.

## Modeled Rust functions

| File | Function | Model |
| --- | --- | --- |
| `src/explore/liveness/acceptance_conditions.rs` | `acceptance_disjuncts` | `dnf`, `root_of`, `disjunct` |
| `src/explore/liveness/acceptance_conditions.rs` | `without_responses` | `root_of` path 1 |
| `src/explore/liveness/acceptance_conditions.rs` | `holds` | `hold_a` |
| `src/explore/liveness/acceptance_conditions.rs` | `restrict` | `p_restrict` |
| `src/explore/liveness/acceptance_conditions.rs` | `responses` | `trig_of`, `ans_of`, `hold_a` |
| `src/explore/liveness/acceptance.rs` | `accepting_component_with_conditions` | `scan`, `first_strong`, `dj`, `dj_deferred` (A); `scan` (R, S) |
| `src/explore/liveness/acceptance.rs` | `accepting_component_with_conditions` with `recurring` | `fair_comps`, `choices` (R) |
| `src/explore/liveness/acceptance.rs` | `answered` | `unanswered` |
| `src/explore/liveness/acceptance/prefix.rs` | `prefix_answers` | `prefix_answers` |
| `src/explore/liveness/acceptance/prefix.rs` | `canonical_prefix` | `canon_start`, `tree_path` |
| `src/explore/liveness/acceptance/prefix.rs` | `monitor` | `mon` |
| `src/explore/liveness/acceptance/prefix.rs` | `pending_after` | `pending_after` |
| `src/explore/liveness/acceptance/prefix.rs` | `clear_reach` | `clear_reach`, `mon_bfs` |
| `src/explore/liveness/acceptance/prefix.rs` | `witness_prefix` | `witness_base`, `mon_path` |
| `src/explore/liveness/acceptance/prefix.rs` | `joined_prefix` | `joined_prefix`, `join_bases`, `join_steps` |
| `src/explore/liveness/acceptance/prefix.rs` | `clearing_path` | `clearing_path` |
| `src/explore/liveness/checking.rs` | `check` | `disjunct`, `verdict` (A); `verdict`, `first_cex` (S) |
| `src/explore/liveness/checking.rs` | `check_disjunct` | `dj`, `dj_lasso` (A); `dj` (S) |
| `src/explore/liveness/checking.rs` | `residual_product` | `t_untils` |
| `src/explore/liveness/tableau.rs` | `tableau` | `t_close`, `t_lists`, `t_succ`, `t_start`, `t_untils` |
| `src/explore/liveness/tableau.rs` | `reduce` | `reduce_key` |
| `src/explore/liveness/tableau.rs` | `prune` | `prune` |
| `src/explore/liveness/tableau.rs` | `expand` | `expand` |
| `src/explore/liveness/product.rs` | `product` | `p_bfs`, `p_parents`, `p_targets`, `p_full` (A); `p_bfs`, `pw`, `tr` with the property thread (S) |
| `src/explore/liveness/atoms.rs` | `AtomValues`, `StepValues` | `hold_a` (A); `hold_p` with the index and the concrete successor (S) |
| `src/explore/liveness/components.rs` | `edge_matches` | `fair_edge` (A); `act_e`, `dir_e` (S) |
| `src/explore/liveness/components.rs` | `enabled` | `en_s`, `en_v` (A); `en` (R); `en_fam`, `en_dir` (S) |
| `src/explore/liveness/components.rs` | `strongly_connected`, `has_cycle` | `comps`, `cyclic` |
| `src/explore/liveness/components.rs` | `threaded_bad_vertices` | `threaded_bad`, `t_back`, `t_next` (S) |
| `src/explore/liveness/lasso.rs` | `lasso_edges_with_conditions` | `lasso_cycle`, `walk` (A, S); `t_items` (S) |
| `src/explore/liveness/lasso.rs` | `threaded_requirement_path` | `t_path`, `t_bfs`, `t_walk` (S) |
| `src/explore/liveness/counterexample.rs` | `annotated_counterexample_trace` | `decoded`, `rounds`, `dec` (S) |
| `src/explore/liveness/symmetry.rs` | `indexed_property`, `classify_fairness`, `symmetry_domains` | `use_quotient`, `idxs`, `threaded` (S) |
| `src/explore/liveness/quantifiers.rs` | `supports_annotated_quotient` | `use_quotient` (S) |
| `src/explore/symmetry.rs` | `from_job`, `permutations`, `transporter`, `inverse_value`, `compose` | `perms`, `tperm`, `inv`, `compose` (S) |
| `src/explore/liveness/refinement_check.rs` | `refinement_fairness_counterexample`, `fair_counterexample`, `breadth_first_tree` | `kept`, `adjacency`, `rec_ok` in `scan`, `key`, `choices`, `verdict`, `starts`, `dist`, `traces_real` (R) |
| `src/explore/liveness/lasso.rs` | `lasso_edges_with_conditions` on the refinement product | `rec_steps`, `cond_steps`, `lasso`, `shortest` (R) |
| `src/explore/liveness/formula.rs` | `step_recurrence` | formula ids 20, 21, 22 (A); 20, 21 (S) |
| `src/explore/search_setup.rs` | `finish` | `edges`, `stutters` |
| `src/explore/ordered_search.rs` | the edge of a quotient transition | `rep`, `tperm` (S) |

A: `algorithm_a.tal`. R: `refinement.tal`. S: `symmetry.tal`.

### Changes since the model revision

The changes in `src/explore/liveness` and `src/explore/search_setup.rs` since that revision:

| Change | In the model |
| --- | --- |
| `acceptance_disjuncts` lost its `leads_to` argument: the leads-to clauses are always extracted. | The model always extracted them on path 0. No change. |
| `check` lost `no_leads_to_acceptance`. Path 1 of the model is now only the fallback form. | No change. |
| `lasso.rs`: for an empty cycle the lasso takes a self-loop at the start first. | `lasso_cycle` takes `pe(start, start)` first. |
| `checking.rs:start_decision`, `stopped.rs` (new). They run only when a deadlock, a timeout or an error replaces the search, or when a constraint stops a state. | Not modeled: the bounds have none of these (see below). |
| `atoms.rs:check_inlined_requires` lost the `no-contracts` diagnostic flag. | Not modeled (inlined requires). |
| `refinement_conditions.rs:fair_values`: the arguments of an abstract `fair action` come from the abstract step. | Not modeled: `refinement.tal` has one instance. Evidence: `tests/fixtures/fair_matrix/parameter_values`. |
| `search_setup.rs`: the report graph capture. | Not read by liveness. |

No change in this list made a verdict of the old model wrong. Finding 1 was in
code that the old model did not cover.

## What the models leave out

- `FormulaStore::build` (`formula.rs`), `quantifiers.rs` beyond the decision to
  use the quotient, `merge_eventually_always`. The shapes are lowered by hand.
  `build` reads the IR: expression trees with bindings and substitutions, function
  calls, quantifier domains evaluated at build time, `<=>` with temporal sides,
  and the step forms. A model would need that expression language as data and an
  LTL evaluator on lassos; it is not in these bounds. Other evidence: the unit
  tests in `src/explore/liveness/tests.rs` (tableau acceptance), the temporal
  fixtures (`tests/fixtures/contracts/temporal_equality.tal`,
  `strong_fairness.tal`, `env_fairness.tal`, `tests/fixtures/liveness/`), the
  fairness matrix with TLC and the Lean reference, and the TLC
  parity of the ports.
- `merge_eventually_always`: the default path takes each `<>[]` clause of the
  bounds out of the tableau, so the merge reads no such clause there. Path 2 runs
  without the merge.
- Leads-to clauses and the tableau on the quotient: `symmetry.tal` has only
  `[]<>` and `<>[]` clauses, so the root is `True`. The response and prefix code
  is the same code on any product and is covered by `algorithm_a.tal`.
- Groups other than S3 on one set; two symmetric sets.
- `counterexample_trace` and the trace decoder of the plain path. The model reads
  system edges directly. It does not check the first-edge rule of
  `joined_prefix` (see M17). The annotated decoder is modeled in `symmetry.tal`.
- `start_decision`, `stopped_always`, `stopped_not_checked`,
  `constraint_stopped`, timeouts, `depends_on`, `diagnose_liveness`, the literal
  cache, and the tautology exit of `check`.
- The refinement check on the quotient (`annotated_refinement_fairness_counterexample`):
  finding 1 holds there too and has a repro and a test, but no model. Its trace
  goes through the same `fair_counterexample`; the threaded part of the lasso is
  modeled in `symmetry.tal` for temporal properties only.
- In `refinement.tal` the order of the adjacency and of the components is not
  modeled: `shortest` takes targets in ascending order and an edge by `set.min`,
  and every member of the smallest distance may be the start. `r_trace` must hold
  for any such choice of start; the path choice is fixed.
- More than one abstract clause and abstract parameter values in `refinement.tal`.

## Results and mutations

All runs are on a 16-core Linux machine, with `run_checks.sh`. Binaries:
`talia-head`, `talia-fix` (the old build with the first fix),
`talia-kept` (the old build with the three files of the fix) and `talia-final`
(the build with the fix). The models do not use `refines`, so the binaries run them the same
way. The first native, TLC and mutation passes used `talia-fix`, and their checker
limit was the default 60 s; the scenarios that hit it ran again with
`--timeout 570`. `refinement.tal`, the repros and the refinement tests ran again on
`talia-final`.

### Repros on the real binary

| Repro | `talia-head` | `talia-kept` | TLC |
| --- | --- | --- | --- |
| `sf_refinement` | Holds (false) | Counterexample, loops at x = 0 | Counterexample |
| `sf_refinement_symmetric` | Holds (false) | Counterexample, x 0 -> 1, then stutters | Counterexample |
| `wf_refinement` (control) | Counterexample | Counterexample | Counterexample |
| `refinement_trace` | Counterexample, loops at x = 1 (not fair) | the same; `talia-final`: x 0 -> 1 -> 0, loops to step 0 (fair, as TLC) | Counterexample, loops 0 -> 1 -> 0 |
| `fallback_finds` | Counterexample, fallback = 1 | the same; also with `--disable-opt liveness-acceptance` | Counterexample |
| `fallback_holds` | Holds, fallback = 1 | the same; also with `--disable-opt liveness-acceptance` | Holds |

`cargo test --test it refinement_fairness`: 7 passed, 0 failed, with the kept
files and again (the 3 new tests and 4 that were there).
On `talia-final` the two strong repros and the weak control are Counterexample on
native and TLC with the same trace.

### Model scenarios

Every row exits 0 with all properties and covers holding, unless noted. Native
and TLC counts are equal in every row that ran on both.

| Model | Scenarios (native states) | TLC |
| --- | --- | --- |
| A | `two_g0_none` 816; `two_g0_wf`, `two_g0_sf` 1,296; `two_g1_none` 2,352; `two_g1_wf`, `two_g1_sf`, `two_g1_nomemo` 4,752; `two_g2_none` 3,104; `two_g2_sf`, `two_g2_wf`, `two_g2_nomemo`, `two_g2_rev` 6,624; `two_g5_wf`, `two_g5_sf`, `two_g5_rev` 2,106 | equal (`two_g1_nomemo` with 570 s) |
| A | `two_g3_none` 19,584; `two_g3_wf_dj`, `two_g3_sf_dj`, `two_g3_nomemo` (570 s) 13,770 | not run |
| A | `two_mf_ww`, `two_mf_ws`, `two_mf_sw` 3,600; `two_mf_sws` 11,664 | equal |
| A | `two_mf_ws_g1` 4,400; `two_mf_sw_g2` 18,400 | not run |
| A | `three_g0_wf_actall` 6,144; `three_s27_sf_actall` 3,456; `three_s30_wf_actall` 10,368 | equal (`three_s30_wf_actall` with 570 s) |
| A | `three_s30_quiet`, `three_s30_sf_actall` 10,368; `three_g0_none` 27,424; `three_g0_wf`, `three_g0_sf` 69,984; `three_g1_none` 40,608; `three_s27_wf`, `three_s27_sf`, `three_s24_wf` 39,366; `three_s20_21_none` 18,432; `three_s22_23_26_none`, `three_s33_none_actall` 27,648 | not run |
| A | 570 s: `three_s30_none` 93,312; `three_s30_mi_wf_actall`, `three_s30_mi_sf_actall` 72,576 | not run |
| A | `three_mf_ws_part`, `three_mf_sw_part` 69,984; `three_mf_ss_s27_part` 39,366 | not run |
| R (`talia-final`) | `ref2_wf`, `ref2_sf` 30; `ref2_wf_c1`, `ref2_sf_c1`, `ref2_wf_c2`, `ref2_sf_c2` 96; `ref2_sf_c12` 336 | equal |
| R (`talia-final`) | `ref3_wf`, `ref3_sf` 2,938; `ref3_sf_c1`, `ref3_wf_c2`, `ref3_sf_c2` 67,456 | not run |
| R (fix 1) | `ref2_sf_fix1` 30, `ref2_sf_c1_fix1`, `ref2_sf_c2_fix1` 96, `ref2_sf_c12_fix1` 336, `ref3_sf_fix1` 2,938, `ref3_sf_c1_fix1`, `ref3_sf_c2_fix1`, `ref3_wf_c2_fix1` 67,456: `r_agrees` holds; `r_trace` fails on `ref2_sf_fix1`, `ref3_sf_c2_fix1` (the old trace) | equal on the 2-state ones |
| S | `sym4_none` 3,888; `sym4_fam_wf`, `sym4_fam_sf`, `sym4_fam_wf_rep2` 62,208; `sym4_dir_wf` 13,122 | `sym4_none`, `sym4_dir_wf`, `sym4_fam_wf` equal (570 s); `sym4_fam_sf` Timeout at 570 s (58,357 states, no property failed) |
| S | `sym4_dir_sf_fam_wf` 20,736; `sym4_plain` 9,216; `sym5_fam_sf` 8,192; `sym5_fam_wf` (570 s) 131,072 | not run |

The first TLC pass (60 s limit) timed out on `two_g1_nomemo`, `three_s30_wf_actall`,
`sym4_fam_wf`, `sym4_fam_sf` and `sym4_dir_wf`; the table gives the 570 s reruns.

### Mutations (native)

| Id | Seeded bug | Scenario | Caught by |
| --- | --- | --- | --- |
| M1, M2 | `<>[]`, `[]<>` clause dropped | `m1`, `m2` | `a_agrees`, `a_lasso`, `paths_agree`, `other_lassos` |
| M3 | leads-to clause dropped | `m3` | `a_agrees`, `a_lasso`, `paths_agree` |
| M4 | rule (2) monitor on the restricted product | `m4` | `a_agrees`, `paths_agree` |
| M5 | no fallback | `m5b` | `a_agrees` (a counterexample before the 60 s stop) |
| M6 | joined prefix does not reach C | `m6c` | evaluation error in `lasso_cycle` |
| M7, M8 | fair edge may leave the SCC; enablement on the restricted graph | `m7`, `m8` | all four |
| M10 | prune drops the smaller key | `m10` | `paths_agree` |
| M11 | reduce drops each until | `m11` | all four |
| M13 | no second decomposition without p | `m13` | `a_agrees`, `paths_agree` |
| M14 | answered q not put in the cycle | `m14` | `a_lasso` |
| M15 | canonical prefix assumed good | `m15` | `a_agrees`, `a_lasso`, `paths_agree` |
| M16 | a stutter is a `<<a>>` step (code only) | `m16` | `a_agrees`, `a_lasso`, `other_lassos` |
| M18 | rule (2) monitor starts pending | `m18b` | `a_agrees`, `paths_agree` |
| M19 | join tests only the first clause | `m19`, `m19b` | `a_agrees`, `a_lasso`, `paths_agree` |
| M20 | failed canonical prefix rejects C | `m20b` | `a_agrees`, `paths_agree` |
| M21 | no strong-fairness second decomposition | `m21b` (3 states) | `a_agrees` |
| M23 | acceptance reads only the first fair action | `m23` | `a_agrees`, `a_lasso`, `other_lassos` |
| M24 | strong fair read as fair | `m24` | `a_agrees`, `a_lasso`, `other_lassos` |
| M26 | lasso visits only the first fair action | `m26` | `a_lasso`, `other_lassos` |
| M27 | second decomposition by the first action only | `m27` | `a_agrees` |
| M30 | refinement code before the fix | `rm30` | `r_agrees` (M30–M37 again on `talia-final`: all caught) |
| M31 | weak clause keeps every edge | `rm31` | `r_agrees` |
| M32 | strong clause read as weak | `rm32` (`cf = [1]`) | `r_agrees` |
| M33 | abstract steps kept | `rm33` (`cf = [1]`) | `r_agrees` |
| M34 | concrete fairness ignored | `rm34` | `r_agrees` |
| M35 | concrete strong fair read as fair | `rm35` | `r_agrees` (67,456 states on `talia-final` with 570 s) |
| M36 | trace: no recurring step | `rm36` (2,938 states) | `r_trace` |
| M37 | trace: no concrete conditions | `rm37` (96 states) | `r_trace` |
| M41 | a fixed index accepted on the quotient | `sm41` | `s_agrees` |
| M42 | a family that does not cover the domain accepted | `sm42` | `s_agrees`, `s_lasso` |
| M43 | worker index does not follow the permutation | `sm43` | `s_agrees` |
| M44 | a disabled worker is no goal | `sm44` | `s_agrees` |
| M45 | the decoder runs the cycle once | `sm45b` (`fam = 1`) | `s_lasso` |

Not caught:

- `m5`: at that bound each fallback gives Holds; `m5b` catches M5.
- `m6`, `m6b`: no joined segment at that bound; `m6c` catches M6.
- M9 (`m9`, `m9b`): a stutter at that state gives a later q, so the verdict does
  not change at this bound.
- M17 (`m17`, `m17b`): the model has no trace decoder for the first-edge rule.
- `m18`: `m18b` catches M18.
- `m21` (2 states): `m21b` catches M21.
- M22 (`m22b`): equivalent; C has no p, so clear spreads over all of C.
- `rm32`, `rm33` with `cf = []` (first pass): equivalent there; a stutter at a
  guard state decides. With `cf = [1]` both are caught.
- M40 (`sm40`): equivalent at this bound; every transporter of S3 used here is a
  transposition, its own inverse.
- `sm45` (`fam = 0`): no threaded family, the cycle closes in one round.
- M46 (`sm46`, 6,144 states; `sm46b`, 131,072 states): not caught. Probable
  reason, not proved: the decoder repeats the cycle until the coordinate returns,
  so a worker that one round misses is served in a later round.

## algorithm_b.tal: the cycle search without the product in RAM (2026-11-14)

`algorithm_b.tal` models a definition, not Rust code: the new liveness search of
the design of the cycle search on disk (its specification, with the statements S1, F1, T1, T2, C1 to C3,
M and LS). No code of the new search exists. The reference is
today's check: `acceptance.rs:accepting_component_with_conditions` without its
prefix stage and its threaded test (function `scan`).

The form is the form of the other models: `init` chooses one product graph of one
disjunct with its facts, `compute` runs both methods once, the invariants read the
stored results. A state count is 2 x the graph configurations.

### Properties

| Name | Claim |
| --- | --- |
| `b_agrees` | ACC of the new method (the one-vertex pass and the search) is the union of today's accepted components, and "ACC or DEF not empty" is today's "accepted or deferred not empty" (statement M). |
| `b_lasso` | When ACC is not empty, the lasso from the first accepted vertex in breadth-first order is real: a path from an initial vertex, a closed cycle inside one of today's accepted components, every condition met on the cycle (statement LS). |
| `b_stack` | The search with RAM budget `budget` and the search with every stack in RAM give the same ACC, the same DEF and the same sequence of decided components, and neither runs out of fuel (statement S1). |
| `b_trim` | The bit form and the counter form (cap `cap`) of trimming give the same set: the largest subset where each vertex has a predecessor and a successor over the edges without self-loops; each trimmed vertex is a one-vertex component there (T1, T2). |
| `b_fold` | On every strongly connected set K: K is cyclic exactly when it has two vertices and is strongly connected without self-loops, or is one vertex with a self-loop; and each edge fact is on an internal edge of K exactly when it is on an internal edge without self-loops or folded into a vertex of K (F1). |
| `b_refine` | C2: when a refinement starts, every edge of E' from a kept member whose target is in L leads into the component or to a complete vertex; and a refinement level never visits a vertex outside the component that it refines. |
| `b_root` | C1 (a) and (b) at every step of the search, nested levels included: the RS positions increase and each is a root candidate on CS; each live vertex is in one block (a block ends at the next entry, at the truncation point of a running refinement, or at the top of VS); each counted edge (examined from the current frame of its live source, ended internal) has both ends in one block; the bits of each entry are the OR of the vertex facts of its block and of the edge facts of its counted edges. |
| `both_verdicts_*` | The scenario has graphs where today's check accepts and graphs where it finds nothing. |

### Bounds

- 2, 3 or 4 product vertices; at most one edge for each ordered pair, self-loops
  included; Init {0} or every nonempty set (`multi_init`).
- Edge facts: `rc` (one recurring predicate, `rec`), `an` (one leads-to answer,
  `lt`), `tk[c]` for each fair condition, and with `unres` the fact `ur`: the edge
  is only in the unrestricted product U (a persistent predicate fails on it). The
  reach pass and the lasso prefix read U; TODAY, folding, trimming and the search
  read the restricted product G. Both start from the vertices reachable in U, as
  the code does (`acceptance_conditions.rs:193-223` removes edges only). Vertex facts: `fu` (one until, `until`),
  `tr` (the leads-to trigger), `en[c]`. Each fact is any subset of the edges or
  vertices.
- Up to two fair conditions (`fairs`), each weak or strong.
- The stacks keep the top `budget` entries in RAM, the rest "on disk"; `budget = 1`
  makes almost every pop a load.
- `only` restricts the pairs that may be edges (`{}`: every pair). The `n4_two_*`
  and `m4_two_*` scenarios use the shape K = {0, 1}, D = {2, 3} with the pairs
  0 -> 1, 1 -> 0, 1 -> 2, 2 -> 3, 3 -> 2: two components with two vertices each,
  which needs n = 4.

### What the model leaves out

- OWCTY with the exact case split, the threaded test, the prefix stage (the
  canonical prefix, rules (2) and (3), the fallback), the disk formats and the
  lifted product. The specification leaves these out too.
- More than one disjunct, more than one until, recurring predicate or leads-to
  clause; more than two fair conditions.
- The order of the successors: the model takes them in pair order.
- The words W are 0 on every vertex at the start (the dense array); only L is
  searched.

### Results (native, release binary)

Every `mut = 0` row exits 0 with the seven invariants and both covers (last run:
the model with `b_root` and `unres`, 2026-11-14; each row took 1 to 18 s). The state
counts are the calculated 2 x (edge options ^ pairs) x (vertex options ^ n) x
inits.

| Scenario | Shape | States |
| --- | --- | --- |
| `n2_tiny` | n = 2, no facts | 96 |
| `n3_plain` | n = 3, no facts | 7,168 |
| `n4_plain` | n = 4, no facts, Init {0}, budget 2 | 131,072 |
| `n2_ws` | weak and strong, cap 2 | 60,000 |
| `n2_lt_w` | leads-to and weak | 60,000 |
| `n2_rec_until_s` | until, recurring, strong | 60,000 |
| `n3_strong` | strong, Init {0} | 314,928 |
| `n3_weak` | weak, Init {0}, budget 2, cap 2 | 314,928 |
| `n3_lt` | leads-to, Init {0} | 314,928 |
| `n4_two_s` | two components, strong | 7,776 |
| `n4_two_lt` | two components, leads-to | 7,776 |
| `n2_unres` | edges only in U | 486 |
| `n2_unres_s` | edges only in U, strong | 15,000 |
| `n3_unres` | edges only in U, Init {0} | 39,366 |

### Mutations (native)

| Id | Seeded bug | Scenario | Result |
| --- | --- | --- | --- |
| M1 | trimming counts a self-loop as a predecessor and a successor | `m1` | caught by `b_trim` |
| M2 | the one-vertex pass forgets the weak fairness bits | `m2` (1,944 states) | caught by `b_agrees`, `b_lasso` |
| M3 | the merge drops the bits of the popped roots | `m3` (60,000 states) | caught by `b_agrees`, `b_lasso`, `b_root` |
| M4 | a refinement also marks a DEAD vertex outside the component FRESH | `m4` (n = 3) | not caught: with n = 3 a DEAD vertex that the trimmed successors reach lies in an earlier component of two or more vertices, which needs n = 4 |
| M4 | the same | `m4_two_s`, `m4_two_lt` | caught by `b_refine` (7,776 states each) |
| M5 | the self-loops leave the graph but their facts are not folded | `m5` | caught by `b_agrees`, `b_fold` |

The Lean proof of the cycle search (2026-11-14) found four statements of the specification false as
written. Each old reading is a mutant here; each must fail.

| Id | Old reading of the specification | Scenario | Result |
| --- | --- | --- | --- |
| M6 | C1(b): an edge stays counted over all time (not only from the current frame of its source) | `m6` (n = 2, leads-to) | caught by `b_root` (1,944 states) |
| M7 | C2: every edge of E' from a kept member, also into a trimmed vertex | `m7` (n = 3, strong) | caught by `b_refine` (314,928 states) |
| M8 | M: REF over the vertices reachable in G (not in U) | `m8` (n = 2, `unres`) | caught by `b_agrees`, `b_lasso` (486 states) |
| M9 | F1(b) on every vertex set (not only strongly connected ones) | `m9` (n = 2) | caught by `b_fold` (96 states) |
| M10 | LS: the lasso walk without a step to an answer edge of each leads-to clause (Lean finding 5; the code has the step, `checking.rs:477-483`) | `m10` (n = 2, leads-to) | caught by `b_lasso` (1,944 states) |
