# TLC port notes

Both models are ported as scenarios of `model.tal`. No tool model-checked them
(no native, TLC, Apalache or Z3 run). The files were only validated and formatted.

## Layout

| File | Upstream |
| --- | --- |
| `model.tal` | `TestGraphs.tla`, `TestMCReachability.tla`, both `.cfg` files, `TLCMC.tla` `MCR` and `Refinement` |
| `state_graphs.tal` | `StateGraphs.tla` (graphs G1 to G13, G1a and GDH; `TestCase` is in `model.tal`) |
| `tlcmc.tal` | `TLCMC.tla` (the PlusCal translation, `Init`, `Next`, `Spec` actions) |
| `mc_reachability.tal` | `MCReachability.tla` |

`TLCMC.tla` `Termination` and `Live`, and the two `Termination`/`Live` of
`MCReachability.tla`, are properties in `model.tal` (`tlcmc_termination`,
`tlcmc_live`, `mc_reach_termination`, `mc_reach_live`), because they read the
constants of the test harness.

## Deliberate differences

| What | Why | Upstream lines |
| --- | --- | --- |
| Both harnesses are one model. `mc` is the TLCMC instance, `mc_reach` the MCReachability instance, `param harness` selects the one that steps. The other stays at its initial state, and its properties are guarded by `runs_tlcmc` / `runs_mc_reach` so they hold vacuously. | Loaded files share one `init`/`step`, but the two models need different machines. The idle machine adds one initial state. | `TestGraphs.tla` 11 to 14; `TestMCReachability.tla` 5 to 9 |
| `IOEnv` is replaced by scenario parameters: `GraphName == IF "GRAPH" \in DOMAIN IOEnv ...` is `param graph: GraphName` (an enum with one constructor per name: `G1`, `G1a`, ..., `Gdh`) and `Workers` is `param workers: Int`. Both scenarios bind the default of the `.cfg` run: graph 7 and K = 1. | Talia has no process environment. A scenario value is the only input. | `StateGraphs.tla` `GraphName`; `TestGraphs.tla` 10 |
| Only graph 7 with K = 1 has a scenario. Upstream's header comment sweeps 13 graphs times 3 values of K by environment variable. Those runs are not `.cfg` models. All graphs and `TestCase` are ported, so another scenario only changes `graph` and `workers`. | The port has one scenario for each `.cfg`. | `TestGraphs.tla` 17 to 18 |
| `Constraint(_, _)` is dropped. `TestGraphs` instantiates it with `LAMBDA s, l : TRUE`, so each `IF Constraint(succ, ...)` takes its THEN branch and `SetOfAllPermutationsOfInitials` is the permutations of all initial states. | A module parameter cannot be an operator. | `TLCMC.tla` constant `Constraint`, `SetOfAllPermutationsOfInitials`, action `each`; `TestGraphs.tla` 16 |
| `null` is `None` (`current_state: Int?`). The `.cfg` model value `null` is not a constant. `each` adds `require current_state != None` to read the payload. It cannot be `None` there, so no behavior is dropped. | The model value only has to differ from every graph state. | `TestGraphs.cfg` 1 to 3; `TLCMC.tla` `state = null` |
| The state `state` is `current_state`, `next` is `next_step`, and the labels `init`, `initPost`, `scsr`, `each`, `trc` are the actions `init_scan`, `init_post`, `scsr`, `each`, `trc`. `pc` is an enum `Pc` with constructors `Init`, `InitPost`, `Scsr`, `Each`, `Trc`, `Done`. The instance of MCReachability is `mc_reach` (`reach` is a keyword). | `state`, `next` and `init` are keywords. | `TLCMC.tla` translation |
| `StateGraph` is the three parameters `graph_states`, `graph_initials` and `graph_actions` of both modules, built from `test.g` in `model.tal`. `actions` is a `Map(Int, Set(Int))` over `1..n` (the upstream sequence). The `IsGraph` `ASSUME` is kept as `assume is_graph` (without the `DOMAIN G` conjunct that the record gives for free). | A mapped (`refines`) instance cannot take a record type declared in another file (compiler bugs in `blockers`). | `TLCMC.tla` `IsGraph`, `ASSUME`; `MCReachability.tla` `IsGraph`, `ASSUME` |
| The `MCR` mapping is written without function calls or `derived` values: `SeqToSet(S)` is `{mc.s[k] for k in 0..(mc.s.size - 1)}`, and the `state # null` test is the binder `Some(from) in {mc.current_state}`. The `LET lvl` is the `if` inside the image. | A mapping expression is also read in the next state. There, a call such as `list.to_set(mc.s)` is ambiguous, and a `derived` makes the compiler stop (compiler bug in `blockers`). | `TLCMC.tla` `MCR` |
| `Live` evaluates `set.min({cx.size for cx in test.cx})` inside `&&` after `mc.counterexample in test.cx`, as TLC evaluates its `CHOOSE`. | The value is the same. `set.min` of the empty set is an error, as a `CHOOSE` over an empty set is. | `TLCMC.tla` `Live` |
| The `Assert` calls of the translation are the action assertions `init_post_explored`, `scsr_frontier_empty` and `trc_counterexample_nonempty`. | `assert` is the Talia form of `Assert`. | `TLCMC.tla` `initPost`, `scsr`, `trc` |
| `fair mc.next_step` is `WF_vars(Next)`. The `Terminating` stutter step is in the group but does not change the frame, so it does not count for fairness, as in `<<Next>>_vars`. | Fairness counts only transitions that change the frame. | `TLCMC.tla` `Spec`; `MCReachability.tla` `Spec` |
| `MCReachability` declares `step { next_step }` and `spec main`. | A refinement target needs a `step` and a spec. The ordinary instance `mc_reach` ignores both. | `MCReachability.tla` `Spec` |

## Compiler problems met (worked around without changing the meaning)

1. `case` over an enum declared in another file: `lib.tal` has
   `type Color { Red Blue }` and `fn code(c: Color) -> Int { case c { Red -> 1  Blue -> 2 } }`;
   `main.tal` has `use lib *` and calls `code(Red)`. Error:
   `lib.tal:7:8: incompatible types: Color and Color`. `GraphName` and `test_case`
   are therefore in `model.tal`.
2. A mapped instance whose module imports a type from a third file makes the compiler panic
   (`src/modules.rs:1181: no entry found for key`). With `use abs { Box }` the compiler reports
   `unsupported type Box`. The graph record is therefore not a module parameter.
3. A `derived` read in a `maps` block stops with
   `translation invariant: a source value expression reads primed state`.
