# MisraReachability port notes

Entries: `model.tal` (APParReach.cfg, MCParReach.cfg), `reachability_test.tal`
(MCReachabilityTestAllGraphs.cfg, MCReachabilityTestRandomGraphs.cfg), `mc_reachable.tal`
(MCReachable.cfg). `graph.tal` is Reachability.tla, `reachable.tal` is Reachable.tla (also the
abstract spec of `refines`), and `succ_sets.tal` holds the function-set helpers.

## Deliberate differences

1. Nodes are integers, not enum constructors. The cfg model values `n1`..`n4` are `1`..`4`
   (`Nodes`, `Root`, the keys of `Succ`). A `type Node { N1 ... }` declared in a used module, with `v == N1` inside a function of that module, and a generic
   `fn nth(l: List(t), i: Int) -> t { l[i] }` in a used file, check in a small file (`talia check`: the invariant
   holds). The port keeps integers. The processes `p1`, `p2` are the enum `Proc` (declared in the entry file, so
   unaffected). Reachability.tla lines 46-55, ParReach.tla line 29, MCParReach.cfg lines 2-4.
2. `Succ <- ConnectedToSomeButNotAll` (MCReachable.tla lines 4-7, MCParReach.tla lines 4-7) is
   `pick` over the function set `[Nodes -> SUBSET Nodes]`, built by `function_set` in
   `succ_sets.tal`. TLC's `CHOOSE` takes the first function in its own enumeration order, and Talia
   `pick` takes the first in value order, so the chosen graph (and the distinct-state count 393
   of MCParReach.cfg) may differ. The native run of `model.tal` gives 393 states for `mc_par_reach`. Every candidate gives each node exactly two successors.
3. Talia has no random choice, so `RandomElement` (ReachabilityTest.tla lines 94-106,
   MCReachabilityTestRandomGraphs.cfg) has no counterpart. `random_succ(i)` is a fixed successor function per sample index `i`
   (`m` is a successor of `n` unless `(i * n + m) mod 3 = 0`), and `SuccSet2(n)` is the set of the
   `n` of them. The test checks the same four formulas on 5 fixed samples of 4 nodes. The
   sample function depends only on `i mod 3`, so the set has 3 distinct graphs.
4. MCReachabilityTest has no behavior spec. TLC only evaluates `ASSUME \A i \in DOMAIN Test :
   Test[i]` (MCReachabilityTest.tla line 8). Talia requires state, so `reachability_test.tal`
   declares the placeholder `state idle: Bool` that never changes, and states the formula as `assume test_holds`. The old duplicate
   invariant was removed to match the original cfg.
5. `Test` uses `P(Succ)!Reachable0` .. `Reachable3`, the statements of the lemmas in
   ReachabilityProofs.tla (the proofs are not ported). They are the functions `reachable0` ..
   `reachable3`.
6. A property of an instance cannot be named from the instantiating model, so Reachable.tla's
   `TypeOK`, `Inv1`, `Inv2`, `Inv3`, `PartialCorrectness` are public derived values in
   `reachable.tal`, and `mc_reachable.tal` declares the invariants over them. `Termination`
   is declared in `mc_reachable.tal`.
7. `pcBar` (ParReach.tla line 204) and `vrootBar` (line 197) are written inline in the `maps`
   block. `vrootBar` is the
   comprehension `vroot union {node_x for proc_i in procs, node_x in to_vroot[proc_i]}`, in
   parentheses, because the mapping is substituted into the abstract module without them.
8. PlusCal `pc` is a `String` with the values `"a"`, `"b"`, `"c"`, `"Done"` as in the TLA+.
   `Terminating` is the action `terminating` (Reachable.tla line 104, ParReach.tla line 141).
   `WF_vars(Next)` of Reachable is `fair a` (Terminating never changes the state), and
   `\A self \in Procs : WF_vars(p(self))` is `fair p` on the parameterized group `p`.
9. `Succ <- SuccVal` / `ConnectedToSomeButNotAll` and `SuccSet <- SuccSet1` / `RandomSuccSet`
   are the enum params `succ_def` and `succ_set_def`, because a scenario cannot bind a map.
   `Seq <- LimitedSeq` is `list.bounded(nodes, nodes.size)` in `exists_path`.

## Not ported

- ParReach.tla `Termination` (line 150) and the `THEOREM` lines, because no .cfg checks them.
- APParReach.tla `@type` annotations, which are Apalache tooling.
- The TLAPS proof modules (ParReachProofs, ReachabilityProofs, ReachableProofs).

## Graph tests

The two graph-test originals evaluate ASSUME only and have no state graph.
The port has one placeholder state, and `talia check reachability_test.tal` finishes with 1 state
for each of the two scenarios (`all_graphs`, `random_graphs`). The duplicate invariant check was
removed. The ASSUME remains unchanged.
The random-graph port selects fixed graphs rather than RandomElement.
Its five samples collapse to three distinct graphs.
