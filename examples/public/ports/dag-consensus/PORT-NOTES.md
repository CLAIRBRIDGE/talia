# dag-consensus port notes

Native checks (`talia check ENTRY --max-millis 15000`): `model.tal` has 1 state and its check holds.
`tlc_sailfish1.tal` finishes with 109,604 states, and `type_ok` and `agreement` hold.
`tlc_sailfish2.tal` is stopped by the time limit and gives no full count. It reports no counterexample before the stop.

Entries: `model.tal` (BlockDagTest.cfg), `tlc_sailfish1.tal` (TLCSailfish1.cfg),
`tlc_sailfish2.tal` (TLCSailfish2.cfg). Shared modules: `block_dag.tal` (BlockDag.tla and the
used part of Utils.tla), `digraph.tal` (Digraph.tla), `sailfish.tal` (Sailfish.tla translation
plus TypeOK, Agreement, Liveness). Each entry is a separate model because a Talia model has
one `init` and one `step`. The TLC modules differ only in constants, so they bind the params of
`sailfish.tal` in their scenario.

## Deliberate differences

- Model values n1..n4 (TLCSailfish1.tla lines 13-15, TLCSailfish2.tla lines 13-15, both .cfg
  `n1 = n1` ...) are the integers 1..4, and the genesis vertex `<<>>` (BlockDag.tla line 49) is
  the pair `(0, 0)`. An enum Node, or a vertex message type, would be the faithful form, but
  the compiler rejects it. The compiler treats a type declared in a used module as a type variable in a
  function return type unless it also occurs in a parameter, and `Option(a)` inside a tuple
  makes a filter in a generic function lose the module's function names. No `symmetric`
  clause is needed, because the .cfg files have no SYMMETRY.
- `Leader(r)` is `LeaderSchedule[((r-1) % Cardinality(N))+1]` with `LeaderSchedule` being
  `<<n1,...,nk>>`. Talia scenarios cannot bind lists, so the schedule is `set.to_list(nodes)`,
  which lists 1..k in order (TLCSailfish1.tla lines 19-21, TLCSailfish2.tla lines 17-19).
- `IsQuorum` and `IsBlocking` are operator constants. They become the params `quorums` and
  `blocking` (sets of sets of nodes). TLCSailfish2's `Cardinality(Q) >= 3` and
  `Cardinality(B) >= 2` are written as the subsets of N with at least 3 and 2 elements.
  `IsQuorum` is only applied to subsets of N, where the two forms agree.
- BlockDagTest.tla has no variables, Init or Next, and the .cfg is empty (TLC checks only the
  ASSUME statements). Talia requires state, an init and a step, so `model.tal` declares
  `state placeholder: Bool` that never changes. The ASSUMEs are `assume` declarations.
- `Descendants` (Digraph.tla lines 25-28) is written with `graphs.reachable` over the children
  instead of recursing on the children set. On acyclic graphs the two coincide (the recursive
  form does not terminate on a cycle).
- `OrderSet` and `PreviousLeader` use `pick`. `Linearize` has a `decreases` measure, the vertex
  count of its first argument, which strictly shrinks at each self-call.
- `Terminate`, `Done`, `TerminatingSpec` (TLCSailfish1.tla lines 43-46, TLCSailfish2.tla lines
  35-38) are the action `terminate` (`next {}` when `done`) in the `step` of each entry, so
  the deadlock check treats the finished states as TLC does.
- `StateConstraint` (TLCSailfish1.tla line 41, TLCSailfish2.tla line 33) is a CONSTRAINT. It is
  `derived state_constraint`, named by `constraint` in each spec.
- Sailfish.tla `ASSUME NodesAreFinite == IsFiniteSet(N)` (line 36) has no Talia form, because every
  set is finite. The other Sailfish and BlockDag assumptions are `assume` declarations in
  `sailfish.tal`. TLC re-asserts these assumptions by name in the TLC modules.
- TLCSailfish1.tla `Falsy1`, `Falsy2`, `Falsy3` (lines 55-67) are not named in
  TLCSailfish1.cfg (`Falsy3` is commented out) and are not ported.
- The Sailfish.tla `Spec` and the PlusCal algorithm text are not ported. The translated
  `Init`, `correctNode`, `byzantineNode`, `Next` are ported, and the `step` is each model's
  `TerminatingSpec`.

## Not run

`talia validate` and `talia fmt` pass. No model was checked, so the 109604 distinct states of
TLCSailfish1 are not confirmed.

## TLCSailfish1 and the source differences

TLCSailfish1 retains the original TerminatingSpec, StateConstraint and the
three state invariants TypeOK, Agreement and Liveness. No cfg-selected temporal
property, symmetry, VIEW or Falsy obligation is added. Node and genesis values
are bijective encodings. The main remaining source difference is descendants:
the port uses reachability over filtered edges, while the original recurses
over child sets. Both compute the same sub-DAG on the reachable acyclic graphs.
