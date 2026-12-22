# CheckpointCoordination port notes

One file, `model.tal`, holds both `CheckpointCoordination.tla` and the
`MCCheckpointCoordination.tla` wrapper. Scenario `main` is
`MCCheckpointCoordination.cfg`, and scenario `failure` is
`MCCheckpointCoordinationFailure.cfg`.

| TLA+ | Talia | Difference |
| --- | --- | --- |
| `NoNode == CHOOSE n : n \notin Node`, cfg `NoNode = NoNode` | `Node?` with `None` | None. Leader and log entries are `Node?`. |
| `NoCheckpointLease == CHOOSE lease : lease \notin CheckpointLease`, cfg `NoCheckpointLease = NoCheckpointLease` | `Lease?` with `None` | None. |
| `CONSTRAINT StateConstraint` (`OpenIndices /= {}`, MCCheckpointCoordination.tla line 9) | `derived state_constraint`, named by `constraint` in both specs | As in TLC, a state that fails it is checked against the invariants but not expanded. |
| `ShouldReplaceLease <- IncorrectlyOptimizedShouldReplaceLease` (Failure cfg, line 20; MC module lines 15-19) | `param incorrectly_optimized: Bool` read by `should_replace_lease`. It is `False` in `main` and `True` in `failure` | Talia cannot override a function per scenario, so both variants are one function selected by the param. The extra disjunct is `currentLease.node = Leader`. |
| `LogIndex <- MCLogIndex` (`1..MaxLog`), `Nat <- MCNat` | `1..max_log` written where `LogIndex` was used. `param max_nat` is bound but unused | `Nat` appears only in `LogIndex`, which the cfg replaces, so `MaxNat` has no effect. |
| `ReplicatedLog`, checkpoint `log` (sequences / functions on `1..n`) | `Map(Int, Node?)` keyed from 1. `SubSeq` is a map over `1..k` | `TypeInvariant`'s `Seq(...)` membership is `is_log`, which tests that the keys equal `1..size`. Range checks of `LogIndex` fields are in `type_invariant`, not in the declared types. |
| `NodeRecovery`'s `SubSeq(cp.log,1,c-1) \o SubSeq(@,c,Len(@))` | map over `1..size` taking `cp.log[i]` for `i < c`, else the old entry | Same result for every state TLC reaches. |
| lazy `LET` and short-circuit conjunction guarding `CurrentLease[x].field` | explicit `!= None` tests before `.value` | The port differs only in states where TLC would raise an error. `SafetyInvariant` rules those states out before the checker expands them. |
| `TemporalInvariant` (CheckpointCoordination.tla lines 207-224) | not ported | Neither cfg has a `PROPERTY`, so no model checks it. If it were ported, Talia would also run it as a default temporal job, and TLC does not. |
| `TemporalAssumptions` (CheckpointCoordination.tla lines 395-403) | `fair` / `strong fair` clauses on both specs | None. They do not affect the invariant jobs. |
| `SYMMETRY NodeSymmetry` | `symmetric nodes` | None. |
| `INVARIANTS TypeInvariant SafetyInvariant` | `type_invariant`, `safety_invariant` | In `failure`, `type_invariant` is expected to hold; `safety_invariant` is expected to give a counterexample. |

The native check of `model.tal` finishes with 901,692 states for scenario `main` (both invariants hold) and 1,103,676 states for scenario `failure` (`type_invariant` holds, `safety_invariant` has a counterexample).
