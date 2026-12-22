# MultiCarElevator port notes

The port deliberately differs from the original in these representations. The behavior is intended to be identical.

- `Location` message type: `PersonState[p].location \in Floor \cup Elevator` (Elevator.tla
  lines 41-44, 53-58) becomes `AtFloor(floor)` / `InCar(car)`. `location = destination`
  in the second `TemporalInvariant` conjunct is written `location == AtFloor(destination)`.
- `Direction` and `ElevatorDirectionState` share one enum `Up | Down | Stationary`.
  `ElevatorCall` is built only from `Up`/`Down`, so call sets match upstream. `Call(..., Stationary)`
  in `OpenElevatorDoors` removes nothing, as upstream.
- Init `\in` function-space choices (upstream lines 175-179) are built by the recursive
  helpers `initial_people` / `initial_elevators` and selected with `choose`.
- Fairness (`TemporalAssumptions`, upstream lines 187-196) is in `spec liveness`. The three
  safety cfgs check only invariants, so `spec safety` has no fairness. Fairness cannot
  change an invariant result.
- `spec safety` checks only `type_invariant` and `safety_invariant` (a `check` line), as the
  three safety cfgs do.
  `param check_liveness` gates `temporal_invariant` (empty quantifier domain when False,
  i.e. vacuous). It is True exactly for the two cfgs that list `PROPERTY TemporalInvariant`.
- `ENABLED EnterElevator(e)` etc. map to `enabled enter_elevator(e)`.
- The native check of scenario `safety_small` finishes with 4,122 states, and its properties hold. `talia check model.tal --max-millis 20000` stops scenario `safety_medium` by the time limit; it gives no full count.
