# Port notes: dijkstra-mutex

- `temp` is untyped in the translated TLA+ (DijkstraMutex.tla lines 99-100, 112, 121-125, Init `temp = [self \in Proc |-> defaultInitValue]`). It holds the model value, a process (Li3a) or a set (Li4a). The port uses a message type `Temp { Unset, Single, Many }`. `held` and `remaining` read it and are only applied where TLA+ itself reads the right kind.
- `Spec` (fair on each P(self)) and `LSpec` (fair on (pc[self] # "ncs") /\ P(self)) are the specs `main` and `lspec`. The fairness of `lspec` is the group `active`.
- Both `.cfg` files list no SYMMETRY, so none is declared. Scenario `lspec_3` = LSpec-model (MutualExclusion, DeadlockFreedom); `safety_4` = Safety-4-processors (MutualExclusion).
- The manifest gives no state counts. The `main` spec checks only `mutual_exclusion`, matching Safety-4-processors. Adding `deadlock_freedom` would require storing full states for the temporal check across the 33,288,512 states of `safety_4`.
