# detector_chan96 port notes

Deliberate differences from `EnvironmentController.tla` and its instanced modules:

- `Age_Channel.tla` and `EPFailureDetector.tla` are instanced with every variable shared with the controller, so they are flattened into `model.tal` (an `inst` would copy the state). `Pickup`, `Deliver`, `AttainAge`, `LocallyTick`, `SendAlive`, `Receive` and `Predict` appear as the corresponding writes inside `env_tick`, `dead_deliver`, `send_alive`, `receive` and `predict`.
- `Next` constrains the primed state (`DELTAConstraint`, `PHIConstraint`, upstream lines 214-228 and 232-236). Talia guards cannot read primes, so each action computes the successor values of `failed`, `moved`, `procPause` and `inTransit` with `let` and requires `phi_ok` / `delta_ok` on them before `next`. The transition relation is the same.
- `Deliver` chooses `boxes \in SUBSET inTransit` with every box addressed to the receiver. The port chooses from `set.subsets` of the boxes already addressed to the receiver, which yields the same set of subsets.
- The spec formula `WF_vars((EnvTick \/ ProcTick) /\ DELTAConstraint /\ PHIConstraint)` is `fair tick`, where `tick` is the group of `env_tick` and `proc_tick`. The constraints are part of each action's guard, so enabledness matches.
- `Crash` is not fair, as upstream.
- Names: the constant `DELTA` is `delta_bound` because `delta` is the state variable; `F` is `f`; the message field `type` (always `"alive"`) is `kind` of a one-constructor enum `MessageType`; the process actions are named `Moved` constructors (`No`, `Init`, `Send`, `Receive`, `Predict`, `Crash`) instead of strings.
- `\div` in `K` (upstream line 117) is computed as the largest `q` with `q * DELTA <= SendPoint * PredictPoint * PHI`, since Talia has no `/`.
- `TypeOK` is kept as an `Int`-typed invariant (no range types), so a violation is a counterexample as upstream rather than a write error. Set-membership conjuncts that the Talia types already guarantee (`moved \in [Proc -> Actions]`, `failed \in [Proc -> BOOLEAN]`, integer-valued maps) are not restated.
- Procs are `1..n` integers, as upstream.
- The manifest records no distinct-state count. `talia check model.tal --max-millis 25000` is stopped by the time limit and gives no full count and no verdict.
