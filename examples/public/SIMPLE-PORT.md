# Simple model port

The [Talia model](drafts/simple.tal) implements [Simple.tla](reference/Simple.tla).

The model describes workers arranged in a ring. Each worker publishes a flag, then records whether its predecessor has published. Publishing and observing are separate atomic actions. Other workers may take steps between them.

The main safety claim is that once every worker finishes, at least one observation must be true. It does not require every worker to finish.

## Reading order

1. `Phase` names each worker's possible positions: `Publish`, `Observe`, `Done`.
2. The `state name[workers]` declarations name the flags, observations, and current positions and require exactly one entry per worker.
3. `init` starts all flags and observations at false and all workers at `Publish`.
4. `publish_flag` sets one worker's flag and advances its phase.
5. `observe_neighbor` records its predecessor's flag and advances to `Done`.
6. `worker_progress` groups enabled worker choices; the actions retain their guards, and `step` chooses worker progress or the finished transition.
7. `completion_has_a_witness` states the main safety claim. The remaining properties describe valid state and progress bookkeeping.

In `init`, `phase |-> Publish` gives every worker the same starting phase.
In `next`, `phase'[id] = Observe` updates only the selected worker. All expressions
read the state before the step, and the updates take effect together.

The publish action omits `observed`, and the observe action omits `published`; each omitted map is preserved in full. The `finished` action uses `next {}` to preserve the entire state, subject to its completion guard. An action accidentally missing `next` is an error. The compiler must generate explicit preservation constraints in the backend; the original TLA+ action's omitted-variable semantics are not used as a default.

The named `worker_progress` branch preserves the original choice hierarchy: choose worker progress or finished, then choose a worker, then one enabled worker action. It adds no guard or intermediate state. Permission conditions remain in the original actions, so the extracted group is intended to preserve the transitions. The selected finite cases have matching generated/reference transition graphs.

`everyone_finished` uses `all id in workers { phases[id] == Done }`. This is shorthand for `all(workers, fn(id) { phases[id] == Done })`. The multi-line phase check in `consistent_progress` retains the function form, so the port demonstrates both spellings. The existential observation check similarly uses the `any` shorthand.

`completion_has_a_witness` uses `=>` for implication, matching the source's operator. Its left side is the completion condition; its right side requires a true observation. Before completion, the implication is true without requiring an observation. It does not promise that completion will occur.

## Correspondence to the original

| Original | Port | Meaning |
| --- | --- | --- |
| `EXTENDS Integers` | Proposed integer prelude | Integer arithmetic and nonnegative modulo for positive divisors |
| `N` | `worker_count`, inferred as `Int` | Externally supplied number of workers |
| `NAssump` | `positive_worker_count` | The typed integer parameter must be positive |
| `ProcSet` | `workers = 0..worker_count - 1` | Inclusive integer range, equivalent to `set.range(0, worker_count - 1)` |
| `x[id]` | `published[id]` | `0` maps to `False`, `1` to `True` |
| `y[id]` | `observed[id]` | The same mapping for recorded observations |
| `pc[id]` | `phase[id]` | `"a"`, `"b"`, `"Done"` map to `Publish`, `Observe`, `Done` |
| `vars` | All declared `state` variables | Complete state used for stuttering; no user-written tuple is needed |
| `Init` | `init` | Initial mappings |
| `a(self)` | `publish_flag(id)` | Publish and advance to observation atomically |
| `b(self)` | `observe_neighbor(id)` | Observe predecessor and finish atomically |
| `proc(self)` | Inner `choose` within `worker_progress` | Either of that worker's enabled actions |
| `Terminating` | `finished` | An explicit unchanged transition after everyone finishes |
| `Next` | `step` | One worker action or the finished transition |
| `Spec` | Proposed model behavior contract | Initialize, then repeatedly take a step or stutter; no fairness is added |
| `PCorrect` | `completion_has_a_witness` | Completion implies a true observation exists |
| `TypeOK` | Inferred value types and fixed-domain declarations | Compiler enforcement of Boolean flags, valid phases, and exact map domains |
| `Inv` | Structural contracts plus `consistent_progress` | Well-formed state, published flags after advancing, and the completion condition |
| `Termination` | `everyone_eventually_finishes` | The Talia entry spec expects a counterexample. The TLA+ safety baseline omits this check. |

The predecessor formula uses `(id + worker_count - 1) % worker_count`. For the selected IDs and positive worker count, this identifies the same predecessor as `(self - 1) % N` in the source.

The Boolean representation preserves the source's well-typed binary states. It is not an encoding of every possible malformed, untyped TLA+ value. The compiler infers the value types and emits structural checks for exact domains; dedicated controls verify violations are reported rather than filtered. The handwritten `well_formed_state` check remains unnecessary.

The type checker infers `published: Map(Int, Bool)`, `observed: Map(Int, Bool)`, and `phase: Map(Int, Phase)`. The worker range supplies integer keys, the initial values supply the value types, and actions and properties must remain consistent with them. Regression tests verify these types and reject incompatible updates.

## Reading the declarations

- `param worker_count` requires an external value, fixed throughout the execution. Its type annotation is optional; the model's uses constrain it to integers. Scenarios bind parameters with type checking and cannot override derived constants such as `workers`.
- `assume name { condition }` validates a configuration assumption. A false assumption rejects that configuration; it does not silently remove all states and produce a passing result.
- `map.keys(mapping)` returns the set of defined keys.
- `state mapping[workers]` requires exactly the constant worker domain. Its structural checks are automatic and cannot be omitted by selecting only business invariants in a checking configuration.
- An invariant name used in another invariant refers to its current-state Boolean expression, not the outcome of a previous check.
- `temporal everyone_eventually_finishes` asks whether every worker eventually finishes.
  The [entry spec](drafts/simple-execution.tal) records `expect Counterexample for everyone_eventually_finishes`.

## Completion and fairness

The reference configurations `Ring2.cfg`, `Ring3.cfg` and `Ring5.cfg` have 13, 51 and
723 reachable states respectively. [Compare the graphs](COMPILER-RESULTS.md) under
the mapping above.

In each configuration the workers can stay in the initial state forever.
The completion invariant holds even in that execution because its premise requires
everyone to finish. The eventuality fails. Compare the [fair model](drafts/simple-fair.tal)
to see which progress assumptions rule out that execution.
