# Export to TLA+

Use `talia compile` to share a model with someone who uses TLA+ or to run TLC independently.
Talia writes the whole model as one plain TLA+ module and gives each check its own TLC
configuration.

We'll export `orders-run.tal` from [Your first model](tutorial.md) and follow the refund
invariant through the generated files. The example uses the original two-order spec.

## Write the module

Choose a new directory for each export. If `build` already exists, even if it's empty, remove
it or choose another name.

```sh
talia compile --out build orders-run.tal
```

Look in `build` for the module and the configurations for the `two_orders` scenario.

```text
build/
  Model.tla
  manifest.json
  two_orders__types.cfg
  two_orders__orders__refunds_only_cancelled.cfg
  two_orders__orders__something_ships.cfg
  two_orders__orders__paid_orders_leave_paid.cfg
```

| File | What it holds |
| --- | --- |
| `Model.tla` | The whole model as one module. `--module <name>` changes the name. |
| One `.cfg` per job | Each TLC configuration checks one property in one scenario. |
| `manifest.json` | The Talia version, each source file with its SHA-256, each job with its expected outcome, and a map from generated lines to your source lines. |

To find a property's configuration, read the filename as the scenario, Talia module and
property joined by `__`. For example, `two_orders__orders__something_ships.cfg` checks
`something_ships` from `orders` in the `two_orders` scenario.

The shorter name `two_orders__types.cfg` belongs to the built-in `__types` job, which checks
the type of every state variable.

To check that a model compiles without writing anything, use `talia validate`.

## Run TLC

Download TLC 1.7.4 with `talia setup` and use `talia doctor` to find the JAR. Substitute that
path in the command below to run just the refund check.

```sh
(
  cd build
  java -cp /path/to/tla2tools-1.7.4.jar tlc2.TLC \
    -config two_orders__orders__refunds_only_cancelled.cfg Model.tla
)
```

TLC reports 25 distinct states, the same count as `talia check`. To check another property, run
TLC again with its configuration.

TLC reads one configuration at a time and has no record of the expected outcome. For instance,
it reports an error when it finds a counterexample to `paid_orders_leave_paid`. Compare that
result with the job's `expected` field in `manifest.json` and you'll see that the spec expects
this failure.

## Let Talia run TLC

To have Talia compare every TLC result with the spec for you, run the first command. Use the
second to compare TLC with the native engine as well.

```sh
talia check orders-run.tal --engine tlc
talia check orders-run.tal --engine parity
```

With `--engine tlc`, Talia runs every job on TLC and prints traces in Talia's format. With
`--engine parity`, the two engines must agree on every outcome, the state count of a complete
search and the length of a safety trace. Any disagreement fails the check.

TLC's integers are 32 bits. If a value in your model is larger, Talia's engine
warns that TLC cannot cross-check the model, and `--engine parity` lists the job as
`TLC cannot check`.

## Read the module

If you need to trace a TLC result back to the original model, look for source locations in
`Model.tla`. In this excerpt, each `...` marks an omission.

```tla
CONSTANTS
\* @type: Int;
v_orders__order_count,
...
\* @type: Str;
orders__Status_Orders__Placed,
...
VARIABLES
\* @type: Int -> Str;
v_orders__status,
...
\* orders.tal:10:1
\* @type: Set(Int);
def_orders__orders == (1 .. v_orders__order_count)
```

- A comment such as `\* orders.tal:10:1` above a definition gives its source line.
- State variables start with `v_` and definitions with `def_`. A name from an
  imported file also has its module name: `v_orders__status`.
- For TLC, the module declares each enum value as a `CONSTANT` and each `.cfg` assigns
  it a model value. For Apalache, the module uses strings.
- `\* @type:` comments are type annotations for Apalache.

Talia can rewrite an expression into equivalent TLA+ that costs less to evaluate.
[Known optimizations](../reference/optimizations.md) lists the rewrites.

## Export speed

We haven't measured how long TLC takes to check exported modules in this release. For a
comparison with hand-written TLA+, keep the model and the TLC settings the same.

1. Use TLC 1.7.4 (installed by `talia setup`) with the same Java heap and worker count for both
runs.
2. Run TLC on the module and configuration from `talia compile`, then on the hand-written
module for the same system.
3. Compare times only if both runs report the same number of distinct states.

Even at the same state count, a port can do more work than the original. Some TLA+ modules,
including ones in CommunityModules, have Java implementations called module overrides. TLC can
run the Java code in place of a TLA+ definition. The port may compute the same operation in
Talia library code.

See [`talia compile`](../reference/cli.md#compile) for every option. To go in
the other direction (`.tla` to `.tal`), see
[TLA+ import (experimental)](../reference/tla-import.md).
