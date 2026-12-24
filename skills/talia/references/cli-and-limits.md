# Running Talia offline

Use the installed `talia` binary. If it is missing, stop and tell the user
before installing anything: give them `curl -fsSL https://talia.run/install | sh`
(macOS Apple Silicon or Linux x86-64/ARM64) and consult
[docs/reference/install.md](docs/reference/install.md) for source builds,
`talia upgrade`, `talia setup`, and optional tools. Native checking and the linked Z3 solver
need no downloads. `talia doctor` reports which optional tools are available.
For complete flag references, `talia.toml` projects, and MCP client configs,
query [docs/reference/cli.md](docs/reference/cli.md),
[docs/reference/check-options.md](docs/reference/check-options.md),
[docs/learn/projects-and-dependencies.md](docs/learn/projects-and-dependencies.md),
and [docs/learn/set-up-your-agent.md](docs/learn/set-up-your-agent.md).

## From edit to verdict

Run these from the skill directory on the bundled example. For a project,
format the file you edited and give the entry file to the other commands.

```sh
talia fmt --check models/orders.tal
talia validate models/orders-run.tal
talia eval models/orders-run.tal 'set.size(orders)' --scenario two_orders --json
talia check models/orders-run.tal --json --exact --deterministic
talia check models/orders-run.tal --scenario two_orders --property paid_orders_leave_paid
```

Here `orders` names both a module and a set. Use `set.size(orders)` because
`orders.size` looks for a module member. The filtered job expects a counterexample. Compare `--scenario two_orders_fair`
to see how the shipping assumption changes the result.

| Command | Scope |
| --- | --- |
| `talia fmt --write FILE.tal` | Rewrite formatting. `--check` leaves files unchanged. With no path, read standard input. |
| `talia validate ENTRY.tal` | Parse, type check, emit internally and plan jobs without running the search or writing artifacts. |
| `talia eval ENTRY.tal 'EXPR'` | Evaluate constants, parameters and pure calls. State, primes and actions are unavailable. Select `--scenario NAME` if values differ. JSON returns `value` and `type`. |
| `talia compile ENTRY.tal --out generated` | Write TLA+ artifacts to a new directory. `--module NAME` sets the module name. `--strict-tla` preserves eager evaluation of potentially failing values. |
| `talia check ENTRY.tal` | Run planned jobs. Repeat `--scenario NAME` or `--property NAME` to narrow selection. A filter cannot restore a property excluded by the spec. |

Native uses fingerprints by default, with a risk of collision. Choose `--exact`
for full state comparisons at higher memory cost. `--workers N` sets parallelism.
`--deterministic` keeps native state numbers and traces repeatable for the same
command across worker counts unless a clock stops it.

Use `--timeout 60` for a per-search native limit in seconds (the default).
`--max-states N` budgets an exhaustive native call across scenarios.
`--max-millis N` limits the whole call on native, TLC, parity or symbolic.
`--stop-at-first` can leave jobs unfinished after a native violation, disallowed
deadlock or witness. `--memory-limit MB` can trigger native disk spill before
the hard stop. Keep disk space available. For diagnostics use
`--profile phases.json --engine-log events.jsonl --engine-log-counters`
and the [tuning table](tuning.md).

## Reading check results

`--json` writes `format: talia-check-v1`. Keep stderr too. Reports can contain
source text. Use `--no-source-text` for hashes instead. Read `selection`,
`stopped`, `warnings`, `clauses` and any `comparison` before summarizing.

1. Identify each `jobs[]` row by `engine`, `spec`, `scenario` and `property`.
   Keep `<structural>`. Skip only `reason: "not selected"`.
2. Compare `actual` with `expected` and `matched`. `Counterexample`,
   `Deadlock` or `Unreachable` can be expected. A `Witness` shows one path.
   Record `states`, `transitions` and the job's `bound` (depth). The top-level
   `bound` estimates the state space.
3. Keep `trace`, `diagnosis`, `depends_on` and `dependency_note`. Check
   `incomplete`, `reason` and `error` even on a decided job. `Timeout`,
   `ToolError`, `NotRun` and `NotChecked` give no verdict for that job.
   Preserve earlier decisions when another job stops. A missing report alone
   cannot establish a timeout.

| Exit | Interpretation |
| --- | --- |
| 0 | Selected expectations matched or a bounded result was accepted with `matched: null`. Inspect every actual result. |
| 1 | Mismatch, failed check, unverified view or stopped search. With `--tlc-parity`, jobs can still determine success after a budget or timeout stop. |
| 2 | Inspect invocation and load errors. A graph directory write can also fail after checking. |
| 130 | Interrupt or termination signal. The report can be partial. |

## Engines and bounds

- Native explores reachable states, including temporal and deadlock checks.
  Keep counters and collections finite. Native arithmetic is checked signed
  64-bit. TLC uses signed 32-bit (`-2147483648..2147483647`). Overflow can
  give `ToolError`. Preserve `outside_tlc_range` warnings.
- `--engine tlc` needs Java and TLC (cached jar or `TALIA_TLC_JAR`).
  `--engine parity` compares native under TLC rules with TLC on strict
  generated text, including outcomes, complete counts and safety trace lengths.
  Check for `TLC cannot check` exclusions before claiming agreement.
- `--engine symbolic --length 4` uses Z3 for bounded safety, reachability
  and temporal checks. It skips deadlock detection. Recursive records can
  be refused and map quantifiers can cause `unknown`. Time or memory exhaustion
  yields `Timeout` and solver incompleteness yields `ToolError`. Try a small
  native case if Z3 rejects a trace on replay or cannot decide.
- `--engine apalache` needs `apalache-mc` or `TALIA_APALACHE`. It uses
  unbounded SMT integers and skips temporal properties. It refuses `pick`. Recursive unrolling
  stops at 64 below a 1,536 MiB JVM heap and 100 otherwise. Deep mapped
  instances can exhaust memory during TLA+ generation outside the memory
  limit. `--engine parity-symbolic` compares supported Z3 and Apalache jobs.
- Both bounded engines default to `--length 10`. `BoundedHolds` and
  `BoundedUnreachable` cover only that depth. For one invariant use
  `--inductive NAME`. `InductiveHolds` records a proof. A `NotInductive`
  step may start in an unreachable state.
- Native `--simulate 100 --depth 20 --seed 7` samples paths. A
  `NotViolatedInSimulation` result cannot satisfy an expectation. Leave
  `--exact`, `--fingerprint` and whole-call state/time budgets off for simulation.

## Reductions and certificates

A `view` must preserve properties and future behavior. Compare with `--no-view`.
An unverified view makes results conditional and normally exits 1.
`--unverified-view` accepts the risk. A detected disagreement on a property
between merged states gives `ToolError`.

For `symmetric` use disjoint constant or parameter sets of fieldless enum
cases. The product of their factorials must be at most 5,040. Avoid naming
members in behavior or properties and avoid order-sensitive choices and folds.
Native and TLC safety counts represent orbits when reduced. TLC temporal jobs
run unreduced. Native temporal and refinement fairness checks can reduce
eligible cases. Inspect `symmetry` for exclusions such as multiple varying
indices. Compare with a small unreduced spec.

`--certify` invokes `talia-ref` beside the binary or at `TALIA_REF_BIN`.
Inspect `certificate` for each supported finite `Counterexample`, `Witness`,
`Deadlock` or `NotInductive` trace. Acceptance covers the state path only.
Lassos, action labels, `.tla` entry traces, unchecked traces and `Holds` have
no such certificate. `--certify-translation` is a separate Lean check for
the scalar translation subset on `compile` or `check`.

## Workbench, MCP and LSP

```sh
talia serve models/orders-run.tal --port 4870
talia mcp --root models
talia lsp
```

Start these separately. Keep the unauthenticated page on loopback.
`serve` and `mcp` accept `--engine native` or `--engine tlc`, and `serve` accepts
`--report FILE` to load a saved `talia-check-v1` JSON report without re-running
checks. `serve` also exposes the same MCP toolset over Streamable HTTP at
`POST /mcp` on its bound address, while `mcp` takes an optional entry and exchanges
newline-delimited JSON-RPC on stdio. The root defaults to the entry directory or
current directory. LSP uses stdio for editor diagnostics, hover and definition lookup.

With the example root, call `open({"path":"orders-run.tal"})` and verify
`model` before `check({"scenario":["two_orders"],"exact":true})`.
`scenario` and `property` take arrays, `timeout_seconds` accepts 1 to 600.
On TLC omit `exact`, `max_states` and `deterministic`. Check `isError` before decoding
`content[0].text` as the report. A successful call can contain failed jobs.

Give the user the `page` URL. Once open, call
`select_trace({"job":"paid_orders_leave_paid","scenario":"two_orders"})`
and `focus_step({"step":0})` for the initial state. Use `views` to inspect
drawings, `show_view` (`overview`, `decision`, `graph`, `refinement`, `machine`,
`grid`, `sequence`, `timeline`, `matrix`, `claims`) and `focus_view` to display
them, `control_view` to select, filter, play or step live on the page,
`arrange_views` or `tidy_views` for layout and `hide_view` to remove one. See
section 11 of [the bundled skill](../SKILL.md) for all tool arguments.
