# Changelog

## Unreleased

- Single-scenario native MCP `check` calls now keep the bounded state graph on the server (`graph_kept: true` and `run`, without raw graph JSON in the tool reply) so Workbench State graph, State grid, Decision flow and Refinement views work directly after an agent check.
- Workbench SSE streams now send periodic keepalives to reap closed or discarded tabs, MCP view commands wait up to 8 seconds for throttled background tabs, and `/api/views` acknowledgments use `keepalive`.
- Workbench now auto-opens State graph for small checked non-pipeline models (up to 24 states), including models with enum machines, and preserves declared enum variant order on State grid axes.
- Completed `talia check` runs now save their report in a bounded local LRU cache (opt out with `--no-save`) that `talia serve` loads automatically when `--report` is omitted and the model sources match.

## 0.7.0

Talia 0.7 is a language and model checker for concurrent and distributed systems.
Talia is in beta. The language and command line may change before 1.0.
See the [compatibility policy](docs/reference/compatibility.md) and [known limits](docs/reference/known-limits.md).

### The language

- Write `.tal` models with state, actions, steps, scenarios and named specs. A spec holds the fairness and the
  expectations of a check. The [tutorial](docs/learn/tutorial.md) starts with a small model, and the
  [language reference](docs/reference/language.md) gives the full grammar and semantics.
- Check invariants, step invariants, reachability and liveness. You can split a model into modules and projects with
  dependencies (see [projects and dependencies](docs/learn/projects-and-dependencies.md)).
- `talia fmt` formats a model, and `talia fmt --check` reports a model that is not formatted.

### Checking

- `talia check` uses the native explicit-state engine by default. It stores state fingerprints where that is supported.
  `--exact` compares full states. The report gives each job's verdict, the counts of states and transitions, and a
  counterexample trace when a property fails. `--json` gives the same report as JSON (see the
  [report format](docs/reference/report-format.md)).
- `--engine tlc` runs TLC, `apalache` runs Apalache and `symbolic` runs Z3. `parity` runs the native engine and TLC,
  and `parity-symbolic` runs Z3 and Apalache. Each of the two parity engines fails unless both agree.
  `talia doctor` names the tools that each engine needs.
- The native engine searches on many worker threads (`--workers N`), and moves its state tables to disk when a search
  passes its memory budget (`--memory-limit`, or 3/4 of RAM by default). A run that stops at its memory limit says what
  was on disk and what was in memory. A run that a budget, a timeout, an interrupt or the memory limit stops says
  so in the report's `stopped` field and in the last line of the text report. On the default native path a run that a
  budget, a timeout or its memory limit stops exits 1 and an interrupt exits 130; `--tlc-parity` keeps its own rule.
  A counterexample or witness found before the stop keeps `matched` by its own `expect`. See [native exploration](docs/learn/native-exploration.mdx)
  and [scale up a model](docs/learn/scale-up-a-model.mdx).
- `--deterministic` gives the same report for the same command at every worker count. A run that a time limit
  (`--max-millis`, `--timeout`) or Ctrl-C stops is not repeatable, and the report says so. With `--max-millis` the run
  prints a warning at the start.
- `--deterministic` is repeatable after a run-time error and at a stop. A level has one stop place: the earliest, in
  discovery order, of a run-time error and, with `--stop-at-first` or `--max-states`, the first stopping event or the
  first state over the limit. The states and the counts end at that place, and an error after it is not reported.
  The cost: after a run-time error the run finishes the work before the error's place, so it can take as long as one
  worker would.
- `--disable-opt seen-disk` (the ordered search) gives the answers of the default route, also at a run-time error and
  at a stop. Four answers differ from the earlier ordered search: a violation stored before a time stop is a
  `Counterexample`, not `Timeout`; a violation stored before a failed read of the state file is a `Counterexample`,
  not `ToolError`; a run-time error in a later state no longer removes a counterexample found before it; with
  `--max-states`, a limit before a run-time error ends the run at the limit (`NotChecked`, not `ToolError`).
- `--max-states` and `--max-millis` bound a run. `--disable-opt NAME` turns off one optimization. This switch never changes
  an answer (the verdicts, the counts and that a counterexample is a real behaviour). See [optimizations](docs/reference/optimizations.md).
- An internal error (a bug in Talia, not in the model) gives exit code 70 and a report that names the place. See the
  exit codes in the [CLI reference](docs/reference/cli.md).
- The symbolic engine checks view expressions for runtime errors at each bounded step and during induction,
  although it does not use the view to reduce states.
- TLC checks state predicates in temporal properties at each reachable state.
- TLC counterexamples that end after a finite sequence are replayed with a stuttering final state when the spec has no fairness.
- TLC reports a temporal property violated in the initial state as a counterexample, including through a property name or derived value.
- With `--tlc-parity`, an error in a temporal property body ends the scenario and every job reports `ToolError`.
- Calls in derived values, constraints and views keep their argument and result range checks. Calls with temporal
  arguments also keep range and `requires` checks, including for non-Boolean results.
- A recursive helper called from a derived value keeps its `decreases` check.
- TLC can check `list.min` and `list.max` over filtered lists in lambdas, step invariants and temporal properties.
- A time limit reached after a complete safety search preserves the completed safety results.
- A memory stop after a complete safety search also keeps the safety results; the report names the jobs that the stop
  left undecided. A memory stop before the search is complete keeps no `Holds`.
- The symbolic engine does not evaluate an action constraint on a stutter step.
- Apalache refuses a state-dependent power exponent also when it is passed through a function call.
- Apalache checks a lambda inside a lambda and a recursive generic function over lists.
- Apalache refuses a `decreases` recursion whose unroll is deeper than its heap allows (64 levels below a 1,536 MiB
  heap, 100 from there), before it starts, and names `--engine native`.
- TLC checks a quantified property that mixes a guarded state part with `always`.
- With fairness, TLC reports a property that it cannot check because of its folding of a false constant `eventually`
  as `NotChecked` with the reason; every other replay failure stays an error with its trace.
- The jobs of an indexed instance have the same names on every engine, for example `cs[1].ok`.
- A type mismatch names the expected type first: `incompatible types: Int and Bool`.
- Diagnostics identify the symbolic engine as `the symbolic engine (Z3)` and name library functions consistently.

### Tools around the checker

- `talia check --certify` checks supported finite counterexample traces with the Lean reference checker. It does not
  check lassos. See [certification](docs/reference/certification.md).
- `talia serve` opens a workbench in the browser (see [use the workbench](docs/learn/use-the-workbench.mdx)). `talia mcp`
  serves the checker to agents. Both listen on `127.0.0.1`; `--host ADDR` makes them listen on another address of the
  machine instead, with a warning that the workbench has no login, and the page also works there over plain http. A WebAssembly build runs the checker in a browser (see [wasm](docs/reference/wasm.md)).
- Talia can emit TLA+ for TLC ([export to TLA+](docs/learn/export-to-tla.md)). TLA+ import is experimental and needs
  `--experimental tla-import` (see [TLA+ import](docs/reference/tla-import.md)).
- The Linux x86-64 and ARM64 archives both target glibc 2.31 or newer. The memory watch reports when it is unavailable.
- The Apple Silicon archive requires macOS 13.3 or newer.
- Talia links Z3 5.1.0. Symbolic checks do not download or start a separate Z3
  program. Talia watches its own memory during a symbolic check.
- The bundled example ports retain their upstream license and attribution notices.
- An install script (`scripts/install.sh`) checks the archive's SHA-256 before it unpacks it, installs into a versioned
  folder (by default under the user's home; `TALIA_INSTALL_ROOT` names another folder) and never overwrites an
  installed version. It links `~/.local/bin/talia` to the installed version (`TALIA_BIN_DIR` names another folder), so
  an update moves the link and `PATH` stays as it is. See [installation](docs/reference/install.md).
- The release build maps the paths of the build machine out of the binary (`--remap-path-prefix`), and a release
  binary does not look for tools in a source checkout.
- The release archive carries the full license text of every bundled dependency.
