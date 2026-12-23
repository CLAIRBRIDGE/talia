# Changelog

Each release archive includes a plain-text copy of these notes in
[`CHANGELOG.md`](../../CHANGELOG.md).

## 0.7.0

Talia 0.7 is a modeling language and model checker for concurrent and distributed systems.
Talia is in beta. The language and command line may change before 1.0.
See the [compatibility policy](../reference/compatibility.md) and
[known limits](../reference/known-limits.md) for each engine.

### Language and formatting

- Write a [`.tal` model](../learn/tutorial.md) with state variables, actions, `env action`,
  steps, scenarios and named specs. The [language](../reference/language.md) supports `fair` and
  `strong fair` assumptions and `expect` clauses.
- Check safety and step invariants, reachability (`reach`) and temporal liveness.
- Organize models with processes, modules (`use`) and instances (`inst`, `maps`). Use `refines`
  to check refinement.
- Split a model across files and manage
  [project dependencies](../learn/projects-and-dependencies.md).
- Format files with `talia fmt` or check for differences with `talia fmt --check`.

### Checking engines

| Feature | Summary |
| --- | --- |
| Native explorer | Default explicit-state engine with 128-bit fingerprints, `--exact` full-state mode, multi-worker search (`--workers N`), and automatic disk spill under `--memory-limit` ([Engines](../learn/native-exploration.mdx)). |
| External and symbolic engines | `--engine tlc` (TLC), `--engine apalache` (Apalache), and `--engine symbolic` (statically linked Z3 5.1.0), plus `--engine parity` and `--engine parity-symbolic` cross-checks. |
| Determinism and budgets | `--deterministic` keeps reports and traces repeatable across worker counts, including at runtime errors and stops. `--max-states`, `--max-millis`, and `--timeout` bound runs, and `--disable-opt NAME` disables individual optimizations without changing verdicts ([Optimizations](../reference/optimizations.md)). |
| Stop reasons and exit codes | When a run stops, `stopped` records the cause and completed safety verdicts still stand. If a state budget, time budget, timeout or memory limit stops the run, Talia exits `1`. An interrupt returns `130`. A caught internal error returns `70`, or `101` if a panic prevents Talia from writing the report. See [CLI exit codes](../reference/cli.md) and [JSON formats](../reference/report-format.md). |

### Tools and integrations

| Tool | Summary |
| --- | --- |
| Workbench and MCP | `talia serve` opens the local web workbench ([Use the workbench](../learn/use-the-workbench.mdx)), and `talia mcp` exposes checking and trace inspection to coding agents over MCP. Both default to `127.0.0.1` and accept `--host ADDR`. |
| Editor and browser | `talia lsp` provides diagnostics, hover, definitions, semantic tokens, and formatting. The WebAssembly build runs the checker and diagram layout in the browser ([Browser wasm API](../reference/wasm.md)). |
| Lean trace replay | `talia check --certify` checks supported finite counterexamples and witnesses against the Lean reference semantics. It does not check lassos or `Holds` ([Lean certification](../reference/certification.md)). |
| TLA+ interoperability | Export `.tal` models to TLA+ ([Export to TLA+](../learn/export-to-tla.md)), or try experimental TLA+ import behind `--experimental tla-import` ([TLA+ import](../reference/tla-import.md)). |

### Packaging and installation

- Release archives for Linux x86-64 (glibc 2.31+), Linux ARM64 (glibc 2.31+), and macOS ARM64 with
  statically linked Z3 5.1.0, remapped build paths, and full third-party license notices.
- The Apple Silicon archive requires macOS 13.3 or newer.
- `scripts/install.sh` verifies archive SHA-256 checksums, installs into versioned directories,
  and updates the `~/.local/bin/talia` symlink ([Install](../reference/install.md)).
