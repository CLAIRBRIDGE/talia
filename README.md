<div align="center">
  <a href="https://talia.run/">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="site/public/brand/talia-wordmark-white.svg" />
      <source media="(prefers-color-scheme: light)" srcset="site/public/brand/talia-wordmark-black.svg" />
      <img alt="Talia" src="site/public/brand/talia-wordmark-black.svg" width="240" />
    </picture>
  </a>

  <p><strong>A human-friendly, type-safe language for modeling systems.</strong></p>

  <p>
    <a href="https://talia.run/">Website</a> ·
    <a href="#get-started">Get started</a> ·
    <a href="https://talia.run/docs/learn/why-talia">Docs</a> ·
    <a href="examples/public">Examples</a> ·
    <a href="https://discord.gg/4RF8W5gpVp">Discord</a>
  </p>
</div>

https://github.com/user-attachments/assets/81ba3be2-9756-4320-b273-d87861326d7b

> [!WARNING]
> **Talia is in beta and may change before 1.0.** The language, CLI and report formats are not frozen yet. See [Known limits](#known-limits).

Talia is a language for modeling systems of any kind, whether distributed protocols, concurrent apps, CI pipelines or business logic. It verifies your design, visualizes its behavior, and makes complex systems understandable to humans.

- **All-in-one binary.** Explicit-state checker, linked Z3 symbolic solver, TLA+ compiler, visual [Workbench](#workbench), formatter, LSP and MCP server ship in one executable, with no Java runtime or separate solver install needed.
- **Typed syntax, TLA+ semantics.** Static types, guarded actions, invariants, liveness checks, `reach` queries and shortest counterexample traces, with TLA+ export whenever you want to cross-check with TLC or Apalache.
- **Refinement and induction.** Check that a concrete design implements an abstract specification with refinement mappings (and inspect how concrete states collapse in the [Workbench](#workbench)), or prove invariants by induction with Z3.
- **Disk spill for large state spaces.** When exploration grows past RAM, the native checker moves state tables to disk under a configurable `--memory-limit`.
- **Cross-checked against TLC and Apalache.** Differential suites check native verdicts against TLC, bounded symbolic verdicts against Apalache, and fault-injection tests confirm compiler bugs are caught.

> [!NOTE]
> `talia setup` installs TLC 1.7.4. Native and compiler parity are qualified against TLC 1.7.4, and experimental TLA+ import is tested against TLC 1.8.0 (the Clarke release).

## Get started

Install the latest release and run a check:

```sh
curl -fsSL https://talia.run/install | sh
talia check model.tal
```

Or add the Talia agent skills for modeling, concurrency audits and experimental TLA+ import:

```sh
npx skills add CLAIRBRIDGE/talia
```

| Platform | Support |
| --- | --- |
| macOS 13.3+ (Apple Silicon) | Native binary via installer |
| Linux x86-64 / ARM64 (glibc 2.31+) | Native binary via installer or [Docker](https://talia.run/docs/reference/install#docker) |
| Windows | [WebAssembly in the browser](https://talia.run/) (native engine) or [Docker](https://talia.run/docs/reference/install#docker) for the full CLI |

[Other ways to install](https://talia.run/docs/reference/install) · [Write your first model](https://talia.run/docs/learn/tutorial) · [Set up your agent](https://talia.run/docs/learn/set-up-your-agent)

## Examples

### Check safety and liveness

A producer flips `x` to `True` and a consumer acknowledges by flipping it back ([handshake.tal](examples/public/drafts/handshake.tal)). Without fairness, the system can stutter forever in its initial state, so the liveness property fails as expected.

```talia
state p: Int
state c: Int
state x: Bool

init {
  p = 0
  c = 0
  x = False
}

action produce {
  require p == c
  next {
    p' = (p + 1) % 2
    x' = True
  }
}

action consume {
  require p != c
  next {
    c' = (c + 1) % 2
    x' = False
  }
}

step {
  choose {
    produce
    consume
  }
}

invariant payload_matches_phase { x == (p != c) }
temporal eventually_consumer { eventually { c == 1 } }

spec main {
  expect Counterexample for eventually_consumer
}
```

### Find a shortest path with `reach`

In the [TCP model](examples/public/ports/tcp/model.tal), a `reach` query asks Talia for the shortest handshake that leaves both peers in `Established`:

```talia fragment
reach both_established {
  all p in peers {
    connstate[p] == Established
  }
}
```

![Talia found a five-step TCP handshake. Peer A reaches Established on step four and peer B on step five, before the search hits its state limit.](.github/readme/handshake.gif)

### Switch engines or cross-check

Run bounded symbolic checking with the bundled Z3 solver, or compare the native engine against TLC on the same model:

```sh
talia check model.tal --engine symbolic --length 10
talia check model.tal --engine parity
```

## Workbench

Run `talia serve model.tal` to open the browser Workbench. It watches your `.tal` files for saves, re-runs checks, and lets you inspect system overviews, decision flows, traces, state graphs and refinement mappings visually.

### System overview and decision flow

See how inputs, actions and state variables connect across a model, and explore thousands of checked paths by filtering inputs or stepping through matching executions.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="site/public/workbench/decision-flow-dark.png" />
  <source media="(prefers-color-scheme: light)" srcset="site/public/workbench/decision-flow-light.png" />
  <img alt="Talia Workbench showing the Decision flow across 9,464 checked paths beside the System overview of inputs, actions and written state" src="site/public/workbench/decision-flow-dark.png" />
</picture>

### Trace stepping and action diagrams

Inspect counterexamples and liveness lassos step by step alongside generated state-transition diagrams, variable diffs and exact source locations.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="site/public/workbench/overview-dark.png" />
  <source media="(prefers-color-scheme: light)" srcset="site/public/workbench/overview-light.png" />
  <img alt="Talia Workbench showing an order state diagram, per-order transition grid, counterexample lasso and changed-state details" src="site/public/workbench/overview-light.png" />
</picture>

### Explored state graph

Explore the full reachable state space with failing traces highlighted on the graph, or click **Walk from here** to step through alternative branches manually.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="site/public/workbench/state-graph-dark.png" />
  <source media="(prefers-color-scheme: light)" srcset="site/public/workbench/state-graph-light.png" />
  <img alt="Talia Workbench showing the full state graph with a six-step counterexample path highlighted" src="site/public/workbench/state-graph-light.png" />
</picture>

### Refinement mappings

Verify that a concrete implementation refines an abstract spec and see how concrete states collapse into each abstract state group.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="site/public/workbench/refinement-dark.png" />
  <source media="(prefers-color-scheme: light)" srcset="site/public/workbench/refinement-light.png" />
  <img alt="Talia Workbench showing a lease-lock refinement mapping with abstract states on the left and grouped concrete states on the right" src="site/public/workbench/refinement-light.png" />
</picture>

### Follow your agent live (MCP)

Connect your coding agent to `talia mcp --root /path/to/repo`, or attach an HTTP-capable MCP client to `POST /mcp` on a running `talia serve` process, to share a live Workbench session in your browser. As the agent opens models and runs checks, it can highlight a failing counterexample on your screen, filter decision flows, step to the exact state that broke an invariant, and add or focus views on the canvas while walking you through the bug.

[Use the Workbench](https://talia.run/docs/learn/use-the-workbench) · [Set up your agent](https://talia.run/docs/learn/set-up-your-agent)

## Tools

| Command | What it does |
| --- | --- |
| `talia check` | Run explicit-state, symbolic (Z3), TLC, Apalache or parity checks |
| `talia compile` | Emit TLA+ modules and configuration files |
| `talia serve` | Open the interactive Workbench trace explorer in your browser |
| `talia view` | Render and inspect state graphs |
| `talia fmt` | Format Talia source files |
| `talia setup` | Install optional external checkers (TLC) |
| `talia lsp` / `talia mcp` | Language server for editors and MCP server for coding agents |

## Testing and conformance

| What we test | How we check it |
| --- | --- |
| Native checker | Compare verdicts from Talia and TLC across properties that hold and properties that fail. |
| Symbolic checker | Compare verdicts and shortest trace lengths from Z3 and Apalache up to bound 10. |
| Compiler | Compare initial states, reachable states and transitions of compiled models against independently written TLA+ specs. |

Fault-injection tests also mutate the compiler and verify the test suite catches every fault. See [Comparing checker results](tests/README.md#comparing-checker-results) and [Release qualification](tests/README.md#release-qualification) (Linux x86-64, Linux ARM64 and macOS ARM64 from the same qualified source).

## Repository

| Directory | Contents |
| --- | --- |
| [`src/`](src/) | Compiler, native checker, linked Z3 symbolic engine, CLI, LSP and MCP |
| [`examples/public/`](examples/public/) | Hand-written models and ported TLA+ specifications |
| [`proofs/`](proofs/) | Lean 4 soundness proofs and reference evaluator |
| [`serve-ui/`](serve-ui/) | Interactive Workbench web UI |
| [`site/`](site/) | Documentation site and WebAssembly playground |
| [`skills/`](skills/) | Skills for coding agents |

## Known limits

- **Windows.** No native Windows binary is planned; WSL and building from source on Windows are outside release testing and support.
- **Memory on macOS.** The native checker starts spilling to disk at 75% of RAM and stops at 90%. Under a tight `--memory-limit`, a run that exports a graph on Linux may finish without one on macOS.
- **Symbolic checker (Z3).** Relies on upstream Z3 (as Apalache does), so upstream Z3 bugs or timeouts apply until fixed upstream or worked around.
- **WebAssembly.** Supports the native engine only; use the CLI for Z3, TLC or Apalache.
- **TLA+ import.** The experimental importer covers a subset of TLA+ and checks the translated model. Use `--engine parity` to compare against TLC on the original spec.

See [Known limits in Talia 0.7](https://talia.run/docs/reference/known-limits) for measurements, engine limits and workarounds.

## Contributing, citation and license

Questions and ideas are welcome on [Discord](https://discord.gg/4RF8W5gpVp) and in [GitHub issues](https://github.com/CLAIRBRIDGE/talia/issues). Before sending a pull request, open or agree on an issue first so we stay aligned on scope; see [CONTRIBUTING.md](CONTRIBUTING.md) for build and test instructions.

If you use Talia in research, cite your version using [CITATION.cff](CITATION.cff).

Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option. The Talia name and marks are covered separately in [TRADEMARKS.md](TRADEMARKS.md).
