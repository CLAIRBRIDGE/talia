# Set up your agent

Give your coding agent the Talia skills for the work you want it to do, then choose how it will
run checks. Connect `talia mcp` when you want a shared Workbench page in your browser that the
agent can drive live as it checks models, selects counterexample traces, steps through states, and
opens views on the canvas. An agent with shell access can also read JSON directly from the CLI.
Both options need `talia` on the agent's `PATH`.

## Install the Talia skills

Choose a skill from the repository's `skills/` directory according to whether you're starting a
model, reviewing application code or bringing in a TLA+ spec.

| Skill | Purpose |
| --- | --- |
| [`skills/talia`](../../skills/talia/SKILL.md) | Write, check, and fix `.tal` models, follow canonical syntax from bundled examples, and report verdicts by their exact checker names. |
| [`skills/talia-audit`](../../skills/talia-audit/SKILL.md) | Audit existing application code for concurrency and ordering bugs by modeling interleaved steps in Talia. |
| [`skills/talia-workbench`](../../skills/talia-workbench/SKILL.md) | Drive Talia's live Workbench canvas over MCP to choose views, walk traces, explore alternative steps, and frame diagrams. |
| [`skills/talia-import`](../../skills/talia-import/SKILL.md) | Experimental workflow for importing and checking `.tla` + `.cfg` files with `--experimental tla-import` and comparing with TLC. |

Install the modeling, audit and workbench skills with the [Skills CLI](https://skills.sh/).

```sh
npx skills add CLAIRBRIDGE/talia --skill talia --skill talia-audit --skill talia-workbench
```

Add `--skill talia-import` to work with TLA+ files. Use `-g` to install the selected
skills across your projects. To list available skills first, run `npx skills add CLAIRBRIDGE/talia --list`.

## Connect the MCP server (`talia mcp`)

Start `talia mcp` at the root of the repository that contains your models. It serves the Model
Context Protocol over stdin/stdout using JSON-RPC 2.0 and starts a live Workbench server at
`http://127.0.0.1:4870` by default. Unlike a plain CLI wrapper, the agent shares that browser
canvas with you: it can switch models, run checks, highlight a failing counterexample, jump to a
specific step, and open or arrange state grids, sequence charts, timelines, and read/write
matrices while explaining what broke.

```sh
talia mcp --root /path/to/repo
```

Start `talia mcp` without an entry file to reuse the configuration for every `.tal` file
under `--root`. When the agent selects a model with `open`, the workbench reloads that
model. If you already have `talia serve` running in a terminal, you can also attach an
HTTP-capable MCP client directly to `http://127.0.0.1:4870/mcp` (or the bound host and port)
without starting a second server.

### MCP client config

To have the client start that server, replace `/path/to/repo` in the configuration with your
project directory. Most JSON-based clients, including Claude Code, Cursor and Windsurf, accept
the following entry. The configuration file path and outer key depend on the client.

```json
{
  "mcpServers": {
    "talia": {
      "command": "talia",
      "args": ["mcp", "--root", "/path/to/repo"]
    }
  }
}
```

For Codex (`~/.codex/config.toml`):

```toml
[mcp_servers.talia]
command = "talia"
args = ["mcp", "--root", "/path/to/repo"]
```

### Tools exposed by `talia mcp`

In a shared session, have the agent call `open` and verify the returned index before it calls
`check`. You can follow the same model in the browser at the address returned by `page`.

| Tool | What it does |
| --- | --- |
| `open` | Opens a `.tal` file under `--root`, returns its index, and reloads the workbench. Call `open` before `check` in root-only or reused sessions so the right entry file is loaded. |
| `model` | Lists files, scenarios, checks, state variables, actions, and diagram states with file and line spans. |
| `check` | Runs checks on the open model (`--engine native` or `tlc`) and returns the `talia-check-v1` JSON report. Always check MCP `isError` first, then parse `content[0].text` and inspect `stopped`. See the argument example below. |
| `select_trace`, `focus_step` | Highlights a counterexample trace (`job`, plus scalar `scenario` when needed) on the workbench page and moves to a specific step. If two specs share the same scenario and property name, read the JSON report directly. |
| `page` | Returns the workbench address. Open that address in a browser before calling the view tools. |
| `views`, `show_view`, `arrange_views`, `focus_view`, `tidy_views`, `hide_view`, `control_view` | Use `show_view` to add an `overview`, `decision`, `graph`, `claims`, `refinement`, `machine`, `grid`, `sequence`, `timeline` or `matrix` view, `control_view` to filter decision paths, select items, or step through traces and walks, and the other view tools to inspect and arrange open views. |

The following native `check` selects just the refund invariant for the tutorial's two-order
scenario. For `--engine tlc`, omit both `max_states` and `deterministic`, even if you would set
`deterministic` to `false`.

```json
{
  "scenario": ["two_orders"],
  "property": ["refunds_only_cancelled"],
  "timeout_seconds": 60,
  "exact": true,
  "max_states": 50000,
  "deterministic": true
}
```

`talia mcp` runs the native engine and TLC only. For symbolic (Z3) or Apalache
checks, have the agent invoke `talia check --engine symbolic --json` or
`--engine apalache --json` via the CLI. See
[`talia mcp`](../reference/cli.md#mcp) and
[use the workbench](use-the-workbench.mdx).

## CLI commands without MCP

Agents with shell access can use the JSON CLI directly without running an MCP
server:

| Command | What it returns |
| --- | --- |
| `talia validate model.tal` | Parse and type errors without running a check. |
| `talia fmt --write model.tal` | Canonical formatting in place. |
| `talia view --json model.tal` | State machines, actions, message flow, and the state each property reads. |
| `talia check --json model.tal` | Every job result, with a trace for each violation. |
| `talia check --json --stop-at-first model.tal` | On native, stops at the first counterexample, disallowed deadlock, or reach witness without finishing the search. |
| `talia check --json --property name model.tal` | One selected property. |
| `talia eval --json model.tal 'expression'` | Value of a constant expression. |

## Project instructions (`AGENTS.md` / `CLAUDE.md`)

Whichever interface you choose, tell the agent which file to check and how to handle incomplete
results. Paste these instructions into your repository's agent instructions file.

```text
This project has Talia models (*.tal). After you edit one:
1. Run `talia fmt --write` on the edited file.
2. Check the entry file with `talia mcp` if configured, or `talia check --json ENTRY.tal`:
   - Over MCP: call `open({"path": "path/to/entry.tal"})` first (verify the returned index or call `model`), then call `check`. Check `isError` first, then parse `content[0].text` and inspect `stopped`, each selected job's `matched`, `actual`, `error`, `incomplete`, and optional `trace` (skip jobs with `reason: "not selected"`).
   - Over the CLI:
     - Exit `2`: load, compile, or argument error (or a `--graph-dir` write error after checking).
     - Exit `130`: interrupted.
     - Exit `1`: a job did not match, a runtime error or conditional view blocked a pass, or the search stopped early. Inspect `stopped`, `matched`, `error`, `incomplete`, and `trace` when present (missing witnesses and tool errors have `trace: null`).
3. Do not change an `expect` clause or remove a property to make a check pass.
4. `BoundedHolds`, `BoundedUnreachable`, and `NotViolatedInSimulation` are not proofs, and `NotInductive` is not a reachable bug. Never report them as "holds" or confirmed bugs.
```
