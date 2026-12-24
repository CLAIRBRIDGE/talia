# The `talia serve` page

The source of `src/serve/ui.html`, which `talia serve` embeds with `include_str!`. Edit the code here, not that
file: the build overwrites it.

    bun install
    bun run dev      # http://localhost:3200/?m=tickets, rebuilt and reloaded on every save
    bun run build    # writes ../src/serve/ui.html

For hot reload on a real model, start `talia serve --port 14871 path/to/model.tal` in a separate terminal.
Run `TALIA_DEV_PORT=14871 PORT=4911 bun run dev` here to serve the UI and forward API calls to that local
process. The preview binds to loopback by default. Set `TALIA_DEV_HOST` to a specific trusted network
address to share it. Anyone who can reach that address and port can read the model and run checks.

The build needs Bun 1.4.3 (`BUN_VERSION` in `build.ts`) and stops with another version, because each version
minifies differently and the committed page must be the build of this source byte for byte. `just test-serve-ui`
runs `build.test.ts`, which checks that. Change `BUN_VERSION` only together with a rebuild of the page.

## Run the Workbench tests

Use Bun 1.4.3 and Node.js 20 or later. Bun runs the unit and lifecycle tests.
Node runs Playwright Test. Install the pinned Chromium headless shell once and
again when the Playwright version changes.

    bun install --frozen-lockfile
    bun run --bun install-browser
    cd ..
    just test-serve-ui

On Ubuntu, use `bun run --bun install-browser --with-deps` to install the system
libraries too. The browser comes from Playwright.

From the repository root, `just test-serve-ui-fixtures` checks the recorded
responses against `TALIA_BIN` or a local test CLI. It reports a skip when neither
is available unless `TALIA_REQUIRE_TOOLS=1` asks for a build.
`just test-serve-ui-browser` uses `TALIA_WASM` or builds the layout module.
`just test-serve-ui` runs both recipes.

CI checks the recordings where it builds the CLI. A separate job downloads the
WASM module from the same commit and runs `bun run check` in this directory.
You can repeat the checks separately after installing the dependencies.

| Command | What it checks |
| --- | --- |
| `bun run typecheck` | TypeScript in the page, tests and helpers |
| `bun test` or `bun run test` | All Bun tests, including new nested unit tests, the committed HTML and browser cleanup |
| `bun run test:pages` | Playwright tests in `e2e/*.pw.ts` using the layout module |

Keep Playwright cases under `e2e/`. Bun excludes this directory from discovery.
To inspect a failed page test, look under `test-results/` for its screenshot and trace.
Run `bun run playwright show-trace <path-to-trace.zip>` to inspect the trace locally.

Each page test starts a new fixture server on a free loopback port.
It opens the page through a non-loopback hostname over HTTP to reproduce
`talia serve --host` on another machine. In this context the browser omits
`crypto.randomUUID` and `navigator.clipboard`. The tests exercise the fallbacks in
`src/secure.ts` while checking a model, stepping through it and copying text.

Select-all and drag should copy names, counts, explanations, source locations,
values, trace steps and output. Keep controls, labels, key hints and status text
out of the selection. The rules at the end of `src/styles/shell.css` govern what
a user can copy inside a button.

`browser.test.ts` checks that closing a test or interrupting it leaves no browser
or profile directory behind.

`bun run dev` needs no Talia binary. It answers the API from `fixtures/`, and `?m=<name>` picks the recording:
`tickets`, `tickets_fixed`, `two_phase`, `jugs_fault`, `large_fails`, `large_passes`, `multi`, `long_trace` and
`loops`.
Walking by hand is derived from the recorded graph, so its steps have no arguments. `long_trace` is made up, to
test a 150-step trace and a loop. `loops` is made up too: the machine of `long_trace` with a return (`retry`) and a
self loop (`wait`), for the page test of the drawn arrows.
`fixtures/record-served.py` makes the recorded route answers (`refinement.recorded.json`, and the `*.model.json` and
some `*.check.json` files of models in the repository) from a running `talia serve`, and `just test-serve-ui` runs its `--check`: run
it without `--check` after a change of a route. The other fixture files are saved by hand, and the check prints their names.

The diagrams need `POST /api/layout`, which is the engine in `talia.wasm`. `bun run dev` loads
`../target/wasm32-unknown-unknown/wasm-release/talia.wasm`, or the file that `TALIA_WASM` names.

The protocol is in `src/serve/PROTOCOL.md`, and `src/types.ts` holds the fields this page reads.

## Exploring a pipeline with an agent

System overview shows source dependencies. Decision flow shows paths from a single checked scenario.
Both drawings can stay on the canvas. Use **6** and **7** to zoom to each drawing and **F** to fit
everything. The Talia wordmark opens the checks. On a flow, hover to preview a value, click to pin it,
then select **Play example** to follow one matching initial state through the live model.
Manual stepping pauses playback. **End** leaves the example and keeps the filters.

The flow requires a complete graph with one deterministic sequence of distinct actions from every
initial state. Each path counts once, regardless of how many paths share an output. A line connects
values observed together in adjacent columns. Pinning values intersects whole paths. The flow picks
a small set of single-writer outputs and groups related Boolean flags by prefix. Use the overview
for fields that the flow omits. Branching and cyclic models keep their existing views.

To drive the same page, launch the rebuilt `talia mcp --port 14871 path/to/model.tal` as the agent's
stdio server and open the URL from its `page` tool. For hot reload, point the dev server at that
same port and open the dev URL. The agent can read `views`, target a page by id, and use these calls.

| Tool | Example arguments |
| --- | --- |
| `control_view` | `{"action":"run"}` |
| `show_view` | `{"kind":"decision"}` |
| `arrange_views` | `{"rows":[["decision","overview"],["states"]]}` |
| `control_view` | `{"action":"filter","filters":{"origin":"Remote"}}` |
| `control_view` | `{"action":"play"}` |
| `control_view` | `{"action":"step","index":1}` |
| `control_view` | `{"action":"select","kind":"variable","name":"queue"}` |
| `focus_view` | `{"drawing":"overview"}` |

Check `views.busy` after starting a run. Choose drawings from the current layout and names and exact
labels from `decision.fields`. Filter commands replace the complete set of pins. Pass an empty object
to clear them. Playback follows the displayed trace or walk first. Use `clear` to leave a trace or
example before playing a different example. The page reports available walk choices for `take`,
the current step, selection, filters and remaining path counts.

### Large graphs in development

When the server omits a large graph, a trusted local graph export can supply the decision table.
Start at the repository root with one scenario and scalar columns.

    mkdir -p serve-ui/blob-report/flow
    talia check path/to/model.tal --json --graph-dir serve-ui/blob-report/flow/graph > serve-ui/blob-report/flow/check.json
    cd serve-ui
    uv run --no-project --with duckdb dev-flow.py blob-report/flow/graph blob-report/flow/graph.json
    bun dev-flow.ts blob-report/flow/check.json blob-report/flow/graph.json > blob-report/flow/decisions.json
    TALIA_DEV_PORT=14871 TALIA_DEV_FLOW=blob-report/flow/decisions.json PORT=4911 bun run dev

Use the same working tree and repository-relative entry path for the check and the MCP server.
The converter checks the run id. The proxy checks source paths, contents, scenario and graph counts
before attaching the table. Regenerate it after a model edit. The exported report can also be opened
directly from the repository root with `talia serve --report serve-ui/blob-report/flow/decisions.json`.
