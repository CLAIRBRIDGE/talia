---
name: talia-workbench
description: "Show an existing Talia model or check result in the live Workbench. Use when the person asks to open or arrange the Workbench, demonstrate a .tal model in the browser, walk through a counterexample or witness visually, explore an alternative transition, or share a live talia serve page. Drives the canvas over MCP. For writing, checking or repairing models and answering CLI questions use talia. For auditing application code use talia-audit. For importing TLA+ use talia-import."
---

# Talia Workbench

Drive the live Workbench canvas over MCP so the person sees the smallest set of drawings that answers their question, and explain in one line why each drawing is up.

**First gate:** if the question is answered by one drawing already on the page, call `focus_view` on it and leave the rest of the canvas alone. Do not dump a raw `talia serve` link without checking what is on the page, and do not open every available panel.

## 1. Connect and pin the open page

Use connected `talia mcp` tools when available. If `talia serve` is already running on loopback, talk directly to its Streamable HTTP endpoint at `POST /mcp` (direct `tools/call` works without `initialize`; omit `id` and the server returns HTTP 202 with an empty body):

```sh
curl -sS -H 'Content-Type: application/json' \
  --data '{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"views","arguments":{}}}' \
  http://127.0.0.1:4870/mcp
```

Check JSON-RPC `error`, then `result.isError`, then parse `result.content[0].text`. Only launch `talia serve` on loopback if nothing is serving the model yet.

- Call `page` for the URL (`page` works before a browser connects).
- Call `views` (takes no arguments). If it returns `No page is open`, give the person the URL and wait until they open it before sending view commands.
- When several tabs are open, `views` reports the last-used `page` and lists all tabs in `pages`. Pin that `page` ID on every subsequent view, trace and step call, and reacquire it after a reload.
- View commands time out after 8 seconds if the browser tab is throttled, and the command can still finish afterward. After a timeout, call `views` to inspect the actual canvas before retrying; never blindly repeat `next`, `take` or `hide_view`.

## 2. Choose the workflow by evidence needed

Do not conflate MCP `check` with browser graph runs. Pick one path first:

### A. Explain the model structure (no check needed)

Use `overview`, `machine`, `matrix` or `claims`. Avoid calling `open` on a model that is already loaded for layout-only work (`open` clears the previous check and selected trace).

### B. Walk a specific counterexample or witness

Call `open` only if switching files under `--root`, then:

```text
check({"scenario":["two_orders"],"property":["paid_orders_leave_paid"]})
select_trace({"job":"paid_orders_leave_paid","scenario":"two_orders","page":1})
focus_step({"step":0,"page":1})
```

- `check.scenario` and `check.property` are string arrays; `select_trace.scenario` is a single string and `job` is the report's `property`. Two specs sharing the same scenario and property cannot be disambiguated by `select_trace`.
- Inspect `stopped`, `actual`, `expected`, `matched`, `trace` and `error` (expected counterexamples and witnesses still deserve a walkthrough).
- `select_trace` requires nonempty `trace.steps` and lands on the last step automatically. Read `trace.end` before choosing a step: for liveness failures with a loop or stuttering suffix, jump to where the loop begins and state what never happens.

### C. Show the reachable graph, decision flow or refinement

A single-scenario native MCP `check` captures a bounded state graph on the server (omitting raw graph JSON from the tool reply, setting `graph_kept: true` and `run`). Follow with `select_trace` when walking a counterexample or witness, or trigger a page check when no trace is needed:

```text
control_view({"action":"run","name":"two_orders","page":1})
```

Poll `views` until `busy: false`, check `diagnostic`, then reread `available`. Multi-scenario or TLC checks do not keep a graph. A `grid` can fall back to the active trace alone; never describe a trace-only grid as the entire reachable state space.

## 3. Pick views from the person's question

Walk this table from the person's question, not by model size:

| Person's question | First choice | Gate |
| --- | --- | --- |
| What happened, in what order? | `timeline` | Trace or walk with at least two states |
| Which actors interacted? | `sequence` | At least two states and two machine lanes (two nontrivial scalar machines also qualify) |
| Which actions touch this variable? | `matrix` + `overview` | Loaded model |
| Which joint states are reachable? | `graph`, else `grid` | Completed native graph, single scenario and spec; `graph` draws at most 24 states |
| Which inputs lead to this outcome? | `decision` + `overview` | Complete qualifying pipeline run with one action sequence |
| How does this map to the reference? | `refinement` | Matching `refines` instance and eligible native graph (indexed refinements, symmetry or unproved views may omit rendering) |

View-specific rules:
- **`grid`:** Choose two distinct axes from `available[kind="grid"].axes` (each with 2 to 8 observed values). Prefer relevant pairs with low `hidden` (excess states in shared cells plus transitions within one cell), note `sampled` when present, and reuse an existing grid even if its axes are reversed.
- **`machine` and `refinement`:** Pass explicit `state` or `instance` from `views` rather than relying on defaults.
- **`decision`:** `control_view({"action":"filter","filters":{...},"page":1})` replaces all active filters using exact keys and labels from `decision.fields`; inspect `decision.matching` and reset with `filters: {}`.
- **`hide_view`:** ID `0` is the main grid and stays. Positive IDs renumber after each removal, so remove unwanted views in descending ID order or reread `views` between removals.

## 4. Arrange, walk and verify

`show_view` kinds map to `focus_view` and `arrange_views` drawing names as follows:

| `show_view` kind | Argument | `focus_view` / `arrange_views` drawing |
| --- | --- | --- |
| `grid` | `x`, `y` | `states` |
| `machine` | `state` | `machines` |
| `refinement` | `instance` | `refinement` |
| Other kinds | none | Same name |

Multiple grids share `states`, multiple machines share `machines` and multiple refinement sheets share `refinement`.

- Use exact names from `layout.drawings[].drawing` in `arrange_views`. Missing or duplicate names are rejected, and omitted visible drawings drop into an extra bottom row (include every visible drawing once when keeping `timeline` on the bottom row). `tidy_views` restores automatic layout.
- End with `control_view({"action":"fit","page":1})` to frame the whole canvas, or `focus_view` to zoom to one drawing.
- For live stepping, use `control_view` with `step`, `next` (wraps from the last trace step to `0`), `previous`, `play`, `pause`, `select` (`kind`: `action`, `variable` or `property`) and `clear` (can deselect the active trace).
- To test an alternative transition from the current step:

```text
control_view({"action":"walk","page":1})
# Read enabled transitions from choices in the returned views.
control_view({"action":"take","index":2,"page":1})
```

State clearly that the walk is an alternative execution, separate from the checker's counterexample.

**Verification gate:** before telling the person the page is ready, check the returned `page`, `path`, `currentStep`, `changes`, `shown` and `layout.drawings`. An entry with `drawn: false` is not visible, an already-open view needs no second `show_view`, and `graph` or `refinement` can render an omission notice even when open.

**Handoff example:**
> Staged `http://127.0.0.1:4870/` (page 1) on `paid_orders_leave_paid` (`two_orders`, step 3 of 3): `states` (`paid` vs `status`) beside `overview` so the stuck state is visible, with `timeline` below showing the refund order. Verified `shown`, `layout.drawings` and `currentStep` from the final `views` response.
