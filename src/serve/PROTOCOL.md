# Talia serve protocol

Protocol version: `talia-serve-v1`.

The server listens on one address: `127.0.0.1`, or the address that `--host`
names. Every HTTP response has
`X-Talia-Protocol: talia-serve-v1`. Every JSON object at an endpoint or in an
SSE event has `"protocol":"talia-serve-v1"`. The HTML page also declares the
version in `<meta name="talia-protocol">`.

The server answers only requests whose `Host` header names it. A port is 80
when the `Host` or the origin gives none.

- On a loopback address (the default `127.0.0.1`, or a loopback address that
  `--host` names) the names are `127.0.0.1`, `localhost` and `[::1]`, written so
  in any case of letters, and the bound address. The port of the `Host` is not
  compared with the port of the server, so a tunnel or a relay whose local port
  differs works.
- On any other address the only name is that address, IPv6 in brackets, with the
  port of the server. Addresses compare as addresses: `[2001:DB8::1]` and
  `[2001:db8:0:0:0:0:0:1]` are one address. `[::ffff:192.0.2.10]`, the
  IPv4-mapped form, is not `192.0.2.10`. A tunnel or a reverse proxy in front of
  this address sends its own name or port, and is refused.

Any other `Host`, or no `Host`, gets `403`. This stops a DNS rebinding page from
reading the model. A request with an `Origin` header, a `GET` included, must come
from the server's own page: the origin must be `http://`, one of those names, and
the port of the `Host`. Any other origin, including `null`, gets `403`, so a page
of another site cannot open an event stream and take the place of the page that
an agent works on. A request with no `Origin`, such as one from `curl`, passes.
When a request has two `Host` headers, the first counts. The `403` body has the
shape described in [Other requests](#other-requests).

JSON fields are additive within this protocol version. Consumers must ignore
unknown fields. A missing documented field is a protocol error. All source
positions use one-based `line` and `column`; `start` and `end` are zero-based
UTF-16 code-unit offsets for editor protocol compatibility.

## `GET /`

Returns `200 text/html`. The response is a self-contained UI with inline CSS
and JavaScript. It fetches the model, opens the event stream, and runs checks
only after a user request. It has no external resources.

## `GET /api/model`

Returns `200 application/json` for both valid and invalid source. Consumers
replace their complete current model with each response.

```json
{
  "protocol": "talia-serve-v1",
  "sources": ["model.tal", "companion.tal"],
  "model": {"format": "talia-view-v1", "files": ["model.tal", "companion.tal"], "...": "..."},
  "diagnostics": []
}
```

`model` is the `talia-view-v1` object that `talia view --json` prints for the
same sources, so the page, the CLI and the HTML view describe one model. Its
fields are documented in [JSON formats](../../docs/reference/report-format.md#talia-view-v1-json).
The page draws one diagram per entry of `model.machines`, lists
`model.actions` with their `reads` and `writes`, and `model.properties` with
their `reads`. Each property also has `body`, the authored source text of its body
(`{source, span}`, or `null` for a generated span), and a temporal property has
`parts`, each `always` and `eventually` in source order as `{operator, body}`.

`refines` lists each `refines` clause of each spec, in source order; it is `[]` when the
model has none, and when the model does not compile. Each entry:

| Field | Type | Meaning |
| --- | --- | --- |
| `spec` | string | The spec that has the clause. |
| `instance` | string | The mapped instance that the clause names, as written. A `POST /api/refinement` request names it. |
| `reference` | string | The reference spec, as the clause names it (`spec_lock.main`). |
| `indexed` | boolean | `true` for an indexed instance, or one reached through an indexed instance. |
| `maps` | array | One entry for each state of the reference: `state` (its name), `text` (the source text of its map, or `null` when Talia has no source text for it) and `source` (`file`, `line`, `column`). |
| `job` | string | The `property` of the clause's job in a check report (`spec_lock.main`). |

On a read, parse, or static check error, `model` is `null` and `diagnostics`
contains one diagnostic:

```json
{
  "protocol": "talia-serve-v1",
  "sources": ["broken.tal"],
  "model": null,
  "diagnostics": [
    {
      "stage": "parse",
      "message": "expected declaration",
      "source": {
        "file": "broken.tal",
        "line": 1,
        "column": 1,
        "start": 0,
        "end": 0
      }
    }
  ]
}
```

`stage` is `read`, `parse`, or `check`. `source` is `null` for a read error.

## `GET /api/events`

Returns `200 text/event-stream`. The first bytes are an SSE comment. Each
stream is one page. Next comes a `page` event with the page's id, which the page
sends with its views, and `agent`, true while an agent works on this page:

```text
event: page
data: {"agent":true,"id":3}

```

The server sends a new `page` event when `agent` changes. An agent works on the
page the person used last, either over `talia mcp` stdio or after a client posts
to `POST /mcp` on `talia serve`. The page closes its stream while its tab is
hidden, so an agent can work only on a
visible tab. A tab that comes back opens a new stream and gets a new id. The server
polls source modification times and lengths about every 300 ms. After any input
changes it sends a full replacement model payload, including error payloads:

```text
event: model
data: {"protocol":"talia-serve-v1","sources":[...],"model":{...},"diagnostics":[]}

```

After a valid replacement model is sent, the server starts a bounded native
preview. The server runs one preview for each source change and sends its result
on every open event stream. A newer source change cancels the previous preview. Each scenario is
limited to about two seconds or 200,000 discovered states. The stream has no
heartbeat guarantee; clients should use normal `EventSource` reconnection
behavior.

A completed preview is sent as a `preview` event:

```text
event: preview
data: {"protocol":"talia-serve-v1","preview":true,"format":"talia-check-v1","jobs":[...],"warnings":[],"diagnostics":[]}

```

It contains every non-temporal job for every scenario and uses the same job
shape as `POST /api/check`, with `engine:"native"`. If the time, state, or
cancellation bound is reached before a job is decided, that job has
`actual:"NotChecked"` and `error:"bounded preview incomplete"`. Results already
decided before the bound, including counterexamples and their traces, remain in
the payload. A cancelled generation is not sent after a newer save.

When an agent opens another model in a `talia mcp` session (its `open` tool),
every open stream gets an `opened` event with the names of the new model's
files, and the server then closes the stream. The page reloads, so it starts on
the new model with no runs of the old one:

```text
event: opened
data: {"protocol":"talia-serve-v1","sources":["other.tal"]}

```

A session started with no model sends the model payload with `model:null` and
the diagnostic `no model is open: the agent opens one with the open tool`.

A `view` event carries a command that an agent sent through `talia mcp` (see
`POST /api/views`). A command goes to one page only: the page the person used
last, or the page the agent named. A stream gets only the commands sent after it
opened:

```text
event: view
data: {"action":"show","view":{"kind":"grid","x":"connstate[B]","y":"connstate[A]"}}

```

`action` is one of:

- `show`, with a `view` of kind `grid` (axes `x` and `y`), `sequence`,
  `timeline` or `matrix`;
- `hide`, with the `id` of a view;
- `arrange`, with `rows`: a list of rows, each a list of drawings. The page
  puts each row left to right and the rows top to bottom, and a drawing that the
  rows leave out goes in one more row at the end. Drawings are `machines`,
  `states` (the main grid and every added grid), `sequence`, `timeline` and
  `matrix`;
- `focus`, with a `drawing`, which zooms the page to that drawing;
- `tidy`, which lets the page arrange every drawing by itself again;
- `select`, with `report`, a `talia-check-v1` report of the agent's check, and
  `job`, the index of a job in it that has a trace. The page adds the report to
  its runs and shows that job's trace at its last step;
- `step`, with `index`, which moves the page to that step of the trace or walk
  on show, as a click on the step does. Step 0 is the initial state; an index
  outside the path is refused.

The page applies the command as its Add view menu, a view's remove button, a
double click on a drawing's move handle or its Tidy button would, and then posts
its views.

## `POST /api/check`

Runs a full native check by default, like `talia check`. Start the server with
`talia serve ENTRY --engine tlc` to use the TLC pipeline for full checks, or
`--engine native` to select native explicitly. On-save previews always use native.
Both full-check engines stop after the time of `--timeout SECONDS` (default 60) and check
assumption dependencies.
The engine is fixed when the server starts; request bodies do not select it.
The request body may be empty, or it may be a JSON object with optional
`scenario` and `property` arrays and optional `graph`, `graph_on_server`, `decision_flow`, `human`
and `kept` booleans:

```json
{
  "scenario": ["two_workers"],
  "property": ["consistent_progress", "<structural>"]
}
```

Omitted or empty arrays select all names of that kind. Repeated values within an
array form a union; scenario and property filters are ANDed. A scenario name
selects that configured case. A spec name selects only its direct spec case and
does not select scenarios based on it. `<structural>` is the exact property name
for the generated structural/type job. Unknown names and valid combinations
matching zero jobs return 422 without starting the check engine. Invalid JSON,
non-array selection fields, non-string array elements, and unknown request fields
return 400.

With `"graph": true`, the report has `graph`, the completed native graph with the same
fields as `--graph` in `talia-check-v1`, if its JSON fits the graph size limit
(`GRAPH_JSON_LIMIT` in `src/budget.rs`).
Otherwise `graph` is absent and `graph_omitted` gives the reason: `too_many_states`,
`incomplete` (a timeout, an interrupt, an error or any other stop), or `engine` (the
server runs TLC). A client must read a result as complete only from the jobs, never from
`graph_omitted`. Without the field, the response has neither `graph` nor `graph_omitted`. A graph
request uses the ordered search path, which can be slower.

With `"graph": true` and `"decision_flow": true`, native exploration allows up
to twice the ordinary graph limit for temporary capture. A graph within the
ordinary limit is returned as usual. For an oversized graph the response keeps
`"graph_omitted": "too_many_states"` and may include a `decision_flow` object
within the ordinary limit. The table requires a complete, unreduced search of
one spec and scenario with disjoint paths that take the same distinct actions
in the same order. `actions` lists those names. `columns` names scalar variables,
`values` lists each column's domain and `rows` gives the terminal state's domain
indices for each initial state in order. Intermediate values can be inferred
only for variables with a single writer after that action. The kept result
includes this table for the same source revision.

With `"graph_on_server": true` as well, the graph stays on the server. The report
has no `graph`, and has `"graph_kept": true` and `run`, the number of the run, when
the server keeps a graph for it;
the client then asks for the grid at [`POST /api/grid`](#post-apigrid), so it never
holds the graph of a large model. `graph_omitted` keeps its meaning when there is no
graph. A result that is not kept (one with a timeout or a tool error) keeps its
`graph` in the report. Without `graph_on_server`, nothing changes.

A run that stopped has `stopped`, the cause of the stop, as in `talia-check-v1`
(for example `"the timeout"`); a run that did not stop has no `stopped` field.

With `"human": true`, the report has `human`, the text report of the same run as
`talia check` prints it, without color. Without the field there is no `human`.

A job of a spec with a `view` has a `view` object (see
[the report format](../../docs/reference/report-format.md#the-view-of-a-job)). A
result under a view that Talia cannot prove safe is conditional: its `matched`
is false. The server never accepts such a result: a request with the field
`unverified_view` returns `400`. The only way to accept it is `talia check
--unverified-view --json > FILE`, shown with `talia serve --report FILE`; that
result keeps `view.accepted: true` and the mark.

The server keeps each full result while the source does not change. The same
request at the same source gets the kept result with no new search, and the
report has `"cached": true`. A result with a timeout or a tool error is not kept.
A full native check of this endpoint keeps each seen state in full. The `check`
tool of `talia mcp` keeps its results here too; its search takes fingerprints by
default, as `talia check` does. A request of this endpoint never gets such a result
for its own selection, but `"kept": true` gives the newest kept result of either
kind, with its `fingerprint_collision` warning.

A full native check keeps to `--memory-limit MB` of `talia serve` or `talia mcp`,
as `talia check --memory-limit` does; without it, it has no memory limit.

With `"kept": true`, the server starts no search. It answers with the newest
kept result of the current source. If it has none, and the server was started
with `--report FILE`, and the source is the one it started with, it answers with
that file: the output of `talia check --json`, with `protocol`, `"cached": true`
and `report_file`, the name of the file, and without `sources`. The file must be
a result of the model on show: its `sources` (the text, or the hash, of each file
that the check read) must equal the files that the server loads, in their order.
Otherwise the status is `422`, and the diagnostic names the first file that
differs, for example `r.json is the result of another version of the model: lib.tal
is not the text that the check read`. A file with no `sources` is refused too. The
server prints the same message as a warning when it starts. A graph in a file with
jobs of several scenarios is left out, because it is the graphs of the scenarios
joined into one; a job that the run did not select (`"reason": "not selected"`)
does not count. A graph larger than the page can draw in time (3,000,000 bytes of compact
JSON) is left out with `graph_omitted: "too_many_states"`, unless the request has
`"graph_on_server": true`: then the graph stays on the server whatever its size,
and the answer has `"graph_kept": true` in its place. The server keeps the text of
the file's graph as it is, so the keys of its values keep their order. A file of
`talia check --json --graph-dir DIR` has `graph_dir` in place of `graph`: the
graph folder, and `graph_run`, the run id of the folder. The server tries the path
from the folder of the file, the path as it is, and a folder of that name beside
the file, and takes the first whose `meta.json` has `run` equal to `graph_run`
and the `sources` of the model on show. No such folder: the grid answers `422`.
The server reads the folder for the grid with no size limit; the answer has
`"graph_kept": true` with `"graph_on_server": true`, and else
`graph_omitted: "too_many_states"`. If there is no result, the status is 204
with an empty body.

A completed request returns `200 application/json` in the `talia-check-v1`
format with the serve protocol fields added:

```json
{
  "protocol": "talia-serve-v1",
  "format": "talia-check-v1",
  "busy": false,
  "selection": {
    "scenario": ["two_workers"],
    "property": ["consistent_progress", "<structural>"],
    "selected": 2,
    "total": 12
  },
  "warnings": [],
  "jobs": [
    {
      "property": "everyone_eventually_finishes",
      "scenario": "two_workers",
      "spec": "main",
      "source": {
        "file": "model.tal",
        "line": 100,
        "column": 1,
        "start": 2000,
        "end": 2100
      },
      "expected": "Counterexample",
      "actual": "Counterexample",
      "matched": true,
      "trace": {
        "steps": [
          {
            "index": 0,
            "initial": true,
            "action": {
              "name": "Initial predicate",
              "arguments": [],
              "source": null
            },
            "changes": [
              {"path": "phase", "before": null, "after": "Publish"}
            ]
          }
        ],
        "end": {"kind": "stuttering", "step": 0}
      },
      "error": null,
      "reason": null,
      "engine": "native",
      "bound": null,
      "states": 4145,
      "transitions": 8290,
      "diagnosis": {
        "kind": "fairness_gap",
        "actions": [
          {
            "name": "observe_neighbor",
            "arguments": [{"name": "id", "value": 0}],
            "env": false,
            "enabled_pattern": "continuous",
            "suggested_fairness": "fair(observe_neighbor)",
            "from_step": 1
          }
        ]
      },
      "depends_on": []
    }
  ],
  "diagnostics": []
}
```

`expected` is `Holds`, `Counterexample`, `Witness`, `Unreachable`, or `Deadlock`.
`actual` is one of those values, `BoundedHolds`, `BoundedUnreachable`,
`Timeout`, `ToolError`, `NotChecked`, or `NotViolatedInSimulation`.
`NotChecked` is used when a bounded native preview does not finish. `matched`
compares expected and actual; UI status must use it rather than treating a
counterexample as an unconditional failure.

`selection.scenario` and `selection.property` echo the requested filters after
duplicate removal. `selected` and `total` count logical planned jobs, not engine
copies. Jobs outside the selected scope remain in `jobs` with
`actual:"NotChecked"`, `matched:false`, `reason:"not selected"`, no trace, and
no error. They preserve coverage visibility and do not affect command-line exit
status. Under `--engine parity` on the command line, each unselected logical job
has one TLC and one native record. Selection changes neither expectation
precedence nor expectation targeting: an `expect ... for` clause never filters a
run.

When a deadlock is reachable and not allowed, `reason` on a native job says what
the job knows: `no failure found`, `no witness found`, `not checked`,
`not checked; holds with allow Deadlock`,
`not checked; has a counterexample with allow Deadlock`, or `deadlock reachable`.
After a stop, `reason` is `search stopped` or has the prefix `search stopped: `. A
counterexample or witness that the search found before the stop keeps `matched` by its
own `expect`; any other job that the stop cut short has `matched` false even when
`actual` equals `expected`, and the report has `stopped`. After a
run-time error, a job whose own counterexample or witness (or a tautology) meets
its `expect` is matched and has no stop mark, while another job of the search
fails with the error.

The command-line Apalache engine reports `BoundedHolds` when it finds no
invariant violation through its requested length, and `BoundedUnreachable` when
it finds no reachability witness through that length. These results do not prove
`Holds` or `Unreachable`, never satisfy either expectation, and are informative:
`matched` is `null` and they do not make the command fail. A found violation or
witness remains definitive and has a Boolean `matched` value. Against an
expected `Counterexample`, `Witness` or `Deadlock`, a bounded run that finds
none is a mismatch: `matched` is false. Temporal jobs are
`NotChecked` under Apalache.

The command-line native simulator reports `NotViolatedInSimulation` when its
sampled behaviors contain no invariant violation. This is not an exhaustive
result: it never satisfies an `expect` clause, and `matched` is always false. A sampled
invariant violation remains `Counterexample` and carries its sampled trace.

`engine` is `tlc`, `native`, or `apalache`. `bound` is the requested Apalache
computation length or native simulation depth and is `null` for exhaustive
checks. `states` is that engine's
distinct-state count, or `null` when no count is available (for example, an early
TLC tool failure or timeout). `transitions` is the native explorer's transition
count and is `null` for TLC and Apalache.

The native scale controls are command-line-only. `--workers` selects the
level-synchronous explorer thread count, `--fingerprint` changes visited-state
identity and adds a collision-probability warning, and `--memory-limit` controls
the run budget whose native share can spill the exact state table below the
per-user Talia cache. `--simulate` with
`--depth` and optional `--seed` selects sampled behaviors. The serve preview
keeps its fixed bounded exact-native configuration, and `POST /api/check`
uses the engine selected by `talia serve --engine` (native by default); these
scale flags are not serve options and are not accepted in HTTP request bodies.

`diagnosis` is `null` except for temporal counterexamples whose repeating end
can be decoded by the native explorer. `kind` is `fairness_gap`,
`deadlock_like_end`, or `no_fairness_gap`. Each fairness-gap action includes its
source name and arguments, whether it is an environment action, an
`enabled_pattern` of `continuous` or `intermittent`, the suggested `fair(...)`
or `strong_fair(...)` conjunct, and `from_step` for continuous enablement.
Two more patterns explain why a fairness of the spec does not rule the run out;
their `suggested_fairness` is empty: `no_change` (the action's step changes no
state where the run stays) and `step_cannot_take` (a fair action is enabled by
its own guard at `from_step`, but a guard on the path of the step to it is false
there, so `fair a`, a fairness of the steps that the step can take, does not count it;
its `clause` is that fair clause, `fair a` or `strong fair a`; `step_calls` is false when
no path of the step calls the action, and `own_guard` is false when the action has no
`require`; no other pattern has these three fields).
When the repeating end is a loop, `loop_actions` lists the actions the loop takes
(omitted for stuttering).

`depends_on` is always present. For a temporal job that holds under a fair spec,
it lists each fairness conjunct whose one-at-a-time removal produces a
counterexample:

```json
[
  {
    "text": "fair worker_progress",
    "source": {"file": "simple-fair.tal", "line": 10, "column": 3, "start": 250, "end": 271},
    "meaning": "fair to the action as a whole"
  }
]
```

`meaning` says what the clause covers :
`fair to each <parameter> separately` (`fair to each (<p>, <q>) separately` for
several) for an action or branch with parameters, `fair to the action as a whole`
or `fair to the branch as a whole` for one without, and `fair to this one
instance only` for a clause with arguments such as `fair serve(0)`. The page
shows it after the clause and as the hover of that line. Serve adds `meaning`;
the `talia check --json` report does not carry it.

The `talia check --no-assumption-check` option skips these additional runs.
Serve full checks perform them by default with the selected engine. When the
passing run has more than 200000
distinct states the rechecks are skipped and `dependency_note` (omitted
otherwise) says so; `depends_on` is then empty.

`warnings` is always present. Each warning contains `kind`, `message` and a
source span. The kinds are `fairness`, `fingerprint_collision` and
`outside_tlc_range`; the last kind also carries the first out-of-range integer
in `value`. Serve checks currently emit `fairness` warnings for specs whose
fairness assumptions directly cover an `env` action or branch, or cover one
through a named branch.

`trace` is `null` when the selected engine did not produce a trace. `trace.end`
is `null`,
`{"kind":"loop","step":N}`, or
`{"kind":"stuttering","step":N}`. `step` refers to a trace step index.

Change values are JSON booleans, numbers, or strings. Compound values are
lossless tagged objects:

```json
{"map": [{"key": 0, "value": "Publish"}]}
{"set": [0, 1]}
{"sequence": ["Publish", "Done"]}
```

Only one check can run at once. A concurrent request returns `409`:

```json
{
  "protocol": "talia-serve-v1",
  "format": "talia-check-v1",
  "busy": true,
  "jobs": [],
  "warnings": [],
  "diagnostics": [
    {"stage": "check", "message": "a check is already running", "source": null}
  ]
}
```

Input errors, including unknown selection names or a zero-job selection, return
`422`; malformed request JSON returns `400`; engine discovery or execution setup
errors return `500` (for example, missing TLC when `--engine tlc` is selected).
Both use the same shape as the busy response with `busy:false`, no jobs, and a
diagnostic. Diagnostic stages are `read`, `parse`, `check`, `compile`, or `tool`.

## `POST /api/grid`

Answers the state grid of a result whose graph the server keeps (a report with
`"graph_kept": true`), so that a client gets the grid and never the graph. It
starts no search, and it answers while a check runs. The body names the result as
a check request does, with `scenario` and `property` arrays: the server takes the
kept result of the current source with a graph for that selection, and else the
result file of `--report`, while the source is the one the server started with.
With `"file": true` the server takes the result file only, and with `"file": false`
a kept result only. The page sends the `selection` of the report, and `file`: true
for a report with `report_file`, else false. The server makes the grid data of a
graph at the first request, keeps it with the result, and reads the graph again
only for a newer result file.

```json
{"scenario": ["two_workers"], "property": [], "run": 3}
```

`run` is the `run` of the check response. The server answers `409` when it no
longer holds that run (the source changed, or a newer check of the same
selection replaced it), so a page never gets the grid of a newer run for an
older one. Without `run`, the server takes its newest kept result of the
selection.

The answer gives the axes, as the page chooses them from a graph it holds:

```json
{
  "protocol": "talia-serve-v1",
  "candidates": ["phase[0]", "phase[1]", "published[0]"],
  "ranked": {"pairs": [{"x": "phase[1]", "y": "phase[0]", "hidden": 3}], "sampled": false},
  "auto": {"x": "phase[1]", "y": "phase[0]"},
  "states": 4145
}
```

`candidates` are the values that can be an axis: each has 2 to 8 distinct values.
`ranked` scores each pair of the first 24 candidates by what it hides: the states
that share a cell plus the steps that stay inside one, least first; `sampled:true`
says the score counted an even sample of 2,000 states and 4,000 steps. `auto` is
the pair the page shows first, or `null` when there are fewer than two candidates.
`states` counts the states of the graph.

With `axes`, the answer also has `grid`, the grid of those axes:

```json
{
  "scenario": ["two_workers"],
  "axes": {"x": "phase[1]", "y": "phase[0]"}
}
```

```json
{
  "grid": {
    "x": "phase[1]",
    "y": "phase[0]",
    "cols": ["Publish", "Observe", "Done"],
    "rows": ["Publish", "Observe", "Done"],
    "cells": [{"key": "Publish|Publish", "col": 0, "row": 0, "count": 4, "initial": true}],
    "links": [{"from": 0, "to": 1, "count": 6, "actions": ["publish"], "back": false, "blocked": false, "span": 1}],
    "shared": 4136,
    "steps": 8290,
    "inside": 7800
  }
}
```

`cols` and `rows` are the values of each axis in their drawn order. A cell holds
the states with one value on each axis: `key` is `row value|column value`, `col`
and `row` index `cols` and `rows` (`-1` for a state with no value there), and
`count` is how many states it holds. A link is the steps from one cell to another:
`from` and `to` index `cells`, `actions` are the actions of those steps, `back`
says a link goes the other way too, `blocked` says a straight line would cross a
cell, and `span` is the most cells it moves along one axis. `shared` counts the
states that share a cell with an earlier one, `steps` the steps that change the
state, and `inside` those that stay inside a cell. Both axes must be candidates;
any other axis returns `400`, because ordering the values of an axis tries every
order of them.

With `axes` and `cell`, the answer has `cell_states` and `cell_total` in place of
`grid`: the first 50 states of that cell, each as its values by name (the names of
the axes, such as `phase[0]`, and the text of each value), and how many states the
cell holds. `cell` names the cell by the text of its value on each axis, `null`
for no value there:

```json
{
  "axes": {"x": "phase[1]", "y": "phase[0]"},
  "cell": {"x": "Observe", "y": "Publish"}
}
```

```json
{
  "cell_states": [{"phase[0]": "Publish", "phase[1]": "Observe", "published[0]": "false"}],
  "cell_total": 12
}
```

When the server holds no graph for the request, the status is `404`. A body that
is not such an object, an unknown field, or a `cell` without `axes` returns `400`.
A graph that the server cannot read returns `422`. These answers have the shape
described in [Other requests](#other-requests).

## `POST /api/refinement`

Answers the observed quotient of one `refines` clause over the graph of a kept result: the
graph's states grouped by the value that the clause's `maps` give them, and the graph's steps
between and inside those groups. It starts no search, and it answers while a check runs. The
body names the kept result as a grid request does, and the instance of the clause:

```json
{"scenario": [], "property": [], "run": 3, "instance": "spec_lock"}
```

`instance` (required) is an `instance` of the model's `refines`; another name returns `422`.
`run` returns `409` when the server no longer holds that run, as for the grid. Without `run`,
the server takes its newest kept result of the selection, with a graph if it has one. Unknown
fields return `400`. The server keeps each answer with its result.

The answer has `protocol` and `instance`, and either `omitted` or the view. `omitted` says why
there is no view:

| `omitted` | Meaning |
| --- | --- |
| `not_run` | The server keeps no result of this selection: no check ran, or it stopped (a stopped check is not kept), or it gave a tool error. |
| `engine` | The result comes from TLC (`talia serve --engine tlc`), which gives no graph. |
| `not_requested`, `incomplete`, `too_many_states` | The kept result has no graph, for the reason that its `graph_omitted` gives. |
| `scenarios` | The result covers more than one scenario. Check one scenario. |
| `specs` | The result covers jobs of more than one spec. Each spec runs its own search, and the graph of the result is the union of their states, with no mark of which spec reached which state, so it is not the search of the clause's job. Check the clause's property alone (`"property": ["spec_lock.main"]`), or one scenario that one spec runs. |
| `indexed` | The instance is indexed, or reached through an indexed instance. |
| `symmetric` | A job of the result runs with `symmetric`: the graph holds one state of each orbit, and the other states of an orbit map to other values. |
| `unproved_view` | The spec has a `view` that Talia did not prove safe: two states that the view merges can map to two values. |
| `report_file` | The request names the result file of `--report` (`"file": true`), which this view does not read. |
| `too_many_groups` | The maps give the states so many values that the view in counts form is over 1,000,000 bytes. |

The view:

| Field | Type | Meaning |
| --- | --- | --- |
| `form` | string | `full` or `counts`. |
| `full_limit_bytes` | number | 200,000: the answer is in full form when the JSON of its view in full form is at most this many bytes. |
| `full_bytes` | number | The size of the JSON of the view's own fields in full form (the answer without `protocol` and `instance`), also in counts form. |
| `state_count` | number | The states of the graph. |
| `groups` | array | One group for each value of the maps, in the order of each group's first state in the graph. |
| `groups[].key` | object | The value: the name of each reference state to its value, in the value encoding of check traces. Two groups never have equal values. |
| `groups[].count` | number | The states of the group. |
| `groups[].initial` | number | The initial states of the group. |
| `groups[].initial_failed` | number | Those of them that fail the clause's init check: the reference spec has no start state with this value. |
| `groups[].initial_errors` | number | Those of them whose init check raised a run-time error: neither a pass nor a failure; the error is in `errors`. |
| `groups[].states` | array, full form | The graph ids of the states of the group. |
| `internal` | array | One entry for each group with steps inside it: `group` (an index into `groups`), `count`, `actions` (each action name to its count) and, in full form, `edges` (`[from, to, "action"]`). |
| `crossing` | array | One entry for each from group, to group and `reference_step` with steps: `from`, `to`, `reference_step`, `count`, `actions` and, in full form, `edges`. |
| `crossing[].reference_step` | boolean or null | The clause's step check, evaluated on each step of the entry: `true` when the step of the mapped values is a step of the reference spec, `false` when it is not, and `null` when the check raised a run-time error on the step (the error is in `errors`). |
| `errors` | array | Each run-time error of an init or a step check: `check` (`init` or `step`), `state` (for `init`) or `from`, `to` and `action` (for `step`), and `error`, the message. A check of a kept result does not raise one on a step that its search evaluated (the search stops at the error, and such a result is not kept), so an entry here comes from a step that the search did not need to evaluate. |
| `no_value` | array | The states whose maps cannot be evaluated: `{"state": id, "error": text}`. Such a state is in no group, and its steps are in no entry. |
| `violation` | object, optional | From the counterexample of the clause's job when its last step is a step between groups: `job`, `action`, `before` and `after` (the two values) and `crossing` (the index of its entry, absent when no entry matches). Absent when the job has no counterexample. |
| `states` | array, full form | Each state of the graph: `id`, `group` (absent for a state in `no_value`), `initial`, `values` (each state name to its value) and, on an initial state, `reference_init` (the init check of that state: `true`, `false`, or `null` after a run-time error). |

An action name is the name in the graph: no arguments, and the name of an action that the
reference module also has comes qualified (`lease_lock.acquire`). A step that leads back to its
own state is a step inside its group. The graph has no step that changes nothing, so a stutter
of the detailed model has no entry. A failed start shows in `initial_failed` and
`reference_init`; `violation` shows only a failed step. The ids and the order of the groups follow
the graph, which `talia serve` builds without `--deterministic`, so they agree with that run's
graph only.

The answer for `lease_lock.tal` of the [refinement page](../../docs/reference/modules-and-refinement.md),
in full form (abridged: `states` and `edges` left out):

```json
{
  "protocol": "talia-serve-v1",
  "instance": "spec_lock",
  "form": "full",
  "full_limit_bytes": 200000,
  "full_bytes": 2166,
  "state_count": 7,
  "groups": [
    {"key": {"owner": {"record": "None", "fields": {}}}, "count": 3, "initial": 1, "initial_failed": 0, "initial_errors": 0, "states": [0, 4, 6]},
    {"key": {"owner": {"record": "Some", "fields": {"value": 1}}}, "count": 2, "initial": 0, "initial_failed": 0, "initial_errors": 0, "states": [1, 3]},
    {"key": {"owner": {"record": "Some", "fields": {"value": 2}}}, "count": 2, "initial": 0, "initial_failed": 0, "initial_errors": 0, "states": [2, 5]}
  ],
  "internal": [
    {"group": 1, "count": 3, "actions": {"renew": 2, "tick": 1}},
    {"group": 2, "count": 3, "actions": {"renew": 2, "tick": 1}}
  ],
  "crossing": [
    {"from": 0, "to": 1, "reference_step": true, "count": 3, "actions": {"lease_lock.acquire": 3}},
    {"from": 0, "to": 2, "reference_step": true, "count": 3, "actions": {"lease_lock.acquire": 3}},
    {"from": 1, "to": 0, "reference_step": true, "count": 3, "actions": {"lease_lock.release": 2, "tick": 1}},
    {"from": 2, "to": 0, "reference_step": true, "count": 3, "actions": {"lease_lock.release": 2, "tick": 1}}
  ],
  "no_value": [],
  "errors": []
}
```

## `POST /api/graph`

Answers the explored state graph of a kept result, with the states of each trace of its jobs in that
graph. It starts no search, and it answers while a check runs. The body names the kept result as a
grid request does: `scenario`, `property`, `run` and `file`. `run` returns `409` when the server no
longer holds that run; unknown fields return `400`. The server keeps the answer with its result.

The answer has `protocol` and `limit_bytes` (200,000: the same limit as the full form of
`POST /api/refinement`), and either `omitted` or the graph. `omitted`:

| `omitted` | Meaning |
| --- | --- |
| `not_run`, `not_requested`, `incomplete`, `too_many_states`, `engine`, `scenarios`, `specs`, `report_file` | As for `POST /api/refinement`: no kept result, or a kept result with no graph, or a graph of more than one scenario or more than one spec's search. |
| `too_large` | The answer would be over `limit_bytes`; `bytes` gives its size. |

The graph:

| Field | Type | Meaning |
| --- | --- | --- |
| `bytes` | number | The size of the answer's JSON, this field included. With `too_large`, the size that the answer would have. |
| `state_count` | number | The states of the graph. |
| `states` | array | Each state: `id`, `initial`, `values` (each state name to its value, in the value encoding of check traces). |
| `edges` | array | Each step: `[from, to, "action"]`. The action name has no arguments; a step that leads back to its state is there, a step that changes nothing is not. |
| `reduced` | string, optional | `symmetric`: the search kept one state of each group of symmetric states; `view`: it kept one state of each class of the spec's view. Absent when the search kept every state. |
| `traces` | array, optional | For each job of the result with a trace: `job` (its property, as in the check answer), `states` (the graph id of each trace state, in step order; `null` for a state that is not a row of the graph: a state that a constraint stopped, or, in a check without full states (fingerprint mode), the last state of a step invariant's or a refinement's counterexample when more than one step from the state before it has the same action and arguments) and `loop` (the step where the loop of a lasso starts, as `end.step` of the trace; absent for a trace with no loop). Absent on a reduced graph. |
| `traces_omitted` | array, optional | `{job, reason}` for each job with a trace that has no entry in `traces`: `reduced` (the trace has the real states and the graph one state of each group or class, so its states are not all in the graph), or `not_stored` (the search kept no ids for this trace). |

The ids come from the search itself: each trace keeps the store id of each of its states when the check
captures a graph, and the server maps them to the graph's rows. A lasso's last state is the state where
its loop starts. The ids follow the graph of that run: `talia serve` checks without `--deterministic`.

## Native stepping

`GET /api/model` also returns `scenarios`, an array of names accepted by the
stepping start endpoint and by the `scenario` of a check. A scenario of a used module has its
short name when no other spec or scenario has that name, else its qualified name.
`unrun_scenarios` lists, with the same names, each scenario of `scenarios` that no spec runs (no
`run` names it): a check of it matches no job and returns `422`; it is `[]` when every scenario
runs, and when the model does not compile. When a spec has no explicit scenarios, its spec name is
used as the scenario name.

`POST /api/step/start` starts or replaces a walk session. The JSON body names a
scenario, and may name a `walk` key:

```json
{"scenario":"two_workers","walk":"5f0c2a9e-4b1d-4c3e-9a7f-2d8e6b1c0a43"}
```

The page chooses its key once when it loads, so each tab has its own walk, and
the walk does not end when the tab's event stream closes. A key is 1 to 64
letters, digits, `_` or `-`; any other key returns `400`. A body with no `walk`,
or with `"walk":null`, uses one shared session, which all such requests share.
The server keeps the walks of the 16 keys used last, and drops the one used
least recently when a start request brings a new key. A successors request for a
dropped walk returns `409`, and the page then starts its walk again.

The response returns every initial state. State IDs are opaque strings scoped to
the session. State values use the same lossless value encoding as check
traces.

```json
{
  "protocol": "talia-serve-v1",
  "scenario": "two_workers",
  "states": [
    {
      "id": "0",
      "values": [
        {"name": "published", "value": {"map": [{"key": 0, "value": false}]}}
      ]
    }
  ],
  "diagnostics": []
}
```

`POST /api/step/successors` accepts a state ID from a session, and the same
`walk` key as the start request:

```json
{"state":"0","walk":"5f0c2a9e-4b1d-4c3e-9a7f-2d8e6b1c0a43"}
```

It returns all transitions `step` can take from this state. `successor` is
another session-scoped state ID. `arguments`, `source`, and `changes` have the
same shapes used by check traces. `step_takes` maps every declared action of the
model (excluding `step`) to `true` when `step` can take that action from this
state (including through an inner action call) and `false` otherwise. This is
not the language predicate `enabled ACTION`: an action whose own guards hold can
still have `false` in `step_takes` when an outer guard in `step` (such as
`when ready { gated_work } else { arm }` while `ready` is `False`) keeps `step`
from reaching it.
When an action with `false` in `step_takes` fails at least one guard during the
step walk, the optional `blocked` array (omitted when empty) names that `action`
and its deduplicated failing `guards` spans (including guards in called inner
actions); an action that `step` does not reach from this state has `false` in
`step_takes` and no entry in `blocked`.

```json
{
  "protocol": "talia-serve-v1",
  "state": "0",
  "transitions": [
    {
      "action": "publish_flag",
      "arguments": [{"name": "id", "value": 0}],
      "source": {"file": "simple.tal", "line": 37, "column": 1, "start": 700, "end": 706},
      "changes": [{"path": "published[0]", "before": false, "after": true}],
      "successor": "1"
    }
  ],
  "step_takes": {
    "finished": false,
    "observe_neighbor": false,
    "publish_flag": true,
    "worker_progress": true
  },
  "blocked": [
    {
      "action": "observe_neighbor",
      "guards": [{"file": "simple.tal", "line": 47, "column": 11, "start": 1046, "end": 1066}]
    },
    {
      "action": "finished",
      "guards": [{"file": "simple.tal", "line": 57, "column": 11, "start": 1233, "end": 1257}]
    }
  ],
  "diagnostics": []
}
```

An empty `transitions` array is a deadlock. Runtime evaluation errors return
`422` with an `explore` diagnostic and its source span. Requests without a
started session return `409`; unknown state IDs return `404`. Source files are
recompiled for each request so parse, check, and compile errors are reported
instead of stepping a stale model.

## `POST /api/layout`

The request body is the plain-text input of the diagram layout engine, and the
`200 text/plain` response body is its output. The engine is
`src/view/diagram_layout.rs`, and `talia.wasm` exports the same engine as
`talia_layout`. The module comment in that file gives the input and output lines.
The server keeps no state for this request, and a client can call it several
times for one machine. A request while a check runs does not wait for the check.
Input that names no state returns `size 0 0`.

## `POST /api/views`

The page posts the views on its canvas whenever they change, and after each
`view` command. The body is a JSON object with `page`, the id from the `page`
event. The server keeps the last views of each page, and the views of the page
the person used last go to the `views` tool of `talia mcp`. Only the views of
the page that got a command answer that command. The server answers `200` with
`{"ok":true}`, or `400` when the body is not a JSON object, has no `page`, or
names a page that is not open.

When the person focuses the page, or clicks or types in it, the page posts
`{"page":3,"used":true}`, at most once a second. That page then gets the agent's
commands. A body with only `page` and `used` changes no views.

With the views, the page sends:

- `shown`: the views on the canvas, each with an `id`. `0` is the main grid and
  cannot be hidden. A grid has `x` and `y`; a sequence chart has `lanes`. A view
  that the path on show cannot draw has `drawn:false`.
- `available`: one entry for each kind of view, with `reason` when it cannot be
  added now. The grid entry lists `axes` and `pairs`, the axis pairs that hide
  least, each with `hidden`: the states that share a cell plus the steps that
  stay inside one. `sampled:true` says the score counted a sample of a large
  graph.
- `path`: the trace (`check`, `scenario`, `result`, `steps`, `step`) or walk
  (`scenario`, `steps`, `step`) on show, or `null`. `step` is the index of the
  step on show.
- `layout`: `placed`, `automatic` or `by hand`, and `drawings`, the place and
  size of each drawing on the canvas (`drawing`, `x`, `y`, `w`, `h`).
- `refused`: only after a command the page could not apply, with its reason.

## `POST /mcp`

Handles one Model Context Protocol JSON-RPC 2.0 message over Streamable HTTP
against the running workbench session (the same tools and session state as
`talia mcp`). The first `POST /mcp` request marks the session as serving an
agent so open pages receive a `page` event with `"agent":true` and accept view
commands.

A JSON-RPC request returns `200 application/json` with the JSON-RPC 2.0 reply.
A JSON-RPC notification (such as `notifications/initialized`) returns `202`
with an empty body. Any other method on `/mcp`, including `GET /mcp`, returns
`405 application/json` with `Allow: POST`. Requests obey the same `Host` and
`Origin` rules as every other endpoint.

## Other requests

Unknown paths return `404 application/json`. A known path with the wrong method
returns `405 application/json`. Malformed requests return `400 application/json`.
A request with a `Host` or an `Origin` that the server does not accept returns
`403 application/json`, before the server reads the path.
These responses contain `protocol` and a `diagnostics` array with a `request`
diagnostic.
