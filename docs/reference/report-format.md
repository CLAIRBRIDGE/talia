# JSON formats

Use `talia-check-v1` for check results and `talia-view-v1` for model structure. The static state
bound has its own format, `talia-bound-v1`. Clients that communicate with the local workbench
use `talia-serve-v1`.

The [compatibility policy](compatibility.md) describes which changes require a new format
version.

## Versioning and common types

Each JSON command writes one object followed by a newline. A later release may
add fields within v1, so consumers should ignore unknown fields.

- **Source spans:** `file` (string), one-based `line` and `column`, and
  zero-based UTF-16 code-unit `start` and `end` offsets.
- **Values:** JSON strings, numbers, and Booleans represent scalar Talia values.
  Collections use tagged objects so map keys remain lossless:

```json
{"map":[{"key":0,"value":"Ready"}]}
{"set":[0,1]}
{"sequence":["Ready","Done"]}
```

## `talia-check-v1` JSON

`talia check --json` (and the browser wasm checker) emit one `talia-check-v1`
object.

### Report fields

| Field | Type | Meaning |
| --- | --- | --- |
| `format` | string | Always `talia-check-v1`. |
| `bound` | object, optional | Static state-space bound ([`talia-bound-v1`](#static-bound-talia-bound-v1)). Present on CLI and browser check reports. Distinct from a job's `bound` field (symbolic search depth). |
| `graph` | object, optional | Completed native explored state graph when requested and at most 3,000,000 bytes. See [Optional explored graph](#optional-explored-graph). |
| `graph_omitted` | string, optional | Present instead of `graph` (or `graph_dir`) to say why no graph was written (`not_requested`, `incomplete`, `too_many_states`, `engine`, `memory_limit`, `interrupted`, or `write_failed`). |
| `graph_dir` | string, optional | Directory path holding graph files written by `--graph-dir`, in place of an embedded `graph`. Reusing an eligible directory replaces its previous graph files, so use a fresh directory for each retained report. |
| `graph_run` | string, optional | Run identifier of the graph folder written by `--graph-dir`, matching `meta.json`'s `run` so `talia serve --report` can verify the folder belongs to the report. |
| `selection` | object, optional | Requested `scenario` and `property` arrays plus logical-job `selected` and `total` counts. Empty arrays mean all names. Counts are not multiplied for `--engine parity`. |
| `stopped` | string, optional | `stopped` contains one of five job error reasons when a search stops early. The values are `the state budget`, `the time budget`, `the timeout`, `an interrupt (Ctrl-C or SIGTERM)` and `the memory limit`. Interrupts exit 130. Other stops on the default native path exit 1 regardless of `matched`. With `--tlc-parity`, job results determine the exit code after a budget stop or timeout. A completed run omits `stopped`, as does a run ended solely by a runtime or disk error, which exits 1. |
| `jobs` | array of job | One structural/property result for every planned scenario/spec combination and engine. Jobs excluded by selection remain present as `NotChecked`. With `--engine parity`, they have one record per engine. |
| `warnings` | array of warning | Structured warnings emitted during checking. See [Warnings](#warnings). |
| `clauses` | array of string, optional | Present when non-empty. Holds the constraint and view summary lines printed by the text report. |
| `comparison` | object, optional | Present for completed `--engine parity` and `--engine parity-symbolic` runs. See [Nested fields](#nested-fields). |
| `sources` | array of source file, optional | Attached to CLI and browser wasm check reports: ordered list of files read by the check (`{file, text}` by default on CLI and always in browser wasm, or `{file, sha256}` on CLI with `--no-source-text`). |
| `certificate` | object, optional | Appended under `talia check --certify`: Lean `talia-ref` trace-check results. See [Certificate](#certificate). |
| `memory_default` | object, optional | Appended after the check when `--memory-limit` is omitted (so the Lean checker never reads it). Holds default byte limits printed on stderr: `disk_use_starts_bytes` and `stop_bytes` for native, `tlc_bytes`, `apalache_bytes`, and `z3_bytes` for those engines (dual-engine runs have both). |
| `optimize` | array of object, optional | Appended after `memory_default` on native runs that made an optimization choice (never read by the Lean checker). See [Nested fields](#nested-fields). |

When present on a CLI run, `certificate`, `memory_default`, and `optimize` appear
at the end of the report in that order.

### Job fields

| Field | Type | Meaning |
| --- | --- | --- |
| `incomplete` | object, optional | Present when a budget (`--max-states` or `--max-millis`) stopped an undecided job. See [Budget stops and incomplete jobs](#budget-stops-and-incomplete-jobs). |
| `property` | string | Property name, or `<structural>` for the generated types-and-ranges job. |
| `kind` | string, optional | `"assert"` for an action `assert` job (including assertions inside mapped module instances); absent otherwise. |
| `scenario` | string | Scenario name. With no explicit scenario, this is the spec name. |
| `spec` | string | Execution spec name. |
| `step` | Boolean, optional | `true` for a step invariant (an invariant reading primed state); absent otherwise. |
| `source` | source span | Authored declaration location. |
| `expected` | outcome | `Holds`, `Counterexample`, `Witness`, `Unreachable`, or `Deadlock`. |
| `actual` | outcome | Any expected outcome, plus `InductiveHolds`, `NotInductive`, `Timeout`, `ToolError`, `NotChecked`, `NotRun`, `BoundedHolds`, `BoundedUnreachable`, or `NotViolatedInSimulation`. `NotInductive` is a counterexample to induction (CTI), not a reachable violation. |
| `matched` | Boolean or null | Whether `actual` meets `expected`. `InductiveHolds` satisfies expected `Holds`. See [When `matched` is true, false or null](#when-matched-is-true-false-or-null). |
| `trace` | trace or null | Decoded counterexample, witness, or deadlock trace when available. |
| `error` | string or null | Tool/runtime explanation when the job did not yield a normal outcome. A job keeping a result found before a stop has the error quoted under [The `reason` strings](#the-reason-strings). |
| `reason` | string or null | Exact reason string when present, otherwise `null`. See [The `reason` strings](#the-reason-strings). |
| `engine` | string | `tlc`, `native`, `apalache`, or `symbolic`. |
| `bound` | integer or null | Symbolic search length (`--length`) or native simulation depth (`--depth`); `null` for exhaustive checks and inductive proofs. |
| `states` | integer or null | Distinct states reported by the engine. |
| `transitions` | integer or null | Native explorer transition count; `null` for TLC. |
| `transitions_by_site` | array of transition site | Exhaustive native generated-successor counts, including duplicates, sorted descending; empty for other engines and simulation. At a stop, counts every transition generated up to the stop, including those from the stopping source. |
| `diagnosis` | diagnosis or null | Liveness diagnosis for a decoded temporal counterexample. |
| `depends_on` | array | Fairness conjuncts required by a passing temporal job. Each entry has `text` and `source`. |
| `dependency_note` | string, optional | Note explaining why fairness dependency rechecks were skipped (for example above 200,000 states or with `--no-assumption-check`). |
| `symmetry` | object, optional | Present on symmetric specs: `group_size`, plus `orbits` when the search was reduced, or `not_applied` with the reason when it ran unreduced. See [The `symmetry` object](#the-symmetry-object). |
| `view` | view, optional | Present when the spec has a `view`. See [The view of a job](#the-view-of-a-job). |
| `replay` | replay mark, optional | Native trace-replay verification record for decoded traces. See [Nested fields](#nested-fields). |
| `index_results` | array of job, optional | Per-instance nested job objects when an indexed property is expanded; omitted when empty. |

#### Budget stops and incomplete jobs

An undecided job stopped by `--max-states` or `--max-millis` reports
`NotChecked` with an `incomplete` object:

```json
{
  "actual": "NotChecked",
  "matched": null,
  "trace": null,
  "incomplete": {
    "budget": "max_states",
    "states": 100,
    "transitions": 250,
    "elapsed_ms": 12
  }
}
```

- `budget` is `max_states` or `max_millis`. `states`, `transitions`, and
  `elapsed_ms` are cumulative nonnegative integers across every exploration in
  the call. Jobs sharing an interrupted graph carry the same counts.
- Jobs completed before the stop keep their results. Later scenarios/jobs that
  never started report `NotRun` with `matched: null` and no `incomplete` object.
  Unselected jobs keep `NotChecked` with `reason: "not selected"`.
- A `Counterexample` or `Witness` found before the stop keeps its `actual`
  outcome and `trace`. The job has no `incomplete` object. These fields
  explain why the search ended.

  ```json
  {
    "reason": "search stopped",
    "error": "the search stopped at <cause>; this result is what it found before the stop"
  }
  ```

  The engine mode determines how to interpret `matched`.

  - On the default native path its `matched` follows its `expect`, as after a
    finished search, whatever the other jobs say. The report's `stopped` field
    names the stop, and the run exits 1.
  - Under `--tlc-parity` the first event keeps `matched` according to its
    `expect`. The report has `stopped` too, and a stopped run whose selected
    jobs all match exits 0.
- An ordinary memory-limit `ToolError` (`reason: "memory limit"`), a `--timeout`
  `Timeout`, and a temporal job hitting stopped states (`reason: "stopped states
  not checked"`) keep their meanings.
- Time limits are cooperative: input preparation, one initialization, or one
  successor evaluation can finish past the deadline before the next clock check.
  Wall-clock stops can therefore reach different state counts on different
  machines and do not have deterministic byte parity.

#### When `matched` is true, false or null

`matched` compares a job's result with its expectation. It can be `true`, `false` or `null` even
when the run stops early. Read it alongside the job's result before deciding whether the run
succeeded.

| Case | `matched` |
| --- | --- |
| `actual` meets `expected` (`InductiveHolds` satisfies expected `Holds`) | `true` |
| After a runtime error, a job whose own counterexample or witness meets its `expect`, on every engine | `true` (jobs stopped by the error show the error, and the run exits 1) |
| On the default native path, a job that keeps a counterexample or witness found before a budget stop or a timeout | `true` when that result meets its `expect` and `false` when it does not, whatever the other jobs say. The report's `stopped` field names the stop, and the run exits 1 |
| Any other job whose search stopped at a timeout or runtime error | `false`, even when `actual` equals `expected` |
| A bounded job with no violation, against `expect Holds` or `expect Unreachable` | `null` |
| A bounded job that missed an expected counterexample, witness, or deadlock | `false` |
| A job stopped with `incomplete`, or a `NotRun` job | `null` |
| A job conditional on an unverified view | `false` unless `--unverified-view` is given |

For example, two jobs of a native run that `--max-states` stopped after each found a counterexample
(abridged). `small` expects a counterexample and `safe` expects `Holds`, so the run exits 1:

```json
{"jobs": [
  {"property": "small", "expected": "Counterexample", "actual": "Counterexample",
   "matched": true, "reason": "search stopped"},
  {"property": "safe", "expected": "Holds", "actual": "Counterexample",
   "matched": false, "reason": "search stopped"}
]}
```

#### The `reason` strings

`reason` is one exact string, or `null` when none applies:

| Job | `reason` |
| --- | --- |
| Exact reason string when present | `"not selected"`, `"interrupted"`, `"tautology"`, `"memory limit"`, `"budget exhausted"`, `"stopped states not checked"` |
| A native job reporting `Deadlock` | `"no failure found"`, `"no witness found"`, `"not checked"`, `"not checked; holds with allow Deadlock"`, `"not checked; has a counterexample with allow Deadlock"` |
| A native job keeping its own result while a deadlock is reachable | `"deadlock reachable"` |
| A job after a stop | `"search stopped"` or `"search stopped: <deadlock reason>"` |

A job keeping a result found before a stop has this `error`:

```text
the search stopped at <cause>; this result is what it found before the stop
```

#### The `symmetry` object

For a symmetric spec, `symmetry` records whether the search kept one representative for each
group of states that differ only by a renaming of symmetric values.

```json
"symmetry": {"group_size": 6, "orbits": 2}
"symmetry": {"group_size": 6, "not_applied": "the property quantifies over processes other than with one outer all"}
```

- `group_size`: always present.
- `orbits`: present when the search was reduced (by safety orbits, or by the native Emerson and
  Sistla annotated quotient). Native temporal checks keep one representative per group in an
  [annotated quotient](language.md#symmetry). Each edge records the permutation from its stored
  target to the actual successor. The liveness check uses that permutation to follow each process
  through renamings.
- `not_applied`: present with the reason when the search ran unreduced, for example
  `the property quantifies over <set> other than with one outer all`,
  `fair <action> is not indexed by one symmetric parameter`, `temporal property`, or `engine`.

Use the text report to distinguish an annotated quotient from a safety-orbit reduction. JSON doesn't
identify which reduction ran. Its lines read:

```text
symmetry: orbits (group size N, M orbits)
symmetry: Emerson and Sistla annotated quotient (group size N, M orbits)
symmetry not applied: <reason> (group size N)
```

When several sets or actions apply, the first in source order is named.

#### A job with a trace

The model `door.tal` describes a door that opens and closes. It declares
`expect Counterexample for few_opens`. This excerpt from `talia check door.tal --json` shows the
first three of the four steps in the job's `trace`, with source spans shortened to `line` and
`column`.

```json
{
  "steps": [
    {"index": 0, "initial": true,
     "action": {"name": "init", "arguments": [], "source": {"line": 9, "column": 1}, "call": "init"},
     "changes": [{"path": "mode", "before": null, "after": "Closed"},
                 {"path": "opens", "before": null, "after": 0}]},
    {"index": 1, "initial": false,
     "action": {"name": "toggle", "arguments": [], "source": {"line": 14, "column": 1}, "call": "toggle"},
     "branch": "mode == Closed",
     "changes": [{"path": "mode", "before": "Closed", "after": "Open"},
                 {"path": "opens", "before": 0, "after": 1}]},
    {"index": 2, "initial": false,
     "action": {"name": "toggle", "arguments": [], "source": {"line": 14, "column": 1}, "call": "toggle"},
     "branch": "else",
     "changes": [{"path": "mode", "before": "Open", "after": "Closed"}]}
  ],
  "end": null
}
```

Step 0 has `before: null` on each change. Step 1 took the `when mode == Closed` arm, and step 2 the
`else` arm. A change lists only the states that the step changed (step 2 leaves `opens` as it was).

### Nested fields

| Object | Fields |
| --- | --- |
| source span | `file` (string), one-based `line` and `column`, zero-based UTF-16 `start` and `end`. |
| trace | `steps` (array of step) and `end` (`null`, or `{kind, step}` where `kind` is `loop` or `stuttering`). |
| step | Each step has `index`, `initial`, `action` and `changes`. Optional `branch` records the chosen `when` or `choose` arm as the source guard or `else`, printed in brackets after the action. See [the matching call](#the-call-that-a-step-fits) for optional `fits`. For [mapped instances](modules-and-refinement.md) (`inst ... maps`), `mapped` can contain the step's projected values as `{"<instance>": {"<reference state>": value}}`. Indexed names include the index, for example `"a[1]"`. |
| action | `name`, `arguments`, and nullable `source`. Each argument has `name`, `value`, and `role` (`index`, `argument`, or `choose`). `call` is the printed step text (`set(2)`, `a[W2].bump(1)`, `n.b[1].bump(3)`; model `choose` values are omitted). `instance` is the instance path with index values (absent for top-level actions). `arguments_known` is `false` when arguments are unknown, and absent otherwise. |
| change | `path`, nullable `before`, and `after`. See [Trace changes](#trace-changes). |
| view | `name`, `state`, `applied`, `accepted`, and optional `conditional`, `reason`, `witness`, and `tlc_rule`. See [The view of a job](#the-view-of-a-job). |
| diagnosis | `kind`, `actions`, and optional `loop_actions` (array of action calls taken on the repeating loop). `kind` is `fairness_gap`, `deadlock_like_end`, `no_fairness_gap`, `no_fairness_stuttering:<SPEC>`, `view_step:<VIEW>`, or `view_loop:<VIEW>`. |
| diagnosis action | `name`, `arguments`, `env`, `enabled_pattern` (`continuous`, `intermittent`, `no_change`, or `step_cannot_take`), `suggested_fairness` (empty for `no_change` and `step_cannot_take`), nullable `from_step`; for `step_cannot_take` only, also `clause` (`fair a` or `strong fair a`), `step_calls` (`false` when no path of `step` calls the action), and `own_guard` (`false` when the action has no `require`). |
| replay mark | `checked` (Boolean), `steps` (integer), and optional `fault` (string), `path` (Boolean), `property` (Boolean), `fairness` (Boolean), and `not_checked` (string). |
| transition site | `location` (source site), `kind` (`choose` or `action`), `name`, `count`, and `percent` (share of all generated successors). |
| comparison, `parity` | `tlc_cannot_check` lists models TLC refuses by name and jobs where TLC hit its 32-bit integer limit while native reported `outside_tlc_range`. `engines_disagree` lists differences in outcomes, comparable complete state counts or finite trace lengths. Talia skips comparisons between native annotated-quotient orbit counts and unreduced TLC temporal counts. The list sizes are `tlc_cannot_check_count` and `engines_disagree_count` respectively. Each entry has `property`, `scenario`, `spec` and an optional `reason`. |
| comparison, `parity-symbolic` | `definite_count`, `inconclusive_count`, and `inconclusive` (timeouts on either engine). Each listed job has `property`, `scenario`, and `spec`, and an optional `reason`. |
| source file | `file` (path), plus either `text` (full file contents) or `sha256` (when `--no-source-text` is passed). |
| optimize entry | `scenario`, `setting`, `choice`, `because`, and `decided_by`. See [The `optimize` entries](#the-optimize-entries). |

A `diagnosis` of a temporal counterexample. The spec has `fair once` but no fairness for `inc`,
which stays enabled from step 1 on and never runs:

```json
"diagnosis": {"kind": "fairness_gap", "actions": [
  {"name": "inc", "arguments": [], "env": false, "enabled_pattern": "continuous",
   "suggested_fairness": "fair inc", "from_step": 1}
]}
```

### The `optimize` entries

Each entry of `optimize` records one choice that the native engine made before or during a search.
The entries are mirrored on stderr (`optimize: ...`) and in engine-log `optimize_choice` events.

| Field | Values |
| --- | --- |
| `scenario` | The scenario of the search. |
| `setting` | `fingerprint scheme`, `edge targets`, `deterministic numbering`, `direct I/O`, and on the ordered path `batch publication` and `parallel publication`. |
| `choice` | The option taken. For `deterministic numbering` (a `--deterministic` or `--tlc-parity` search with no edges): `at join` or `sorted`. |
| `because` | The reason, in words. |
| `decided_by` | `model text` (a fixed rule read the model: `symmetric`), `default` (no rule applies: the fixed default), `user` (`--optimize off` or `--disable-opt`), `--deterministic`, or `--tlc-parity`. |

With `--deterministic` or `--tlc-parity` as `decided_by`, the flag turned the optimization off
because its numbering depends on timing, and `because` notes to run without the flag to use it.

The `optimize` field of the plain run of `door.tal` above:

```json
"optimize": [
  {"because": "no rule of the model text applies: the fixed default", "choice": "parts",
   "decided_by": "default", "scenario": "main", "setting": "fingerprint scheme"},
  {"because": "the files go through the page cache unless --direct-io is given", "choice": "off",
   "decided_by": "default", "scenario": "main", "setting": "direct I/O"}
]
```

### Certificate

Under `talia check --certify`, the report appends `certificate` (before
`memory_default` and `optimize`). It records the answers of the trusted Lean
checker `talia-ref` (see [Certification](certification.md); excludes lassos and
traces from `.tla` entries):

| Field | Meaning |
| --- | --- |
| `checker`, `format`, `lean` | `"talia-ref"`, `"talia-ref-trace 2"`, and the Lean version. |
| `checker_path`, `checker_sha256` | Absolute path and SHA-256 hash of the `talia-ref` binary that ran. |
| `report_sha256` | Present only when the checker ran to completion. It is the SHA-256 of the report file that the checker read, read back by Talia. With no rejected trace, that file is the printed report cut at the last `,"certificate":`, with `}` and a newline appended, so you can recompute the hash from the printed report. |
| `claim` | `"states"`. |
| `accepted`, `rejected`, `not_checked`, `error` | Trace verdict counts. |
| `not_run` | Present instead when the checker did not run ("the run was interrupted" or "the memory limit stopped the run"). |
| `kept_report` | Present after a rejection: path to the report file the checker read. |
| `traces` | Array of `{ordinal, job, property, spec, scenario, actual, engine, result, class, reason}`, where `ordinal` is depth-first position across `jobs` and `index_results`, `job` is `[i]` or `[i, k]`, `result` is `accepted`, `rejected`, `not_checked`, or `error`, and `class` is set for `not_checked`. `job` is the path to the job: `[3]` is `jobs[3]`, and `[3, 1]` is `jobs[3].index_results[1]`. |

The shape of a `certificate` object with two accepted traces. The example was written by hand
because the documentation checks cannot run `talia-ref`. The hashes are shortened, and
`report_sha256` is present because the checker ran to completion:

```json
"certificate": {
  "checker": "talia-ref",
  "format": "talia-ref-trace 2",
  "lean": "4.24.0",
  "checker_sha256": "3f1c…",
  "checker_path": "/usr/local/bin/talia-ref",
  "report_sha256": "9a07…",
  "claim": "states",
  "accepted": 2,
  "rejected": 0,
  "not_checked": 0,
  "error": 0,
  "traces": [
    {"ordinal": 1, "job": [1], "property": "small", "spec": "main", "scenario": "main",
     "actual": "Counterexample", "engine": "native", "result": "accepted"},
    {"ordinal": 2, "job": [2], "property": "no_drop", "spec": "main", "scenario": "main",
     "actual": "Counterexample", "engine": "native", "result": "accepted"}
  ]
}
```

### Trace changes

Each step records its changes in a `changes` array. Each entry names a `path`
and gives its `before` and `after` values. Step 0 has no previous state,
so `before` is `null`.

A path begins with a state name. Append `[key]` once per map level,
using Talia source syntax for the key.

| Key type | Example key |
| --- | --- |
| String with an escaped quote | `"q\"x"` |
| Record | `Msg(to: 1)` |
| Set or list | `{1, 2}` or `[1]` |
| Map | `{1: True}` or `{:}` |
| Option | `Some(1)` or `None` |

A change has no form for a removed key, so a map that loses a key is emitted as one
change of the whole map at its own path, with full `before` and `after` maps.
Applying the changes of a step to the previous state gives the next state on
every engine. The text report prints an empty map as `{:}` and an empty set as
`{}`.

### The call that a step fits

A mapped step can match a call in the reference module even when the concrete model uses a
different action. In this example, the mapped module `cell` defines `go(k: Int)` with the
assertion `assert not_two { k != 2 }`.

```talia fragment
inst c = cell() maps { n = x }
```

If an assertion in a module under `maps` fails, the job carries `"kind": "assert"`. Only the
final counterexample step includes `fits`. It names the call in the module's `step` block that
matched the transition and violated the assertion.

Arguments take their values from the state before the step. For example, `go(a + b)` can appear
as `"c.go(2)"`, `"cs[1].go(2)"` or `"c.ds[1].go(2)"`. Any values bound by `choose` inside the
action follow the call, as in `"c.go, k = 2"`. The text report prints the call below the step,
for example `fits c.go(2)`.

### The view of a job

A job of a spec with a `view` has a `view` object (see
[Spec constraints and views](semantics.md#spec-constraints-and-views)):

```json
{
  "view": {
    "name": "v",
    "state": "unknown",
    "applied": true,
    "conditional": "conditional on an unverified view v",
    "reason": "view v is not proved safe: action go reads y, which view v hides (tautology_guard.tal:16)",
    "accepted": false
  }
}
```

| Field | Meaning |
| --- | --- |
| `name` | Name of the view. |
| `state` | `proved_safe`, `proved_unsafe`, or `unknown`. |
| `applied` | `false` on Z3, Apalache, and `--simulate`, which check without the view. |
| `conditional` | Present when the result holds only if the view is safe. |
| `reason` | Present when the rule does not prove the view safe. |
| `witness` | Present for `proved_unsafe`: two reachable states with the same view value that a check tells apart. It has `observation` (what differs, such as `invariant never_three`), `kept` (the state that the search keeps), `dropped` (the other state), `reached_by` (the step that reached the dropped state), `kept_value` and `dropped_value`. |
| `accepted` | `true` when `--unverified-view` was passed. |
| `tlc_rule` | Present on native under `--tlc-parity` when native could not follow part of TLC's liveness rule under a view. |

A `proved_unsafe` view with its `witness`: the view merges `x = 0` and `x = 2`, but the temporal
property `never_two`, `always { x != 2 }`, tells them apart:

```json
"view": {"name": "parity", "state": "proved_unsafe", "applied": true, "accepted": false,
  "witness": {"observation": "stopped_always never_two", "kept": "x = 0", "dropped": "x = 2",
              "reached_by": "up from x = 1", "kept_value": "true", "dropped_value": "false"}}
```

A conditional job has `matched: false` unless `accepted` is `true`. A
`proved_unsafe` job reports `actual: "ToolError"` and never matches. A temporal
trace under a view may contain a step named `kept by view V` going from the
reached state to the kept representative for that view value. Every other step
is a model step.

### Optional explored graph

A requested, completed native check adds `graph` when its JSON is at most
3,000,000 bytes (or writes graph files under `--graph-dir` and sets `graph_dir`
instead). Each value is stored once per path:

<!-- figure:GraphEncodingFigure -->

```json
{
  "graph": {
    "variables": ["count", "stage"],
    "paths": [
      {"variable": 0, "steps": []},
      {"variable": 1, "steps": [{"key": 1}]},
      {"variable": 1, "steps": [{"key": 2}]}
    ],
    "values": [[0, 1], ["Idle", "Busy"], ["Idle", "Busy"]],
    "states": [[0, 0, 0], [1, 1, 0], [1, 0, 1]],
    "initial": [0],
    "actions": [{"action": "start", "line": 8}],
    "edges": [0, 1, 0, 0, 2, 0]
  }
}
```

A worked decode of state 1, whose row is `[1, 1, 0]`, one index for each path:

```text
path 0 (count):          index 1 -> values[0][1] = 1        so count = 1
path 1 (stage, key 1):   index 1 -> values[1][1] = "Busy"   so stage[1] = "Busy"
path 2 (stage, key 2):   index 0 -> values[2][0] = "Idle"   so stage[2] = "Idle"
```

The edges are the triples `(0, 1, 0)` and `(0, 2, 0)`: action 0, `start`, leads from state 0 to
state 1 and to state 2.

| Field | Meaning |
| --- | --- |
| `variables` | State names, sorted by name. |
| `paths` | One storage slot: `variable` (the index of the state in `variables`) and its `steps` (`{"key": value}` for a map entry, `{"record": constructor, "field": name}` for a record field). Paths for one variable stay contiguous. |
| `values` | Distinct values for each path, using the standard JSON value encoding. |
| `states` | One row per state: an index into `values[path]`, or `null` when absent. State ID is its row index. |
| `initial` | IDs of the initial states. |
| `actions` | Distinct actions with `action` name and 1-based `line`. |
| `edges` | Flat triples `(from_id, to_id, action_index)`. |

Maps with entries expand to one path per key and records with fields expand to
one path per field at any depth. Scalars, empty maps, fieldless records, sets,
lists, and tuples stay single values at their path. To rebuild a state, take its
cells that are not `null`, in path order, and put each value at its steps. A
step equal to the step before it at the same place goes into the same entry or
field, and any other step adds one. Map entries and record fields come back in
their order.

A map of records nests both kinds of step. For `state box: Map(0..1, Pair)` with
`Pair(a: 0..1, b: Bool)`, the graph has four paths. The decode of the state row
`[0, 0, 1, 1]`:

```text
path 0: [{"key": 0}, {"record": "Pair", "field": "a"}]   index 0 -> values[0][0] = 0       so box[0].a = 0
path 1: [{"key": 0}, {"record": "Pair", "field": "b"}]   index 0 -> values[1][0] = false   so box[0].b = false
path 2: [{"key": 1}, {"record": "Pair", "field": "a"}]   index 1 -> values[2][1] = 1       so box[1].a = 1
path 3: [{"key": 1}, {"record": "Pair", "field": "b"}]   index 1 -> values[3][1] = true    so box[1].b = true
```

Paths 0 and 1 share the step `{"key": 0}`, so they fill one entry: the state is
`box = {0: Pair(a: 0, b: False), 1: Pair(a: 1, b: True)}`.

Rules of the graph:

- State IDs and `edges` are repeatable across runs and worker counts only with
  `--deterministic`, so without it, compare graphs by state values and edges.
- The graph includes constraint boundary states, never invents implicit
  stuttering edges, and uses quotient representatives under `view` or
  `symmetric`.
- Combined graphs concatenate explorations in order under the same
  3,000,000-byte cap.
- Talia never re-explores to build a graph and never emits a partial graph.
- When `graph` (and `graph_dir`) is absent, `graph_omitted` explains why (`not_requested` takes
  precedence):

| `graph_omitted` | Meaning |
| --- | --- |
| `not_requested` | The caller did not request a graph. |
| `incomplete` | A budget, timeout, error, simulation, or early stop prevented a complete graph. |
| `too_many_states` | Completed inline graph exceeds 3,000,000 bytes of JSON. |
| `engine` | Engine selection was not `native`. |
| `memory_limit` | A memory stop ended the search before a complete graph could be produced. |
| `interrupted` | Ctrl-C or SIGTERM interrupted the search. |
| `write_failed` | Writing the `--graph-dir` folder failed after the search (the CLI exits 2). |

When `--graph-dir` succeeds, `graph_dir` and `graph_run` are present and `graph_omitted` is
absent. Reusing an eligible directory replaces the earlier graph files, so an older saved report
pointing at that directory can lose its matching `graph_run`. Pass a separate folder for each
retained run.

### Warnings

Every warning includes `kind` and `message`. Only `clock_not_repeatable`
omits `source`. Look up the warning kind in the table to find any extra fields.

| `kind` | When emitted | Extra fields |
| --- | --- | --- |
| `fairness` | A spec declares fairness covering an `env` action. | |
| `fingerprint_collision` | Default native fingerprint mode summary (payload detailed below). | `states`, `max_state_bytes`, `polyval_blocks`, `fingerprint_algorithm`, `reference_scope`, `reference_bound`, `uncovered_risks` |
| `view_hides_state` | Expressions read state variables hidden by a `view` (lists spans in `places`). | `places` |
| `clock_not_repeatable` | `--max-millis` combined with `--deterministic` or `--tlc-parity` (no `source`; emitted by CLI and browser front ends alike). | no `source` |
| `outside_tlc_range` | Native or symbolic encountered an integer outside TLC's signed 32-bit range. `value` holds the first such integer. For the line that native prints, see below the table. | `value` |
| `large_permutations` | `list.permutations` over a set with upper bound above 9. See [Cost warnings](semantics.md#cost-warnings). | |
| `large_dependent_product` | Mapped update whose dependent fragments expand past 1,000 combined paths. See [Cost warnings](semantics.md#cost-warnings). | |
| `evaluation_order` | `any`, `all`, or one-binder filtered `pick` whose body can fail and whose iteration order can differ between native and TLC. See [Runtime semantics](semantics.md). | |
| `experimental_tla_import` | First warning on a `.tla` entry (`source` at line 1), noting TLA+ import is experimental. | |
| `unreached_stage` | A process stage that no member ever reaches. | |
| `unused_scenario` | A declared `scenario` that no spec runs. | |
| `enabled_not_step` | An action referenced by `enabled` that never runs in `step`. | |
| `not_checked_yet` | A check Talia does not yet perform (for example an indexed instance whose index set is named in `symmetric`). | |
| `not_cell_step` | A step of the entry on an instance that is not a step of the module alone, so an invariant that holds for the module alone can fail for the instance. | |
| `refinement_constraint` | `refines` pointing to an abstract spec with `constraint` or `action constraint` (not read by refinement checking). | |
| `instance_constraint` | Constraint on an instanced module checked (`status: "broken"` with `trace`) or left unchecked (`status: "not_tested"`). | `trace`, `status` |
| `lazy_value` | Map or set-filter entry that TLC leaves unevaluated when unread, whereas native and Z3 evaluate it (`--strict-tla` forces TLC). | |
| `unread_argument` | Call argument that TLC leaves unevaluated when unread, whereas native and Z3 evaluate it (`--strict-tla` forces TLC). | |
| `non_canonical_prime` | Non-canonical primed expression (such as `(a + b)'` instead of `a' + b'`). | |
| `non_canonical_precedence` | Expression relying on non-canonical operator precedence. | |
| `non_canonical_membership` | Negated membership form that can be written with `notin`. | |

For `outside_tlc_range`, native prints, for example:

```report excerpt
warning: values exceed TLC's 32-bit range (first at model.tal:2:16, value 3000000000); TLC cannot cross-check this model
```

In the `door.tal` example, the `fingerprint_collision` message starts with
four lines. Each risk present adds one line for `classification` or
`incomplete_search`. This entry has the second risk, so the full message
has five lines. The example shortens it.

```json
{
  "kind": "fingerprint_collision",
  "message": "fingerprint mode: observed-size reference calculation at most 5 in 10^37 (7 stored rows ...) ...",
  "source": {"file": "door.tal", "line": 29, "column": 1, "start": 306, "end": 310},
  "states": 7,
  "max_state_bytes": 6,
  "polyval_blocks": 7,
  "fingerprint_algorithm": "polyval_fields",
  "reference_scope": "fixed_seen_keys_with_observed_dimensions",
  "reference_bound": 4.319941739271907e-37,
  "uncovered_risks": ["first_divergence", "replay", "incomplete_search"]
}
```

**`fingerprint_collision` payload.** This warning gives a hash-collision estimate, which is a
reference calculation and not a safety guarantee, so when in doubt, run `--exact`. Its fields:

| Field | Meaning |
| --- | --- |
| `states` | Stored rows, including stopped rows. |
| `max_state_bytes` | The longest observed encoded seen key. |
| `polyval_blocks` | The pair factor from observed lengths. |
| `fingerprint_algorithm` | `polyval_bytes` or `polyval_fields`. A run using both emits one warning each. |
| `reference_scope` | `"fixed_seen_keys_with_observed_dimensions"`. |
| `reference_bound` | The reference calculation. See the formula below. |
| `uncovered_risks` | Always `first_divergence` and `replay`, plus `classification` when the raw fingerprint cache serves state constraints, and `incomplete_search` when the search did not finish. |

The risks that `reference_bound` does not cover:

- `first_divergence`: a collision can hide a candidate state before it is stored.
- `replay`: the raw replay comparisons that rebuild a state from fingerprints, including the 64-bit
  spill check when used.
- `classification`: the raw fingerprint cache for state constraints.
- `incomplete_search`: the search did not finish, so the observed rows and lengths do not cover all
  candidates.

Formula: `reference_bound` is
$\min(1,\, \text{states}(\text{states}-1)/2 \cdot \text{polyval\_blocks} / 2^{128})$.

Interpret this estimate in light of the hash keys and the states the search actually stored.

- The calculation holds for any fixed set of distinct seen keys with those dimensions, when the
  hash key is one uniform POLYVAL key (`polyval_bytes`) or two independent uniform POLYVAL keys
  (`polyval_fields`).
- The shipped keys are fixed and public, so `reference_bound` is a reference calculation and not a
  guarantee against missed states or wrong verdicts.
- The observed values describe stored work and do not establish the size or key lengths of a
  collision-free reference run.
- A collision can hide a candidate before publication. A search limit can also leave looked-up keys
  unpublished without any collision.

Use `--exact` for full-state comparison.

## Static bound: `talia-bound-v1`

```json
{"format":"talia-bound-v1","scenario":"small","at_most":"1024","unbounded_by":[]}
```

| Field | Type and meaning |
| --- | --- |
| `format` | The string `talia-bound-v1`. |
| `scenario` | Selected scenario name, or `null` for the combined selection. |
| `at_most` | Exact nonnegative decimal string, or `null` if a finite bound cannot be proved. The analysis is conservative: it can give `null` for a model that in fact has finitely many reachable states. |
| `unbounded_by` | Array of `{state: string, type: string, source: {line: integer, column: integer}}`. Source positions start at 1. |

The static bound multiplies the declared domains of the state variables without
exploring transitions or assuming invariants. For example, a model whose only states are these two
has the bound `"at_most": "1024"`:

```talia fragment
state ready: Bool     # 2 values
state count: 0..511   # 512 values (an inclusive range)
```

```text
2 x 512 = 1024
```

The bound counts all values of each declared type, including values unreachable from `init`.
Talia combines these counts according to the type's structure.

- A range uses its inclusive size, an enum uses its variant count and `Bool` has 2
  values.
- Records and tuples multiply their fields, while variant types add constructor
  products. `Option(T)` has $1 + |T|$ values.
- `Set(T)` has $2^{|T|}$ values and `Map(K, V)` has $|V|^{|K|}$ values (using the
  scenario's actual key domain for fixed-key state maps). For example,
  `state m: Map(0..1, Bool)` has $2^2 = 4$ values: each of the 2 keys has one of
  2 values.
- A list with proved capacity $B$ over $T$ has $1 + |T| + \dots + |T|^B$ values
  (capacity must bound initialization and hold across every transition).
- Unbounded types appear in `unbounded_by`. With no scenario selection, products
  across selected scenarios are summed. Counts use arbitrary-precision decimals
  encoded as strings so JavaScript does not round them.

The text form is `at most N states` or `unbounded (state: type)` (multiple
unbounded states in declaration order, comma-separated).

## `talia-view-v1` JSON

`talia view --json` prints one object describing the model's structure (state,
state machines, actions, message flow, properties, and optionally the reachable
graph) with no layout. The text view, HTML view, and `talia serve` all consume
this object.

Expressions are `{source, span}` objects (`source` parses as Talia, and synthesized
expressions such as `!(c)` carry the span they were built from).

### Top-level fields

| Field | Type | Meaning |
| --- | --- | --- |
| `format` | string | Always `talia-view-v1`. |
| `files` | array of string | Source paths as given on the command line. |
| `scenario` | string or null | Selected `--scenario` for parameter-dependent keys, or `null`. |
| `state` | array of state | Every state variable in declaration order. |
| `machines` | array of machine | One per enum-valued state variable in declaration order; when there is none, one per sum-type state variable, then one per Bool state variable (see [`talia view`](cli.md)). |
| `actions` | array of action | Every action in declaration order. |
| `graph` | graph, optional | Present only with `--graph`: the reachable state graph. |
| `flow` | array of flow | One per message kind and state variable; empty when no messages are declared. |
| `properties` | array of property | Every `invariant`, `reach`, and `temporal` property in declaration order. |

### State

| Field | Type | Meaning |
| --- | --- | --- |
| `name` | string | Variable name. |
| `type` | string or null | Declared type as source (`0..last_ballot`, `(Node, Node)`), or `null`. |
| `domain` | string or null | Map key set (`acceptors` in `state x[acceptors]`), or `null` for plain variables. |
| `source` | source span | The declaration. |

### Machine

A machine shows the states and transitions of one variable. Talia uses enum variables when available
and otherwise uses sum-type or Boolean variables. A map produces one machine with its keys listed in
`instances`.

| Field | Type | Meaning |
| --- | --- | --- |
| `state`, `kind`, `enum`, `source` | string, string, string, span | State variable name; `enum`, `tags` (the nodes are the constructors of a sum type) or `bool` (the nodes are `False` and `True`); the type name (`Bool` for kind `bool`); the state declaration. |
| `map`, `domain` | Boolean, string or null | `true` and key-set source for map variables. |
| `instances`, `scenario_instances` | instances, array | Keys represented, plus `{scenario, instances}` per scenario. |
| `trivial` | Boolean | `true` when every change is `any → value` (hidden in text view unless `--full`). |
| `nodes` | array of node | `any` first (when used), then the enum variants, the constructors, or `False` and `True`. |
| `edges` | array of edge | One edge for each action path and value it leads to, including paths that keep the value. |
| `unchanged_by` | array of string | The actions that never write this variable. |

| Nested object | Fields |
| --- | --- |
| instances | `keys` (at most 8, as text), `total` (integer), `generic` (Boolean: parameter-dependent keys with no scenario selected). |
| node | `name`, `kind` (`any` or `variant`), `initial` (Boolean), `source` (enum or sum-type declaration, or the state declaration for `bool` machines). |
| edge | `action`, `from` (variant or `any`), `to` (target), `preserves` (Boolean), nullable `qualifier` (`all` for a guard over every key of the map), nullable `condition` (expression: the `when` guard, or `else`), `delta` (writes to this variable), `delta_full` (all writes on the path), `source` (action). Plain HTML (`talia view --out`) groups multiple edges for the same `(from, to)` pair into one SVG arrow while listing every individual edge in the table below and in JSON. |
| target | `{"kind": "state", "name": ...}` for a variant, or `{"kind": "any", "source": ...}` for other values (expression source when single, else `null`, and `preserves: true` keeps its source state or `source: null` from `any`). |
| write | `target` (primed path), `operator` (`=`, or `adds` for `s' = s union {e}`, with `e` as the value), `value` (expression), nullable `via` (update name), nullable `condition` (expression for `x' = v if c`). |

### Action

| Field | Type | Meaning |
| --- | --- | --- |
| `name`, `parameters`, `env` | string, array, Boolean | Action name, `{name, type}` parameters (`type` is source text or null), and whether `env action`. |
| `reads`, `writes` | arrays of string | Sorted state variables read and written. |
| `card` | array of card item | Action clauses in source order. |
| `source` | source span | Action declaration. |

| Card `kind` | Fields | Source form |
| --- | --- | --- |
| `takes` | `binder` (expr), `from` (expr), `pattern` (`name`, `constructor`, or `tuple`) | `choose Accept(ballot, value) in messages` |
| `let` | `name`, `value` (expr) | `let x = e` |
| `requires` | `condition` (expr) | `require e` |
| `runs` | `call` (expr) | Invoked action |
| `write` | Write fields above | `x'[k] = e`, `s' = s union {e}` |
| `branch` | `label` (`when` guard, `else`, or `alternative N`), `items` (card items) | `when`/`else` or plain `choose` arm |

### Flow

| Field | Type | Meaning |
| --- | --- | --- |
| `through`, `message` | string | State variable (`messages`) and constructor (`Promise`). |
| `sent_by` | array of string | Sorted actions writing this message into the variable. |
| `read_by` | array of reader | Actions then properties reading it, each `{kind, name, how}`. See the rules below. |

Each entry in `read_by` identifies a reader and describes how it uses the message.

- `kind` is `action` or `property`.
- `how` is `takes` when an action binds the message with `choose`, and `reads` when a binder
  pattern in an expression matches it, directly or inside a called `fn`. A `case` arm on a value of
  message type is not counted.
- An action that sends a message and also reads it is listed in both `sent_by` and `read_by`,
  and renderers decide whether to draw that.
- A message with an empty `read_by` is sent but never read, and one with an empty `sent_by` is read
  but never sent.

### Graph

Included only when `talia view --graph --json` is run (see
[State graph](cli.md#state-graph)):

| Field | Type | Meaning |
| --- | --- | --- |
| `scenario` | string | Explored scenario. |
| `initial` | array of integer | Initial state IDs. |
| `properties` | array | `{name, kind}` (`invariant` or `reach`) highlighted on states. |
| `states` | array | `{id, values: [{name, value}], marks, deadlock}` in BFS order (`value` in Talia source form). |
| `edges` | array | Distinct `{from, to, action, arguments: [{name, value}], marks}`, sorted. `marks` names the step invariants that the edge violates. It is empty on an edge from a state to itself. |

### Property

| Field | Type | Meaning |
| --- | --- | --- |
| `kind`, `name` | string | `invariant`, `reach`, or `temporal`, and property name. |
| `reads` | array of string | Sorted state variables read directly or via `fn`. |
| `source` | source span | Declaration span. |
| `body` | expression or null | The body of the property as written, or `null` for a generated span. |
| `parts` | array, `temporal` only | The temporal operators of the property from the outside in, each `{operator, body}`: for `eventually { done }`, one part with `operator` `eventually` and the expression `done` as `body`. |

### Example

Abridged from `talia view --json examples/public/ports/Paxos/model.tal` (spans
shortened to `line` and `column`):

```json
{
  "format": "talia-view-v1",
  "files": ["examples/public/ports/Paxos/types.tal", "examples/public/ports/Paxos/voting.tal", "examples/public/ports/Paxos/model.tal"],
  "scenario": null,
  "state": [{"name": "max_value", "type": "Value", "domain": "model.acceptors", "source": {"line": 39, "column": 1}}],
  "machines": [
    {
      "state": "max_value",
      "enum": "Value",
      "map": true,
      "domain": "model.acceptors",
      "instances": {"keys": ["Types__A1", "Types__A2", "Types__A3"], "total": 3, "generic": false},
      "trivial": true,
      "nodes": [
        {"name": "any", "kind": "any", "initial": false},
        {"name": "V1", "kind": "variant", "initial": false},
        {"name": "V2", "kind": "variant", "initial": false},
        {"name": "NoValue", "kind": "variant", "initial": true}
      ],
      "edges": [
        {
          "action": "phase2b",
          "from": "any",
          "to": {"kind": "any", "source": "value"},
          "preserves": false,
          "qualifier": null,
          "condition": null,
          "delta": [
            {"target": "max_value'[acceptor]", "operator": "=", "value": {"source": "value", "span": {"line": 164, "column": 37}}, "via": null, "condition": null}
          ]
        }
      ],
      "unchanged_by": ["phase1a", "phase1b", "phase2a"]
    }
  ],
  "actions": [
    {
      "name": "phase2b",
      "parameters": [{"name": "acceptor", "type": "Acceptor"}],
      "env": false,
      "reads": ["max_ballot", "messages"],
      "writes": ["max_ballot", "max_value", "max_voted_ballot", "messages"],
      "card": [
        {"kind": "takes", "pattern": "constructor", "binder": {"source": "Accept(ballot, value)", "span": {"line": 159, "column": 10}}, "from": {"source": "messages", "span": {"line": 159, "column": 35}}},
        {"kind": "requires", "condition": {"source": "ballot >= max_ballot[acceptor]", "span": {"line": 160, "column": 13}}},
        {"kind": "write", "target": "messages'", "operator": "adds", "value": {"source": "Accepted(acceptor, ballot, value)", "span": {"line": 166, "column": 9}}, "via": null, "condition": null}
      ]
    }
  ],
  "flow": [
    {"through": "messages", "message": "Accept", "sent_by": ["phase2a"], "read_by": [
      {"kind": "action", "name": "phase2a", "how": "reads"},
      {"kind": "action", "name": "phase2b", "how": "takes"},
      {"kind": "property", "name": "inv", "how": "reads"}
    ]},
    {"through": "messages", "message": "Accepted", "sent_by": ["phase2b"], "read_by": [
      {"kind": "property", "name": "agreement", "how": "reads"},
      {"kind": "property", "name": "inv", "how": "reads"},
      {"kind": "property", "name": "value_can_be_chosen", "how": "reads"}
    ]}
  ],
  "properties": [
    {"kind": "invariant", "name": "agreement", "reads": ["messages"]}
  ]
}
```

## `talia-serve-v1` JSON

Every `talia serve` JSON payload carries `protocol: "talia-serve-v1"`. Model,
SSE preview, check, and stepping endpoints use different envelopes:

| Field | Type | Present in and meaning |
| --- | --- | --- |
| `protocol` | string | Every payload. Always `talia-serve-v1`. |
| `sources` | array of string | Model payload: ordered source paths used to build the model. |
| `model` | object or null | Model payload: [`talia-view-v1`](#talia-view-v1-json) object, or `null` after an error. |
| `refines` | array | Model payload: each `refines` clause of the model, with its instance, its reference spec, its maps as source text and the property of its job. |
| `preview` | Boolean | Preview payload: always `true`. |
| `format` | string | Preview/check payload: always `talia-check-v1`. |
| `busy` | Boolean | Check payload: `true` in a 409 response while another check runs, and `false` on a completed check. |
| `run`, `graph_kept` | integer, Boolean | Check payload (when a check keeps a server-side graph via `graph_on_server: true`): the server run id and whether the graph was retained for grid, graph, and refinement routes. |
| `selection`, `jobs`, `warnings` | object, arrays | Same shapes as [`talia-check-v1`](#talia-check-v1-json). |
| `diagnostics` | array | Errors from model, preview, check, or step calls. Each has `stage`, `message`, and a nullable `source`. |

Step-start and step-successor payloads include `protocol`, source generation,
scenario, state values and action or successor data.

To inspect a retained native check without starting a search, select the run
with `scenario`, `property`, `run` and `file`. The refinement route also
requires `instance`.

| Request | Always returned | Available result |
| --- | --- | --- |
| `POST /api/graph` | `protocol`, `limit_bytes` (200,000) | Graph and traces |
| `POST /api/refinement` | `protocol`, `instance` | Observed groups, internal steps and crossings |

An available graph includes `bytes`, `state_count`, `states`, `edges`, `traces`
and `traces_omitted`. Each trace step points to a graph state ID. A final
`null` means the boundary state wasn't stored.

The optional `reduced` field identifies symmetry (`symmetric`) or a `view`.
Refinement responses use `form: "full"` up to 200,000 bytes or
`form: "counts"` up to 1,000,000 bytes.

If a result is unavailable, inspect `omitted`. For example, here is an excerpt from
a graph response for a saved report file.

```json
{
  "protocol": "talia-serve-v1",
  "limit_bytes": 200000,
  "omitted": "report_file"
}
```

| Route | Possible reasons include |
| --- | --- |
| Graph | `not_run`, `not_requested`, `incomplete`, `too_many_states`, `too_large`, `engine`, `scenarios`, `specs`, `report_file` |
| Refinement | `indexed`, `symmetric`, `unproved_view`, `too_many_groups`, `report_file` |

Saved `--report` files can supply the state grid (from embedded `--graph` up to
3,000,000 bytes or a matching `--graph-dir` folder), while `POST /api/graph` and
`POST /api/refinement` decline them with `omitted: "report_file"`. The
[serve protocol](../../src/serve/PROTOCOL.md) defines `talia-serve-v1` endpoints, status codes, SSE
events and concurrency rules, with complete payload examples.

## Other JSON outputs

| Output | Command / flag | Reference |
| --- | --- | --- |
| Constant evaluation value | `talia eval --json` | [`talia eval`](cli.md#eval) |
| Compile manifest (`format: 1`) | `talia compile` (`manifest.json`) | [`talia compile`](cli.md#compile) |
| Lockfile | `talia.lock` | [Git dependencies](cli.md#talialock) |
| Phase profile (`talia-profile-v1`), engine log (`talia-engine-log-v1`), emitter log (`talia-emitter-log-v1`) | `--profile`, `--engine-log`, `--emitter-log` | [`talia check`](cli.md#check) |
