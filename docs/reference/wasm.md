# Browser wasm API

`talia.wasm` lets a browser inspect a model, compute a state bound, run a check or lay out a
diagram. Checks run on one browser thread using the native engine. The WebAssembly build does
not include Z3.

## Host import

Provide the following host function to read a monotonic clock in milliseconds.

```text
env.talia_now_ms() -> f64
```

In JavaScript, pass `{env: {talia_now_ms: () => performance.now()}}`. Native
builds use `std::time` and do not import this function.

## Exported functions and memory

The module exports linear `memory` and seven functions (all pointers and lengths
are unsigned 32-bit integers in wasm):

```text
talia_alloc(length: u32) -> ptr                     // a new allocation for input bytes
talia_free(pointer: ptr, length: u32) -> ()         // free an input or a result
talia_view_json(sources_ptr: ptr, sources_len: u32,
                scenario_ptr: ptr, scenario_len: u32) -> ptr   // talia-view-v1
talia_view_project_json(files_ptr: ptr, files_len: u32,
                        entry_ptr: ptr, entry_len: u32,
                        scenario_ptr: ptr, scenario_len: u32) -> ptr   // talia-view-v1, resolves use
talia_bound_json(sources_ptr: ptr, sources_len: u32,
                 scenario_ptr: ptr, scenario_len: u32) -> ptr   // talia-bound-v1
talia_check_json(sources_ptr: ptr, sources_len: u32,
                 scenario_ptr: ptr, scenario_len: u32,
                 max_states: u32, max_millis: u32,
                 graph: u32,             // 1: add the explored graph, as --graph
                 unverified_view: u32    // 1: as talia check --unverified-view
                 ) -> ptr                // talia-check-v1
talia_layout(input_ptr: ptr, input_len: u32) -> ptr   // the diagram layout text, version 2
```

Pass text through the module's linear memory. For each call, follow the same allocation and
cleanup rules.

1. Allocate space with `talia_alloc` and copy the UTF-8 input bytes into it.
2. Read the first 4 bytes of the result as a little-endian payload length. The payload is UTF-8
   text, either JSON or the layout protocol for `talia_layout`.
3. Free the result with `talia_free(ptr, payload_length + 4)`. Free each input using its
   original allocation length.

Re-read `memory.buffer` after every call, including allocation, because linear memory can grow.

For `talia_view_json`, `talia_bound_json` and `talia_check_json`, supply the resolved sources as
a JSON array of `{name: string, text: string}`. To have Talia resolve `use` declarations, pass
`talia_view_project_json` an entry path and a JSON map from root-relative paths to file
contents.

For bound and check calls, pass the scenario name as UTF-8. A zero-length name (including
`0, 0`) selects every scenario, just like omitting `--scenario` on the CLI.

`talia_layout` takes a text description of one state machine and returns a
[version 2 layout](layout.md) with the same 4-byte prefix. Invalid UTF-8 produces an empty
diagram.

### A call from JavaScript

This program loads `talia.wasm` in Node.js, checks one source file, and prints the outcome of each
job:

```js
import { readFile } from "node:fs/promises";

const { instance } = await WebAssembly.instantiate(await readFile("talia.wasm"), {
  env: { talia_now_ms: () => performance.now() }, // the one import: a monotonic clock
});
const { memory, talia_alloc, talia_free, talia_check_json } = instance.exports;

// Copy UTF-8 text into a new allocation of the module.
function write(string) {
  const bytes = new TextEncoder().encode(string);
  const pointer = talia_alloc(bytes.length);
  new Uint8Array(memory.buffer, pointer, bytes.length).set(bytes);
  return [pointer, bytes.length];
}

const text = await readFile("door.tal", "utf8");
const [sources, sourcesLength] = write(JSON.stringify([{ name: "door.tal", text }]));
// No scenario (0, 0): every scenario. At most 100,000 states and 10 s, no graph, no unverified view.
const result = talia_check_json(sources, sourcesLength, 0, 0, 100000, 10000, 0, 0);
// Re-read memory.buffer after the call: the memory may have grown.
const length = new DataView(memory.buffer).getUint32(result, true); // 4-byte little-endian length
const report = JSON.parse(new TextDecoder().decode(new Uint8Array(memory.buffer, result + 4, length)));
talia_free(result, length + 4); // a result: its length plus the 4-byte prefix
talia_free(sources, sourcesLength); // an input: its allocated length
console.log(report.jobs.map((job) => `${job.property}: ${job.actual}`));
```

## Inputs, budgets, and JSON parity

Use `talia_bound_json` for a
[`talia-bound-v1` estimate](report-format.md#static-bound-talia-bound-v1) without exploring
states. For a search, `talia_check_json` returns a
[`talia-check-v1` report](report-format.md#talia-check-v1-json).

To compare the report with the CLI, use identical inputs and source names so the locations
match. The following command produces the same JSON bytes apart from timing fields and two
CLI-only fields.

```sh
talia check --json --deterministic --exact --max-states N --max-millis M [--graph] [--scenario NAME] <ENTRY>
```

`--exact` stores full states rather than the CLI's default fingerprints, and `--deterministic`
makes state numbering repeatable. Both settings match wasm. A `max_millis` budget produces the
same `clock_not_repeatable` warning as on the CLI.

When comparing reports, exclude these two top-level CLI fields.

- `memory_default` records the budget used when `--memory-limit` is absent. WebAssembly has no
  equivalent budget.
- `optimize` records the native CLI's optimization choices.

Check these arguments before calling the browser API.

| Argument | Accepted values |
| --- | --- |
| `max_states`, `max_millis` | Positive budgets |
| `graph` | 0 or 1 |
| `unverified_view` | 0 or 1. Setting 1 matches `talia check --unverified-view`. |

Invalid arguments, source text, types or scenario selections produce a
`talia-check-v1` diagnostic response. Both `jobs` and `warnings` are empty.

Read the `diagnostics` array for the error. Each entry identifies the `stage`
and gives a `message`. Its `source` is a span or `null`.

The state and time budgets cover all explorations and scenarios in a call.
The clock starts before parsing and static checking.

| At the budget limit | Job result |
| --- | --- |
| Started but undecided | `NotChecked` with `matched: null` and `incomplete` metadata |
| Never started | `NotRun` |

After you account for CLI-only fields and timing data, completed checks and
state-budget stops produce identical bytes. A time limit can stop different
machines at different states, changing the counts and the last completed job.

The [JSON reference](report-format.md#budget-stops-and-incomplete-jobs) describes graph output
and cooperative deadlines for incomplete jobs.

## Limits and verification

Two clocks can stop exploration. The cooperative `max_millis` deadline covers the entire call,
while each scenario has a separate 60-second search timeout. If the scenario times out first,
the job reports `Timeout` and `matched: false` even though the call has time left.

The 32-bit build can number at most $2^{30}$ states. Linear memory is limited to 4 GiB and
cannot spill to disk (see [known limits](known-limits.md#browser-wasm-workbench-and-mcp)).

To verify a build, `scripts/build/wasm_smoke.mjs` supplies the clock and exercises a complete small
model, budget stops on a large model, invalid arguments and view fixtures. Set
`TALIA_WASM_PARITY_CLI` to a native `talia` binary to compare the JSON bytes. The script
normalizes elapsed time and removes only `memory_default` and `optimize` from the top level of
the CLI report. It fails if either field appears in wasm or if any other difference remains,
including a change in key order.
