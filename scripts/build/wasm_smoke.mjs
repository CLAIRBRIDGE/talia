import { readFile, mkdtemp, writeFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { spawnSync } from "node:child_process";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const root = resolve(dirname(fileURLToPath(import.meta.url)), "../..");
const wasmPath = resolve(
  process.env.CARGO_TARGET_DIR || resolve(root, "target"),
  "wasm32-unknown-unknown/wasm-release/talia.wasm",
);
const paxosPath = resolve(root, "tests/fixtures/paxos-view.tal");
const wasmModule = await WebAssembly.compile(await readFile(wasmPath));
const imports = WebAssembly.Module.imports(wasmModule);
assert(imports.length === 1 && imports[0].module === "env" && imports[0].name === "talia_now_ms" && imports[0].kind === "function", "exactly one clock import");
const [instance, paxos] = await Promise.all([
  WebAssembly.instantiate(wasmModule, { env: { talia_now_ms: () => performance.now() } }),
  readFile(paxosPath, "utf8"),
]);
const {
  memory,
  talia_alloc,
  talia_free,
  talia_view_json,
  talia_view_project_json,
  talia_bound_json,
  talia_check_json,
  talia_layout,
} = instance.exports;
const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: true });

function assert(condition, message) {
  if (!condition) {
    throw new Error(message);
  }
}

function allocate(text) {
  const bytes = encoder.encode(text);
  if (bytes.length === 0) {
    return { pointer: 0, length: 0 };
  }
  const pointer = talia_alloc(bytes.length);
  assert(pointer !== 0, "talia_alloc returned a null pointer");
  new Uint8Array(memory.buffer, pointer, bytes.length).set(bytes);
  return { pointer, length: bytes.length };
}

function free(pointer, length, label) {
  try {
    talia_free(pointer, length);
  } catch (error) {
    throw new Error(`talia_free trapped for ${label}`, { cause: error });
  }
}

function callView(sources, scenario = null) {
  const sourceInput = allocate(JSON.stringify(sources));
  const scenarioInput = scenario === null ? { pointer: 0, length: 0 } : allocate(scenario);
  let resultPointer = 0;
  let resultLength = 0;
  let elapsedMs;
  let text;

  try {
    const started = performance.now();
    resultPointer = talia_view_json(
      sourceInput.pointer,
      sourceInput.length,
      scenarioInput.pointer,
      scenarioInput.length,
    );
    elapsedMs = performance.now() - started;
    assert(resultPointer !== 0, "talia_view_json returned a null pointer");
    resultLength = new DataView(memory.buffer).getUint32(resultPointer, true);
    assert(
      resultPointer + resultLength + 4 <= sourceInput.pointer ||
        sourceInput.pointer + sourceInput.length <= resultPointer,
      "result allocation overlaps source input",
    );
    text = decoder.decode(
      new Uint8Array(memory.buffer, resultPointer + 4, resultLength),
    );
  } finally {
    if (scenarioInput.pointer !== 0) {
      free(scenarioInput.pointer, scenarioInput.length, "scenario input");
    }
    if (sourceInput.pointer !== 0) {
      free(sourceInput.pointer, sourceInput.length, "source input");
    }
    if (resultPointer !== 0) {
      free(resultPointer, resultLength + 4, "result");
    }
  }

  return { value: JSON.parse(text), elapsedMs };
}

function callProject(files, entry, scenario = null) {
  const filesInput = allocate(JSON.stringify(files));
  const entryInput = allocate(entry);
  const scenarioInput = scenario === null ? { pointer: 0, length: 0 } : allocate(scenario);
  let resultPointer = 0;
  let resultLength = 0;
  try {
    resultPointer = talia_view_project_json(
      filesInput.pointer,
      filesInput.length,
      entryInput.pointer,
      entryInput.length,
      scenarioInput.pointer,
      scenarioInput.length,
    );
    resultLength = new DataView(memory.buffer).getUint32(resultPointer, true);
    return JSON.parse(
      decoder.decode(new Uint8Array(memory.buffer, resultPointer + 4, resultLength)),
    );
  } finally {
    if (scenarioInput.pointer) free(scenarioInput.pointer, scenarioInput.length, "project scenario");
    if (entryInput.pointer) free(entryInput.pointer, entryInput.length, "project entry");
    if (filesInput.pointer) free(filesInput.pointer, filesInput.length, "project files");
    if (resultPointer) free(resultPointer, resultLength + 4, "project result");
  }
}

const paxosResult = callView([
  { name: "tests/fixtures/paxos-view.tal", text: paxos },
]);
assert(paxosResult.value.format === "talia-view-v1", "unexpected Paxos format");
for (const field of ["machines", "actions", "flow"]) {
  assert(
    Array.isArray(paxosResult.value[field]) && paxosResult.value[field].length > 0,
    `Paxos ${field} must be non-empty`,
  );
}

const errorResult = callView([
  {
    name: "type-error.tal",
    text: "state count: Int\ninit { count = True }\nstep { next {} }\n",
  },
]);
assert(errorResult.value.format === "talia-check-v1", "unexpected error format");
assert(
  errorResult.value.diagnostics?.length === 1 &&
    errorResult.value.diagnostics[0].stage === "check",
  "type error must return one check diagnostic",
);

const projectResult = callProject(
  {
    "spec.tal": "use state *\nstep { next {} }\nspec main {}\n",
    "state.tal": "state count: Int\ninit { count = 0 }\n",
  },
  "spec.tal",
);
assert(projectResult.format === "talia-view-v1", "unexpected project format");

function stressModel(expression, property) {
  return `state value: Int\ninit { value = 0 }\nstep { next {} }\ninvariant ${property} { ${expression} }\nspec main {}\n`;
}

const conjunctionResult = callView([
  {
    name: "conjunction-100000.tal",
    text: stressModel(
      Array.from({ length: 100_000 }, (_, index) => `value + ${index + 1} >= 0`).join(" &&\n  "),
      "large_conjunction",
    ),
  },
]);
assert(
  conjunctionResult.value.format === "talia-view-v1",
  "100000-term conjunction must produce a view",
);

const nestingResult = callView([
  {
    name: "nesting-5000.tal",
    text: stressModel(
      "(".repeat(5_000) + "value >= 0" + ")".repeat(5_000),
      "deep_nesting",
    ),
  },
]);
assert(
  nestingResult.value.format === "talia-view-v1",
  "5000-deep nesting must produce a view",
);

console.log(`Paxos talia_view_json: ${paxosResult.elapsedMs.toFixed(3)} ms`);
console.log(`Type-error talia_view_json: ${errorResult.elapsedMs.toFixed(3)} ms`);
console.log(
  `100000-term conjunction talia_view_json: ${conjunctionResult.elapsedMs.toFixed(3)} ms`,
);
console.log(
  `5000-deep nesting talia_view_json: ${nestingResult.elapsedMs.toFixed(3)} ms`,
);
function callLayout(text) {
  const input = allocate(text);
  const result = talia_layout(input.pointer, input.length);
  if (input.length > 0) free(input.pointer, input.length, "layout input");
  assert(result !== 0, "talia_layout returned a null pointer");
  const length = new DataView(memory.buffer).getUint32(result, true);
  const out = decoder.decode(new Uint8Array(memory.buffer, result + 4, length));
  free(result, length + 4, "layout result");
  return out;
}

const diagram = "dir R\nnode 600 360 1 0\nnode 600 360 0 0\nedge 0 1 300 170\nedge 1 0 300 170\n";
const drawn = callLayout(`v 2\n${diagram}`);
assert(drawn.startsWith("v 2\nsize ") && drawn.includes("\nroute 1 "), "talia_layout draws a request of version 2");
assert(
  callLayout(diagram).startsWith("v 2\nerror 1 the request has no version line"),
  "talia_layout refuses a request without its version",
);
assert(
  callLayout(`v 1\n${diagram}`).startsWith("v 2\nerror 1 the request is in version `v 1`"),
  "talia_layout refuses a request of another version",
);
console.log("wasm smoke: ok");

let checkSourceName = "w1.tal";
function callCheckExport(fn, text, scenario, ...budgets) {
  const sources = allocate(JSON.stringify([{ name: checkSourceName, text }]));
  const selected = allocate(scenario ?? "");
  let pointer = 0, length = 0;
  try {
    pointer = fn(sources.pointer, sources.length, selected.pointer, selected.length, ...budgets);
    length = new DataView(memory.buffer).getUint32(pointer, true);
    return decoder.decode(new Uint8Array(memory.buffer, pointer + 4, length));
  } finally {
    free(sources.pointer, sources.length, "check sources");
    free(selected.pointer, selected.length, "check scenario");
    if (pointer) free(pointer, length + 4, "check result");
  }
}
function counter(limit) {
  return `state count: 0..${limit}
init { count = 0 }
action tick {
  require count < ${limit}
  next { count' = count + 1 }
}
step { choose { tick } }
invariant safe { count <= ${limit} }
spec main { allow Deadlock }
`;
}
let acceptance = 1; // The exact import contract above.
const small = counter(3);
const large = counter(1000000) + "\nscenario alpha {}\nscenario beta {}";
const smallBound = JSON.parse(callCheckExport(talia_bound_json, small, null));
assert(smallBound.at_most === "4", "small static bound"); acceptance++;
const largeBound = JSON.parse(callCheckExport(talia_bound_json, large, "alpha"));
assert(largeBound.at_most === "1000001", "large static bound without exploration"); acceptance++;
const completed = JSON.parse(callCheckExport(talia_check_json, small, null, 100, 10000, 1));
assert(completed.jobs.every(j => j.matched === true), "small check completes"); acceptance++;
// `edges` is a flat list of from, to, action triples: 3 edges are 9 numbers.
assert(completed.graph.states.length === 4 && completed.graph.edges.length === 9, "completed graph"); acceptance++;
const stopped = JSON.parse(callCheckExport(talia_check_json, large, "", 5, 10000, 1));
assert(stopped.jobs.some(j => j.incomplete?.budget === "max_states" && j.incomplete.states === 5 && j.matched === null), "state budget stop"); acceptance++;
assert(stopped.jobs.filter(j => j.scenario === "beta").every(j => j.actual === "NotRun"), "later scenario not run"); acceptance++;
assert(stopped.graph_omitted === "incomplete" && !stopped.graph, "no partial graph"); acceptance++;
const timed = JSON.parse(callCheckExport(talia_check_json, large, null, 1000000, 1, 0));
assert(timed.jobs.some(j => j.incomplete?.budget === "max_millis"), "time budget stop"); acceptance++;
for (const args of [[0,100,0],[100,0,0],[100,100,2]]) {
  const invalid = JSON.parse(callCheckExport(talia_check_json, small, null, ...args));
  assert(invalid.diagnostics?.length === 1, "invalid budget/graph diagnostic"); acceptance++;
}
const noGraph = JSON.parse(callCheckExport(talia_check_json, small, null, 100, 10000, 0));
assert(noGraph.graph_omitted === "not_requested" && !noGraph.graph, "no graph unless requested"); acceptance++;
// The limit of the graph is its size as JSON (GRAPH_JSON_LIMIT, 3,000,000 bytes), not a state count.
const midGraph = JSON.parse(callCheckExport(talia_check_json, counter(1001), null, 2000, 10000, 1));
assert(midGraph.graph?.states.length === 1002 && midGraph.graph.edges.length === 3003 && !midGraph.graph_omitted, "graph below the byte limit kept"); acceptance++;
// A counter graph takes more than 20 bytes of JSON per state, so 150,000 states pass the limit.
const bigGraph = JSON.parse(callCheckExport(talia_check_json, counter(150000), null, 150010, 600000, 1));
assert(bigGraph.jobs.every(j => j.matched === true && !j.incomplete), "large check completes"); acceptance++;
assert(bigGraph.graph_omitted === "too_many_states" && !bigGraph.graph, "large completed graph omitted"); acceptance++;
console.log(`wasm bound/check: ${acceptance} run, ${acceptance} passed, 0 failed`);

// The fields that only the CLI writes (docs/reference/wasm.md): memory_default (the default memory budget of a run
// with no --memory-limit; wasm has no such budget) and optimize (the optimization choices of the native CLI run).
// They are removed by name from the top level of the CLI text only. Every other byte must be equal.
const CLI_ONLY = ["memory_default", "optimize"];
function topLevelMembers(text) {
  const members = [];
  let i = text.indexOf("{");
  assert(i >= 0 && text.slice(0, i).trim() === "", "a report is a JSON object");
  const end = text.lastIndexOf("}");
  const skipString = at => {
    for (let j = at + 1; ; j++) {
      if (text[j] === "\\") j++;
      else if (text[j] === '"') return j + 1;
      else if (j >= text.length) throw new Error("unterminated string");
    }
  };
  i++;
  while (i < end) {
    while (/\s|,/.test(text[i])) i++;
    if (i >= end) break;
    assert(text[i] === '"', `a member name at ${i}`);
    const start = i;
    const nameEnd = skipString(i);
    const name = JSON.parse(text.slice(i, nameEnd));
    i = nameEnd;
    let depth = 0;
    for (; i < end; i++) {
      const c = text[i];
      if (c === '"') i = skipString(i) - 1;
      else if (c === "{" || c === "[") depth++;
      else if (c === "}" || c === "]") depth--;
      else if (c === "," && depth === 0) break;
    }
    members.push({ name, start, end: i });
  }
  return { members, close: end };
}
function parityDifference(cliText, wasmText) {
  const wasm = topLevelMembers(wasmText).members;
  for (const name of CLI_ONLY) {
    if (wasm.some(m => m.name === name)) return `the wasm report has ${name}`;
  }
  const { members, close } = topLevelMembers(cliText);
  for (const name of CLI_ONLY) {
    if (members.filter(m => m.name === name).length > 1) return `the CLI report has ${name} more than once`;
  }
  const kept = members.filter(m => !CLI_ONLY.includes(m.name)).map(m => cliText.slice(m.start, m.end));
  const cli = cliText.slice(0, cliText.indexOf("{")) + "{" + kept.join(",") + "}" + cliText.slice(close + 1);
  if (cli === wasmText) return null;
  let at = 0;
  while (cli[at] === wasmText[at]) at++;
  return `first difference at byte ${at}: CLI ${JSON.stringify(cli.slice(at, at + 80))} WASM ${JSON.stringify(wasmText.slice(at, at + 80))}`;
}
{
  const base = '{"format":"talia-check-v1","jobs":[{"name":"a","states":4,"optimize":"x"}],"warnings":[]}';
  const cliOf = core => core.slice(0, -1) + ',"memory_default":{"stop_bytes":1},"optimize":[{"setting":"s","because":"a, {b}"}]}';
  const cases = [
    ["the two CLI fields only", cliOf(base), base, true],
    ["the CLI fields and a newline", cliOf(base) + "\n", base + "\n", true],
    ["one more field on the CLI side", cliOf(base.slice(0, -1) + ',"extra":1}'), base, false],
    ["one more field on the wasm side", cliOf(base), base.slice(0, -1) + ',"extra":1}', false],
    ["memory_default on the wasm side", cliOf(base), base.slice(0, -1) + ',"memory_default":{"stop_bytes":1}}', false],
    ["optimize on the wasm side", cliOf(base), base.slice(0, -1) + ',"optimize":[]}', false],
    ["another key order", cliOf('{"jobs":[{"name":"a","states":4,"optimize":"x"}],"format":"talia-check-v1","warnings":[]}'), base, false],
    ["another nested value", cliOf(base.replace('"states":4', '"states":5')), base, false],
    ["a nested optimize is not removed", cliOf(base), base.replace(',"optimize":"x"', ""), false],
    ["another number format", cliOf(base.replace('"states":4', '"states":4.0')), base, false],
  ];
  for (const [label, cli, wasm, equal] of cases) {
    assert((parityDifference(cli, wasm) === null) === equal, `parity self-test: ${label}`);
  }
  console.log(`wasm/CLI parity self-test: ${cases.length} run, ${cases.length} passed, 0 failed`);
}

if (process.env.TALIA_WASM_PARITY_CLI) {
  const directory = await mkdtemp(resolve(tmpdir(), "talia-wasm-parity-"));
  checkSourceName = resolve(directory, "w1.tal");
  const stripTiming = text => text.replace(/"elapsed_ms":\d+/g, '"elapsed_ms":0');
  let passed = 0;
  // A run-time error in a check on a wide level, and a state limit before (11) and after (15) a run-time error:
  // the counts at the stop are part of the answer, so the one-worker wasm search must give the CLI's output.
  const errorCheck = await readFile(resolve(root, "tests/fixtures/seen_disk/error_one_check.tal"), "utf8");
  const limitError = await readFile(resolve(root, "tests/fixtures/seen_disk/max_states_error.tal"), "utf8");
  const parityCases = [[small, 100, 0, null], [small, 100, 1, null], [large, 5, 1, "alpha"], [large, 5, 0, null],
    [errorCheck, 100000, 0, null], [limitError, 11, 0, null], [limitError, 15, 0, null]];
  try {
    for (const [model, states, graph, scenario] of parityCases) {
      await writeFile(checkSourceName, model);
      const args = ["check", checkSourceName, "--json", "--deterministic", "--exact", "--max-states", String(states), "--max-millis", "10000"];
      if (graph) args.push("--graph");
      if (scenario) args.push("--scenario", scenario);
      const cli = spawnSync(process.env.TALIA_WASM_PARITY_CLI, args, { encoding: "utf8" });
      assert(!cli.error && cli.stdout, `CLI parity invocation failed: ${cli.stderr}`);
      const wasm = callCheckExport(talia_check_json, model, scenario, states, 10000, graph);
      const difference = parityDifference(stripTiming(cli.stdout), stripTiming(wasm));
      assert(difference === null, `CLI/wasm JSON differs (case ${passed + 1}, ${states} states, graph ${graph}, scenario ${scenario}): ${difference}`);
      passed++;
    }
  } finally { await rm(directory, { recursive: true, force: true }); }
  console.log(`wasm/CLI parity: ${parityCases.length} run, ${passed} passed, 0 failed`);
}
