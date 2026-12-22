import type { ViewV1 } from './model-view';

/* The Talia front end compiled to wasm32 (parse → check → view), run in Web Workers (lib/talia.worker.ts). The
   engineering session's build exports a plain C ABI, no wasm-bindgen:
     talia_alloc(len) -> ptr
     talia_view_json(sources_ptr, sources_len, scenario_ptr, scenario_len) -> ptr
     talia_free(ptr, len)          // with the exact length that was allocated
   and (Talia docs/reference/wasm.md; optional here, for a wasm without them):
     talia_bound_json(sources_ptr, sources_len, scenario_ptr, scenario_len) -> ptr
     talia_check_json(sources_ptr, sources_len, scenario_ptr, scenario_len, max_states, max_millis, graph) -> ptr
   W1 also adds one import, env.talia_now_ms() -> f64, for the time budget. A module without imports ignores it.
   Input is UTF-8 JSON `[{"name", "text"}]` plus a scenario name (empty: every scenario); the result is a 4-byte
   little-endian length, then UTF-8 JSON. view gives talia-view-v1, bound talia-bound-v1, check talia-check-v1 (the
   `talia check --json` report); a source that doesn't compile gives talia-check-v1 diagnostics instead. Reference
   loader: scripts/build/wasm_smoke.mjs in the Talia repo.
   A view takes about 67 ms on Paxos, too long for the main thread on every key, hence the worker. A check can take
   seconds, so it runs in a second worker that can be stopped by terminating it (runCheck). */

/** The engine's address. The build adds a hash of the file (next.config.mjs), so that no cache gives a page an engine of
    another build. */
export const TALIA_WASM_URL = `/talia/talia.wasm${process.env.TALIA_WASM_TAG ? `?v=${process.env.TALIA_WASM_TAG}` : ''}`;

/** Whether the page may load the engine in the browser (public/talia/talia.wasm, the one that `just wasm-check`
    builds and checks in the Talia repo). The pages show the output recorded by scripts/record-talia.ts and fetch the
    engine only when the reader asks to edit a model. With it off, loadTalia and loadEngine never fetch the wasm,
    runCheck answers `unavailable` at once, and the code panes are read-only: then the home page's model-view text and
    the "Try it" lines of content/learn ask for editing that the page cannot do, and must change. */
export const TALIA_LIVE = true;

export type Diagnostic = { message: string; detail: string | null; line: number | null; column: number | null };
export type SourceFile = { name: string; text: string };
export type Failed = { ok: false; diagnostics: Diagnostic[] };
export type ViewResult = { ok: true; view: ViewV1 } | Failed;

type Span = { line: number; column?: number } | null;

/** talia-bound-v1: an upper bound on the state count from the state variables' types, before any exploration.
    `at_most` is a decimal string (it passes 2^53 quickly), or null when a type has no finite bound; `unbounded_by`
    then names the states and types responsible. */
export type Bound = {
  format: 'talia-bound-v1';
  scenario: string | null;
  at_most: string | null;
  unbounded_by: { state: string; type: string; source: Span }[];
};
export type BoundResult = { ok: true; bound: Bound } | Failed;

export type CheckOptions = { maxStates: number; maxMillis: number; graph: boolean };
/** The engine's defaults. The budgets cover the whole call: one state count over every scenario, one deadline. */
export const CHECK_DEFAULTS: CheckOptions = { maxStates: 100_000, maxMillis: 10_000, graph: false };

export type TraceStep = {
  index: number;
  initial?: boolean;
  action: { name: string; source: Span };
  changes: { path: string; before: unknown; after: unknown }[];
};
/** One job of the report: a property in a scenario. `actual` is a verdict (Holds, Counterexample, Witness, …) or an
    outcome without one. From W1, a job stopped by a budget is "NotChecked" WITH `incomplete` (no verdict, no trace;
    jobs sharing the stopped exploration share its counts), and jobs after the stop are "NotRun". "NotChecked" without
    `incomplete` keeps its old meaning (e.g. `reason: "not selected"`). `bound` on a job is its symbolic search depth,
    not the state bound, which is the report's top-level `bound`. Fields may be added within v1; anything not listed
    here is kept but not read. */
export type CheckJob = {
  property: string;
  scenario: string | null;
  source: Span;
  actual: string;
  matched: boolean | null;
  trace?: { steps: TraceStep[] } | null;
  states: number | null;
  transitions: number | null;
  incomplete?: { budget: 'max_states' | 'max_millis'; states: number; transitions: number; elapsed_ms: number };
  [field: string]: unknown;
};
/** One step from a variable to a leaf of its value: a map key, or a field of a record of one constructor. */
export type GraphStep = { key: unknown } | { record: string; field: string };
/** The explored state graph, only when asked for, the run completed and its JSON fits the engine's byte limit. Each
    leaf value is stored once for its path. A state is a row with one cell for each path: an index into that path's
    values, or null where the state has no value there. A state's id is its position. `edges` holds flat triples of
    from, to and an index into `actions`. */
export type CheckGraph = {
  variables: string[];
  paths: { variable: number; steps: GraphStep[] }[];
  values: unknown[][];
  states: (number | null)[][];
  initial: number[];
  actions: { action: string; line: number }[];
  edges: number[];
};
export type GraphOmitted = 'not_requested' | 'incomplete' | 'too_many_states' | 'engine';
export type CheckReport = {
  format: 'talia-check-v1';
  jobs: CheckJob[];
  bound?: Bound;
  graph?: CheckGraph;
  graph_omitted?: GraphOmitted;
  [field: string]: unknown;
};
export type CheckResult = { ok: true; report: CheckReport } | Failed;

/** What the loaded engine can do. `mock` names the dev stand-in answering bound and check, if one is on. */
export type Caps = { bound: boolean; check: boolean; mock: string | null };

type Call = (...args: number[]) => number;
type Exports = {
  memory: WebAssembly.Memory;
  talia_alloc: (len: number) => number;
  talia_free: (ptr: number, len: number) => void;
  talia_view_json: Call;
  talia_bound_json?: Call;
  talia_check_json?: Call;
};

/* ---------- In the worker ---------- */

export const TALIA_IMPORTS = { env: { talia_now_ms: () => performance.now() } };

export async function instantiate(bytes: ArrayBuffer) {
  const { instance } = await WebAssembly.instantiate(bytes, TALIA_IMPORTS);
  return wrap(instance.exports as unknown as Exports);
}

export type Api = Awaited<ReturnType<typeof instantiate>>;

function wrap(x: Exports) {
  const enc = new TextEncoder();
  const dec = new TextDecoder();
  const put = (bytes: Uint8Array) => {
    if (bytes.length === 0) return 0;
    const ptr = x.talia_alloc(bytes.length);
    new Uint8Array(x.memory.buffer, ptr, bytes.length).set(bytes);
    return ptr;
  };
  const call = (fn: Call, files: SourceFile[], scenario: string | undefined, ...rest: number[]): unknown => {
    const src = enc.encode(JSON.stringify(files));
    const scn = enc.encode(scenario ?? '');
    const sp = put(src);
    const cp = put(scn);
    const out = fn(sp, src.length, cp, scn.length, ...rest);
    // Read only after the call: memory may have grown, which replaces the buffer.
    const len = new DataView(x.memory.buffer).getUint32(out, true);
    const json = JSON.parse(dec.decode(new Uint8Array(x.memory.buffer, out + 4, len)));
    if (sp) x.talia_free(sp, src.length);
    if (cp) x.talia_free(cp, scn.length);
    x.talia_free(out, len + 4);
    return json;
  };
  const { talia_bound_json: bound, talia_check_json: check } = x;
  return {
    view: (files: SourceFile[], scenario?: string): ViewResult => {
      const json = call(x.talia_view_json, files, scenario) as { format?: string };
      return json.format === 'talia-view-v1' ? { ok: true, view: json as ViewV1 } : failed(json);
    },
    bound: bound ? (files: SourceFile[], scenario?: string) => parseBound(call(bound, files, scenario)) : null,
    check: check
      ? (files: SourceFile[], scenario: string | undefined, o: CheckOptions) =>
          parseCheck(call(check, files, scenario, o.maxStates >>> 0, o.maxMillis >>> 0, o.graph ? 1 : 0))
      : null,
  };
}

export function parseBound(json: unknown): BoundResult {
  const j = json as { format?: string };
  return j.format === 'talia-bound-v1' ? { ok: true, bound: j as Bound } : failed(json);
}

/** A report with jobs is a result, whatever its verdicts; diagnostics and no jobs means the source didn't compile
    (or a budget was 0). */
export function parseCheck(json: unknown): CheckResult {
  const j = json as { format?: string; jobs?: unknown[]; diagnostics?: unknown[] };
  const errors = (j.diagnostics?.length ?? 0) > 0 && !j.jobs?.length;
  return j.format === 'talia-check-v1' && Array.isArray(j.jobs) && !errors
    ? { ok: true, report: j as CheckReport }
    : failed(json);
}

/** talia-check-v1 diagnostics: `{stage, message, source}`. Parse messages are one readable line too
    ("unexpected `!`, expected an expression or `choose`"), so every stage shows as is. */
function failed(json: unknown): Failed {
  const list =
    (json as { diagnostics?: { message?: string; source?: { line?: number; column?: number } | null }[] })
      .diagnostics ?? [];
  if (!list.length) return fail('The source does not compile.');
  return {
    ok: false,
    diagnostics: list.map((d) => ({
      message: d.message ?? 'Error',
      detail: null,
      line: d.source?.line ?? null,
      column: d.source?.column ?? null,
    })),
  };
}

export const fail = (message: string): Failed => ({
  ok: false,
  diagnostics: [{ message, detail: null, line: null, column: null }],
});
