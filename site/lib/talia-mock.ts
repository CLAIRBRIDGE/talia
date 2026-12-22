import check from './demo/data/check.json';
import faultCheck from './demo/data/fault-check.json';
import graph from './demo/data/graph.json';
import faultGraph from './demo/data/graph-fault.json';
import type { CheckGraph, CheckOptions, GraphStep, SourceFile } from './talia-wasm';

/* Development-only stand-in for the bound and check calls (talia_bound_json, talia_check_json), so the
   Run UI can be built and every outcome looked at before the engine has them. Turn it on with `?talia-mock=<mode>`;
   the worker loads this file only in development. It ignores the source and answers from the recorded Jugs runs,
   reshaped into what the contract says the wasm will return. Delete it when the real calls land.

   replay      the recorded jugs.tal run: every property decided (the default for any unknown mode)
   fault       the recorded jugs-fault.tal run: within_capacity violated
   incomplete  the state budget runs out; every job shares the one exploration, so all are NotChecked with the same
               `incomplete` counts (what the real engine does for Jugs)
   timeout     the same, stopped by the time budget (after a real wait of up to 3 s)
   not-run     a mix, as from several explorations: the first job decided, the second stopped, the third NotRun
   unbounded   no finite bound (`at_most` null); the run itself completes
   too-many    completed, but the graph is left out: its JSON is over the engine's byte limit
   no-graph    completed, but this engine can't give the graph
   errors      the source doesn't compile
   hang        never answers, to test the page's backstop */

export type Mock = {
  bound(files: SourceFile[], scenario?: string): unknown;
  check(files: SourceFile[], scenario: string | undefined, o: CheckOptions): Promise<unknown>;
};

const LATENCY_MS = 400;

type Recorded = {
  states: { id: string; values: Record<string, unknown>; initial: boolean }[];
  edges: { from: string; to: string; action: string; line?: number | null }[];
};

/** A recorded graph in the report's shape: a nonempty map opens into one path per key and a record with fields into
    one per field, and each path holds its distinct leaf values. The engine also orders paths so that every state
    rebuilds in its own order; here the first state that has a path places it. */
function reportGraph(graph: Recorded): CheckGraph {
  const variables = Object.keys(graph.states[0]?.values ?? {}).sort();
  const paths: CheckGraph['paths'] = [];
  const pathIds = new Map<string, number>();
  const values: unknown[][] = [];
  const valueIds: Map<string, number>[] = [];
  const leaves = (variable: number, value: unknown, steps: GraphStep[], row: [number, number][]) => {
    const v = value as { map?: { key: unknown; value: unknown }[]; record?: string; fields?: Record<string, unknown> };
    if (v?.map?.length) {
      for (const entry of v.map) leaves(variable, entry.value, [...steps, { key: entry.key }], row);
    } else if (v?.record !== undefined && v.fields && Object.keys(v.fields).length) {
      for (const [field, inner] of Object.entries(v.fields)) {
        leaves(variable, inner, [...steps, { record: v.record, field }], row);
      }
    } else {
      const pathKey = JSON.stringify([variable, steps]);
      let path = pathIds.get(pathKey);
      if (path === undefined) {
        path = paths.length;
        pathIds.set(pathKey, path);
        paths.push({ variable, steps });
        values.push([]);
        valueIds.push(new Map());
      }
      const valueKey = JSON.stringify(value);
      let index = valueIds[path].get(valueKey);
      if (index === undefined) {
        index = values[path].length;
        valueIds[path].set(valueKey, index);
        values[path].push(value);
      }
      row.push([path, index]);
    }
  };
  const rows = graph.states.map((state) => {
    const row: [number, number][] = [];
    variables.forEach((name, variable) => {
      leaves(variable, state.values[name], [], row);
    });
    return row;
  });
  const order = paths.map((_, i) => i).sort((a, b) => paths[a].variable - paths[b].variable || a - b);
  const position = new Map(order.map((path, at) => [path, at]));
  const ids = new Map(graph.states.map((state, at) => [String(state.id), at]));
  const actions: CheckGraph['actions'] = [];
  return {
    variables,
    paths: order.map((path) => paths[path]),
    values: order.map((path) => values[path]),
    states: rows.map((row) => {
      const cells: (number | null)[] = order.map(() => null);
      for (const [path, index] of row) cells[position.get(path) as number] = index;
      return cells;
    }),
    initial: graph.states.flatMap((state, at) => (state.initial ? [at] : [])),
    actions,
    edges: graph.edges.flatMap((edge) => {
      const line = edge.line ?? 0;
      let action = actions.findIndex((item) => item.action === edge.action && item.line === line);
      if (action < 0) action = actions.push({ action: edge.action, line }) - 1;
      return [ids.get(String(edge.from)) as number, ids.get(String(edge.to)) as number, action];
    }),
  };
}
const wait = (ms: number) => new Promise((r) => setTimeout(r, ms));
// The recorded jugs runs: big 0..5 and small 0..3 give 24 states; the fault lets big reach 6, so 28.
const AT_MOST = { replay: '24', fault: '28' };

export function createMock(mode: string): Mock {
  const fault = mode === 'fault';
  const bound = (scenario?: string) =>
    mode === 'unbounded'
      ? {
          format: 'talia-bound-v1',
          scenario: scenario || null,
          at_most: null,
          unbounded_by: [{ state: 'big', type: 'Int', source: { line: 4, column: 7 } }],
        }
      : {
          format: 'talia-bound-v1',
          scenario: scenario || null,
          at_most: AT_MOST[fault ? 'fault' : 'replay'],
          unbounded_by: [],
        };

  return {
    bound: (_files, scenario) => bound(scenario),
    async check(_files, scenario, o) {
      if (mode === 'hang') await new Promise(() => {});
      if (mode === 'errors') {
        await wait(LATENCY_MS);
        return {
          format: 'talia-check-v1',
          jobs: [],
          diagnostics: [
            { stage: 'parse', message: 'unexpected `}`, expected an expression', source: { line: 13, column: 1 } },
          ],
        };
      }
      const report = structuredClone(fault ? faultCheck : check) as Record<string, unknown> & {
        jobs: Record<string, unknown>[];
      };
      report.bound = bound(scenario);
      if (mode === 'incomplete' || mode === 'timeout' || mode === 'not-run') {
        const time = mode === 'timeout';
        await wait(time ? Math.min(o.maxMillis, 3_000) : LATENCY_MS);
        const states = time ? 9 : Math.min(o.maxStates, 9);
        const incomplete = {
          budget: time ? 'max_millis' : 'max_states',
          states,
          transitions: 31,
          elapsed_ms: time ? o.maxMillis : 12,
        };
        // A stopped job is NotChecked with `incomplete`, no verdict and no trace; a later one is NotRun.
        const stopped = (j: Record<string, unknown>) => ({
          ...j,
          actual: 'NotChecked',
          matched: null,
          trace: null,
          incomplete,
        });
        const notRun = (j: Record<string, unknown>) => ({ ...j, actual: 'NotRun', matched: null, trace: null });
        report.jobs =
          mode === 'not-run'
            ? report.jobs.map((j, i) => (i === 0 ? j : i === 1 ? stopped(j) : notRun(j)))
            : report.jobs.map(stopped);
        report.graph_omitted = 'incomplete';
        return report;
      }
      await wait(LATENCY_MS);
      const g = fault ? faultGraph : graph;
      if (!o.graph) report.graph_omitted = 'not_requested';
      else if (mode === 'too-many') report.graph_omitted = 'too_many_states';
      else if (mode === 'no-graph') report.graph_omitted = 'engine';
      else report.graph = reportGraph(g);
      return report;
    },
  };
}
