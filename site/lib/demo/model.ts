import check from './data/check.json';
import faultCheck from './data/fault-check.json';
import graph from './data/graph.json';
import faultGraph from './data/graph-fault.json';
import { JUGS_FAULT_SOURCE, JUGS_SOURCE } from './data/sources';
import { jugsForReaders } from './reader-comments';

export type Vals = { big: number; small: number };
export type Change = { path: string; before: number | null; after: number };
export type Step = {
  index: number;
  action: string;
  line: number | null;
  changes: Change[];
  state: Vals;
};
export type Trace = {
  kind: 'witness' | 'counterexample' | 'path';
  property: string;
  steps: Step[];
};
export type GNode = { id: string; big: number; small: number; initial: boolean };
export type GEdge = { from: string; to: string; action: string; line: number | null };
export type Verdict = 'holds' | 'violated' | 'reached';
export type Result = {
  property: string;
  kind: 'invariant' | 'reach';
  line: number;
  verdict: Verdict;
  steps: number | null;
};
export type Scenario = {
  id: 'correct' | 'fault';
  file: string;
  source: string;
  nodes: GNode[];
  edges: GEdge[];
  trace: Trace;
  results: Result[];
  states: number;
  transitions: number;
  maxBig: number;
  changedLine: number | null;
  violationLine: number | null;
};

export const keyOf = (v: Vals) => `${v.big},${v.small}`;

type RawJob = (typeof check.jobs)[number];
type RawGraph = typeof graph;

function buildTrace(job: RawJob, kind: Trace['kind']): Trace {
  const steps: Step[] = [];
  let state: Vals = { big: 0, small: 0 };
  for (const s of job.trace?.steps ?? []) {
    const changes = s.changes.map((c) => ({
      path: c.path,
      before: c.before as number | null,
      after: c.after as number,
    }));
    state = { ...state };
    for (const c of changes) state[c.path as keyof Vals] = c.after;
    steps.push({
      index: s.index,
      action: s.action.name,
      line: s.action.source?.line ?? null,
      changes,
      state,
    });
  }
  return { kind, property: job.property, steps };
}

function buildGraph(raw: RawGraph) {
  const byId = new Map<string, Vals>();
  const nodes: GNode[] = raw.states.map((s) => {
    const v = s.values as unknown as Vals;
    byId.set(s.id, v);
    return { id: keyOf(v), big: v.big, small: v.small, initial: s.initial };
  });
  const seen = new Set<string>();
  const edges: GEdge[] = [];
  const valsOf = (id: string) => {
    const v = byId.get(id);
    if (!v) throw new Error(`graph edge names unknown state ${id}`);
    return v;
  };
  for (const e of raw.edges) {
    const from = keyOf(valsOf(e.from));
    const to = keyOf(valsOf(e.to));
    if (from === to || seen.has(`${from}>${to}`)) continue;
    seen.add(`${from}>${to}`);
    edges.push({ from, to, action: e.action, line: e.line });
  }
  return { nodes, edges };
}

function buildResults(jobs: RawJob[]): Result[] {
  return jobs
    .filter((j) => j.property !== '<structural>')
    .map((j) => {
      const kind = j.property === 'four_gallons' ? 'reach' : 'invariant';
      const verdict: Verdict = j.actual === 'Holds' ? 'holds' : j.actual === 'Witness' ? 'reached' : 'violated';
      return {
        property: j.property,
        kind,
        line: j.source.line,
        verdict,
        steps: j.trace ? j.trace.steps.length - 1 : null,
      };
    });
}

const g1 = buildGraph(graph);
const g2 = buildGraph(faultGraph as RawGraph);

export const scenarios: Record<Scenario['id'], Scenario> = {
  correct: {
    id: 'correct',
    file: 'jugs.tal',
    source: jugsForReaders(JUGS_SOURCE),
    ...g1,
    trace: buildTrace(check.jobs[2], 'witness'),
    results: buildResults(check.jobs),
    states: check.jobs[0].states,
    transitions: check.jobs[0].transitions,
    maxBig: 5,
    changedLine: null,
    violationLine: null,
  },
  fault: {
    id: 'fault',
    file: 'jugs.tal',
    source: jugsForReaders(JUGS_FAULT_SOURCE),
    ...g2,
    trace: buildTrace(faultCheck.jobs[1] as RawJob, 'counterexample'),
    results: buildResults(faultCheck.jobs as RawJob[]),
    states: faultCheck.jobs[0].states,
    transitions: faultCheck.jobs[0].transitions,
    maxBig: 6,
    changedLine: 29,
    violationLine: 55,
  },
};

// Placeholder: the domain and the install script are not decided yet.
export const INSTALL = 'curl -fsSL https://talia.run/install | sh';
