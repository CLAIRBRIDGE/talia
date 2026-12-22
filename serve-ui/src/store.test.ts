import { afterEach, beforeEach, describe, expect, test } from 'bun:test';
import type { Axes } from './grid';
import {
  type AppState,
  addView,
  applyPreview,
  getState,
  gridSource,
  initialState,
  placeDrawing,
  removeView,
  runCheck,
  type Selection,
  select,
  selectJob,
  selectReport,
  setFacet,
  setFlow,
  settle,
  store,
  tidyDrawings,
  type Walk,
} from './store';
import type { Graph, Job, Report, TraceStep } from './types';

/** Five states of two buyers and a ticket count. */
const small: Graph = {
  variables: ['stage', 'tickets'],
  paths: [
    { variable: 0, steps: [{ key: 1 }] },
    { variable: 0, steps: [{ key: 2 }] },
    { variable: 1, steps: [] },
  ],
  values: [
    ['Browsing', 'Checked'],
    ['Browsing', 'Checked'],
    [1, 0],
  ],
  states: [
    [0, 0, 0],
    [1, 0, 0],
    [0, 1, 0],
    [1, 1, 0],
    [1, 0, 1],
  ],
  initial: [0],
  actions: [
    { action: 'check', line: 1 },
    { action: 'buy', line: 2 },
  ],
  edges: [0, 1, 0, 0, 2, 0, 1, 3, 0, 2, 3, 0, 1, 4, 1, 3, 3, 0],
};

const holds = (property: string): Job => ({ property, scenario: 'main', actual: 'Holds', matched: true });

const graphReport = (): Report => ({ jobs: [holds('Safe')], graph: small });

const step = (index: number, name: string, changes: TraceStep['changes']): TraceStep => ({
  index,
  initial: index === 0,
  action: { name, arguments: [] },
  changes,
});

/** A trace over `a`, `b` and `c`, each taking two values. `names` are the actions of its two steps. */
function traceJob(property: string, names: [string, string]): Job {
  return {
    property,
    scenario: 'main',
    actual: 'Counterexample',
    matched: true,
    trace: {
      steps: [
        step(0, 'Init', [
          { path: 'a', after: 0 },
          { path: 'b', after: 0 },
          { path: 'c', after: 0 },
        ]),
        step(1, names[0], [
          { path: 'a', before: 0, after: 1 },
          { path: 'b', before: 0, after: 1 },
        ]),
        step(2, names[1], [{ path: 'c', before: 0, after: 1 }]),
      ],
    },
  };
}

/** A walk of `length` states. `n` counts the steps, so it has as many values as the walk has states. */
function walkOf(length: number): Walk {
  const states = new Map(
    Array.from({ length }, (_, i) => [
      `s${i}`,
      {
        id: `s${i}`,
        values: [
          { name: 'a', value: i % 2 },
          { name: 'b', value: (i >> 1) % 2 },
          { name: 'n', value: i },
        ],
      },
    ]),
  );
  return {
    scenario: 'main',
    states,
    history: Array.from({ length }, (_, i) => ({
      id: `s${i}`,
      label: i ? 'tick' : 'Initial state',
      changes: [],
      action: i ? 'tick' : null,
      args: [],
    })),
    transitions: [],
    failing: null,
  };
}

/** Changes the state as an action does: the patch, then what follows from it. */
function put(patch: Partial<AppState>): void {
  store.setState(settle({ ...getState(), ...patch }), true);
}

/** Shows a report of traces with no graph, as a check of a model too large to send one. */
function showTraces(...jobs: Job[]): void {
  put({ runs: [{ id: 1, gen: 0, scope: '', report: { jobs } }] });
  selectReport(1);
}

function shownAxes(): Axes | null {
  return gridSource(getState())?.axes ?? null;
}

const swap = (axes: Axes | null): Axes => ({ x: (axes as Axes).y, y: (axes as Axes).x });

const realFetch = globalThis.fetch;

beforeEach(() => {
  store.setState(initialState, true);
});

afterEach(() => {
  globalThis.fetch = realFetch;
});

/** Answers every request with `report`, as the server answers a check. */
function answerChecks(report: () => Report): void {
  globalThis.fetch = (async () => Response.json(report())) as unknown as typeof fetch;
}

describe('choosing what is on show', () => {
  test('selectReport picks a job and clears the walk, the step and the selection', () => {
    const report: Report = { jobs: [holds('A'), traceJob('B', ['x', 'y'])] };
    put({
      runs: [{ id: 1, gen: 0, scope: '', report }],
      walk: walkOf(2),
      step: 1,
      selection: { kind: 'action', name: 'x' },
    });
    selectReport(1);
    const s = getState();
    expect(s.reportId).toBe(1);
    expect(s.jobIndex).toBe(1);
    expect(s.walk).toBeNull();
    expect(s.step).toBeNull();
    expect(s.selection).toBeNull();
  });

  test('selectJob sets the job and clears the walk, the step and the selection', () => {
    put({ walk: walkOf(2), step: 1, selection: { kind: 'action', name: 'x' } });
    selectJob(3);
    const s = getState();
    expect(s.jobIndex).toBe(3);
    expect(s.walk).toBeNull();
    expect(s.step).toBeNull();
    expect(s.selection).toBeNull();
  });

  test('select keeps where it was clicked', () => {
    const selection: Selection = { kind: 'node', diagram: 'stage', name: 'Browsing' };
    const rect = { left: 1, right: 2, top: 3, bottom: 4 };
    select(selection, { getBoundingClientRect: () => rect } as unknown as Element);
    expect(getState().selection).toEqual(selection);
    expect(getState().anchor).toEqual(rect);
    select(null);
    expect(getState().selection).toBeNull();
    expect(getState().anchor).toBeNull();
  });
});

describe('views', () => {
  test('a sequence chart is added once and removed with its place', () => {
    addView('sequence');
    addView('sequence');
    expect(getState().views).toEqual([{ kind: 'sequence' }]);
    placeDrawing({}, 'sequence', { x: 5, y: 6 });
    removeView(1);
    expect(getState().views).toEqual([]);
    expect(getState().placed.sequence).toBeUndefined();
  });

  test('a grid needs axes, from the caller or from the grid on show', () => {
    addView('grid');
    expect(getState().views).toEqual([]);
    addView('grid', { x: 'a', y: 'b' });
    expect(getState().views).toEqual([{ kind: 'grid', axes: { x: 'a', y: 'b' } }]);
    store.setState(initialState, true);
    applyPreview(graphReport());
    addView('grid');
    const [added] = getState().views as { kind: 'grid'; axes: Axes }[];
    expect(added?.kind).toBe('grid');
    expect(added?.axes).not.toEqual(shownAxes() as Axes);
  });

  test('setFacet changes the axes of one grid and clears the selection', () => {
    addView('sequence');
    addView('grid', { x: 'a', y: 'b' });
    select({ kind: 'action', name: 'x' });
    setFacet(2, { x: 'b', y: 'c' });
    setFacet(1, { x: 'z', y: 'z' });
    expect(getState().views).toEqual([{ kind: 'sequence' }, { kind: 'grid', axes: { x: 'b', y: 'c' } }]);
    expect(getState().selection).toBeNull();
  });
});

describe('placing drawings', () => {
  test('placeDrawing keeps every drawing where it is and rounds the moved one', () => {
    placeDrawing({ machines: { x: 1, y: 2 }, states: { x: 3, y: 4 } }, 'states', { x: 10.4, y: 20.6 });
    expect(getState().placed).toEqual({ machines: { x: 1, y: 2 }, states: { x: 10, y: 21 } });
    expect(getState().moved).toBe('states');
  });

  test('tidyDrawings lets the canvas arrange them again', () => {
    placeDrawing({}, 'machines', { x: 1, y: 1 });
    tidyDrawings();
    expect(getState().placed).toEqual({});
    expect(getState().moved).toBeNull();
  });
});

describe('report axes', () => {
  test('axes chosen for a run stay with that run', async () => {
    answerChecks(graphReport);
    await runCheck();
    await runCheck();
    expect(getState().runs.map((run) => run.id)).toEqual([1, 2]);
    const auto = shownAxes();
    expect(auto).not.toBeNull();
    gridSource(getState())?.setAxes(swap(auto));
    expect(shownAxes()).toEqual(swap(auto));
    expect(getState().reportAxes).toEqual({ '2': swap(auto) });
    selectReport(1);
    expect(shownAxes()).toEqual(auto);
    selectReport(2);
    expect(shownAxes()).toEqual(swap(auto));
  });

  test('a new preview starts with the axes the page picks', () => {
    applyPreview(graphReport());
    const auto = shownAxes();
    gridSource(getState())?.setAxes(swap(auto));
    expect(shownAxes()).toEqual(swap(auto));
    applyPreview(graphReport());
    expect(shownAxes()).toEqual(auto);
    expect(getState().reportAxes).toEqual({});
  });

  test('a choice made on a preview that has since been replaced is dropped', () => {
    applyPreview(graphReport());
    const old = gridSource(getState());
    applyPreview(graphReport());
    old?.setAxes(swap(old.axes));
    expect(getState().reportAxes).toEqual({});
  });
});

describe('trace axes', () => {
  test('a new path takes the axes the page picks', () => {
    showTraces(traceJob('A', ['x', 'y']), traceJob('B', ['p', 'q']));
    selectJob(0);
    const auto = shownAxes();
    expect(getState().traceAxes).toEqual({ key: 'Initial state>x>y', axes: auto });
    gridSource(getState())?.setAxes(swap(auto));
    selectJob(1);
    expect(getState().traceAxes).toEqual({ key: 'Initial state>p>q', axes: auto });
    selectJob(0);
    expect(shownAxes()).toEqual(auto);
  });

  test("a person's choice holds while the path stays", () => {
    showTraces(traceJob('A', ['x', 'y']));
    const chosen = swap(shownAxes());
    gridSource(getState())?.setAxes(chosen);
    setFlow('down');
    select({ kind: 'action', name: 'x' });
    put({ step: 1 });
    expect(shownAxes()).toEqual(chosen);
  });

  test('a walk keeps its axes while they fit, and takes new ones once outgrown', () => {
    put({ walk: walkOf(2) });
    const first = getState().traceAxes;
    expect(first?.key).toBe('walk');
    expect(first?.axes).toMatchObject({ x: 'n', y: 'a' });
    put({ walk: walkOf(4) });
    expect(getState().traceAxes).toBe(first);
    const chosen = { x: 'b', y: 'n' };
    gridSource(getState())?.setAxes(chosen);
    put({ walk: walkOf(8) });
    expect(shownAxes()).toEqual(chosen);
    // Nine values of `n` are too many for an axis.
    put({ walk: walkOf(9) });
    expect(shownAxes()).not.toBeNull();
    expect(shownAxes()?.x).not.toBe('n');
    expect(shownAxes()?.y).not.toBe('n');
  });

  test('leaving the walk for a trace resets the axes', () => {
    put({ walk: walkOf(4) });
    gridSource(getState())?.setAxes({ x: 'b', y: 'n' });
    showTraces(traceJob('A', ['x', 'y']));
    expect(getState().traceAxes?.key).toBe('Initial state>x>y');
    expect(shownAxes()).not.toEqual({ x: 'b', y: 'n' });
  });

  test('settle returns the same state when nothing changes', () => {
    showTraces(traceJob('A', ['x', 'y']));
    const s = getState();
    expect(settle(s)).toBe(s);
    put({ walk: walkOf(4) });
    expect(settle(getState())).toBe(getState());
  });
});

describe('gridSource', () => {
  test('reading changes no state', () => {
    for (const show of [
      () => applyPreview(graphReport()),
      () => showTraces(traceJob('A', ['x', 'y'])),
      () => put({ walk: walkOf(4) }),
    ]) {
      show();
      const before = getState();
      const one = gridSource(before);
      const two = gridSource(before);
      expect(one?.axes).not.toBeNull();
      expect(two?.axes).toEqual(one?.axes as Axes);
      expect(two?.axes).toBe(one?.axes as Axes);
      expect(getState()).toBe(before);
    }
  });

  test('nothing to show gives no grid', () => {
    expect(gridSource(getState())).toBeNull();
  });
});
