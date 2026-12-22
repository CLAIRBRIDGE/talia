import { afterEach, beforeEach, describe, expect, test } from 'bun:test';
import { type Axes, autoAxes, buildGrid, candidates, fromGraph, type Grid, rankAxes } from '../grid';
import {
  addView,
  currentFacets,
  currentGrid,
  getState,
  gridSource,
  initialState,
  loadKept,
  removeView,
  runCheck,
  selectedCellStates,
  selectFromKey,
  selectReport,
  store,
} from '../store';
import type { Graph, Job, Report } from '../types';
import type { SentGrid } from './served';

/* The page against a fake server that keeps the graph: what it asks `POST /api/grid` for, and what it does with each
   answer. The fake answers what the page itself makes of the graph, in the form the server sends. */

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

const data = fromGraph(small);
const auto = autoAxes(data) as Axes;
const mainAxes = { x: auto.x, y: auto.y };

const holds: Job = { property: 'Safe', scenario: 'main', actual: 'Holds', matched: true };
const kept = (): Report => ({
  jobs: [holds],
  graph_kept: true,
  selection: { scenario: ['main'], property: [] },
});

type GridBody = {
  scenario?: string[];
  property?: string[];
  file?: boolean;
  axes?: Axes;
  cell?: { x: string | null; y: string | null };
};

/** A grid as the server sends it. */
function sent(grid: Grid): SentGrid {
  return {
    x: grid.x,
    y: grid.y,
    cols: grid.cols,
    rows: grid.rows,
    cells: grid.cells.map((cell) => ({
      key: cell.key,
      col: cell.col,
      row: cell.row,
      count: cell.count,
      initial: cell.initial,
    })),
    links: grid.links.map((link) => ({
      from: grid.cells.indexOf(link.from),
      to: grid.cells.indexOf(link.to),
      count: link.count,
      actions: link.actions,
      back: link.back,
      blocked: link.blocked,
      span: link.span,
    })),
    shared: grid.shared,
    steps: grid.steps,
    inside: grid.inside,
  };
}

function serverAnswer(body: GridBody): Record<string, unknown> {
  const answer: Record<string, unknown> = {
    protocol: 'talia-serve-v1',
    candidates: candidates(data),
    ranked: rankAxes(data),
    auto: mainAxes,
    states: data.states.length,
  };
  const { axes, cell } = body;
  if (axes && cell) {
    const states = data.states.filter(
      (item) => (item.flat[axes.x] ?? null) === cell.x && (item.flat[axes.y] ?? null) === cell.y,
    );
    answer.cell_states = states.slice(0, 50).map((item) => item.flat);
    answer.cell_total = states.length;
  } else if (axes) {
    answer.grid = sent(buildGrid(data, axes.x, axes.y));
  }
  return answer;
}

let checks: Record<string, unknown>[] = [];
let pending: { body: GridBody; answer: (status: number) => void }[] = [];
let asked = 0;

/** A server whose checks answer `report` at once, and whose grid requests wait for `answer`. */
function serve(report: () => Report): void {
  checks = [];
  pending = [];
  asked = 0;
  globalThis.fetch = (async (url: string, init?: RequestInit) => {
    const body = JSON.parse(String(init?.body ?? '{}'));
    if (url === '/api/check') {
      checks.push(body);
      return Response.json(report());
    }
    asked++;
    return new Promise<Response>((resolve) => {
      pending.push({
        body,
        answer: (status) =>
          resolve(
            status === 200
              ? Response.json(serverAnswer(body))
              : Response.json({ protocol: 'talia-serve-v1', diagnostics: [] }, { status }),
          ),
      });
    });
  }) as unknown as typeof fetch;
}

const flush = async () => {
  for (let i = 0; i < 3; i++) await new Promise((resolve) => setTimeout(resolve, 0));
};

/** Answers the oldest waiting grid request, lets the page take the answer, and gives what was asked. */
async function answer(status = 200): Promise<GridBody> {
  const first = pending.shift();
  if (!first) throw new Error('no grid request is waiting');
  first.answer(status);
  await flush();
  return first.body;
}

/** Runs a check whose report the server keeps the graph of, and lets the page load its main grid. */
async function shown(): Promise<Grid> {
  await runCheck();
  await answer();
  await answer();
  return currentGrid(getState()) as Grid;
}

const realFetch = globalThis.fetch;

beforeEach(() => {
  store.setState(initialState, true);
});

afterEach(() => {
  globalThis.fetch = realFetch;
});

describe('a graph that the server keeps', () => {
  test('the page asks for the axes once, then for the grid on show, and loads meanwhile', async () => {
    serve(kept);
    await runCheck();
    expect(checks[0]).toMatchObject({ graph: true, graph_on_server: true });
    expect(gridSource(getState())?.loading).toBe(true);
    expect(currentGrid(getState())).toBeNull();
    expect(await answer()).toEqual({ scenario: ['main'], property: [], file: false });
    expect(gridSource(getState())?.axes).toEqual(mainAxes);
    expect(gridSource(getState())?.candidates).toEqual(candidates(data));
    expect(gridSource(getState())?.loading).toBe(true);
    expect(await answer()).toEqual({ scenario: ['main'], property: [], file: false, axes: mainAxes });
    const source = gridSource(getState());
    expect(source?.loading).toBe(false);
    expect(source?.data).toBeNull();
    expect(source?.ranked()).toEqual(rankAxes(data));
    const grid = currentGrid(getState()) as Grid;
    const page = buildGrid(data, mainAxes.x, mainAxes.y);
    expect(grid.cells.map((cell) => [cell.key, cell.count, cell.ids])).toEqual(
      page.cells.map((cell) => [cell.key, cell.count, []]),
    );
    expect(grid.links.map((link) => [link.key, link.from.key, link.to.key, link.actions])).toEqual(
      page.links.map((link) => [link.key, link.from.key, link.to.key, link.actions]),
    );
    for (const item of data.states) expect(grid.cellOf(item.flat)).toBe(page.cellOf(item.flat));
    // Reading changes nothing, and asks nothing more.
    expect(currentGrid(getState())).toBe(grid);
    expect(currentFacets(getState())).toEqual([{ facet: 0, grid }]);
    expect(asked).toBe(2);
  });

  test('a page that opens asks for the kept result without its graph', async () => {
    serve(kept);
    await loadKept();
    expect(checks[0]).toMatchObject({ kept: true, graph_on_server: true });
    expect(getState().runs).toHaveLength(1);
    expect(pending).toHaveLength(1);
  });

  test('new axes are asked for once, and an answer for axes no longer on show is dropped', async () => {
    serve(kept);
    await shown();
    addView('grid');
    const added = (getState().views[0] as { axes: Axes }).axes;
    expect(pending.map((item) => item.body.axes)).toEqual([added]);
    expect(currentFacets(getState())).toHaveLength(1);
    removeView(1);
    await answer();
    expect(getState().served['1']?.grids[JSON.stringify([added.x, added.y])]).toBeUndefined();
    addView('grid', added);
    expect(pending).toHaveLength(1);
    await answer();
    expect(currentFacets(getState()).map((item) => [item.grid.x, item.grid.y])).toEqual([
      [mainAxes.x, mainAxes.y],
      [added.x, added.y],
    ]);
  });

  test('the axes of a report no longer on show are dropped, and asked for again when it is', async () => {
    serve(kept);
    await runCheck();
    await runCheck();
    expect(pending).toHaveLength(2);
    await answer();
    expect(getState().served['1']).toBeUndefined();
    await answer();
    expect(gridSource(getState())?.axes).toEqual(mainAxes);
    // The grid of the report on show is asked for, then the axes of the report shown again.
    selectReport(1);
    expect(pending.map((item) => item.body)).toEqual([
      { scenario: ['main'], property: [], file: false, axes: mainAxes },
      { scenario: ['main'], property: [], file: false },
    ]);
  });

  test('a selected cell gets its states from the server, and an older answer is dropped', async () => {
    serve(kept);
    const grid = await shown();
    const [first, second] = [...grid.cells].sort((a, b) => b.count - a.count) as Grid['cells'];
    selectFromKey(`cell:0:${first?.key}`);
    expect(pending[0]?.body.cell).toEqual({
      x: grid.cols[first?.col as number] ?? null,
      y: grid.rows[first?.row as number] ?? null,
    });
    expect(selectedCellStates(getState())).toBe('loading');
    selectFromKey(`cell:0:${second?.key}`);
    await answer();
    expect(selectedCellStates(getState())).toBe('loading');
    await answer();
    const states = selectedCellStates(getState());
    expect(Array.isArray(states) && states.length).toBe(second?.count as number);
    expect(Array.isArray(states) && states.every((flat) => grid.cellOf(flat) === second?.key)).toBe(true);
    expect(asked).toBe(4);
    selectFromKey(`cell:0:${second?.key}`);
    expect(asked).toBe(4);
  });

  test('when the server holds no graph, the page draws the path on show', async () => {
    const traced: Job = {
      property: 'Live',
      scenario: 'main',
      actual: 'Counterexample',
      matched: true,
      trace: {
        steps: [
          {
            index: 0,
            initial: true,
            action: { name: 'Init', arguments: [] },
            changes: [
              { path: 'a', after: 0 },
              { path: 'b', after: 0 },
            ],
          },
          {
            index: 1,
            initial: false,
            action: { name: 'go', arguments: [] },
            changes: [
              { path: 'a', before: 0, after: 1 },
              { path: 'b', before: 0, after: 1 },
            ],
          },
        ],
      },
    };
    serve(() => ({ ...kept(), jobs: [traced] }));
    await runCheck();
    await answer(404);
    const source = gridSource(getState());
    expect(source?.traceOnly).toBe(true);
    expect(getState().traceAxes?.axes).toEqual(source?.axes as Axes);
    expect(pending).toHaveLength(0);
  });

  test('a report that carries its graph is drawn by the page, with no grid request', async () => {
    serve(() => ({ jobs: [holds], graph: small }));
    await runCheck();
    expect(gridSource(getState())?.data).not.toBeNull();
    expect(currentGrid(getState())).not.toBeNull();
    expect(asked).toBe(0);
  });
});
