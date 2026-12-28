import { describe, expect, test } from 'bun:test';
import { autoAxes, buildGrid, candidates, type Flat, flatten, fromGraph, GRID, type GridData } from './grid';
import type { Graph, GraphStep, Value } from './types';

/** Five states of two buyers and a ticket count. State 4 differs from state 1 only in `tickets`. */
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

function dataOf(rows: Flat[], edges: [number, number][] = []): GridData {
  const states = rows.map((flat, i) => ({ id: String(i), flat, initial: i === 0 }));
  return {
    states,
    edges: edges.map(([from, to]) => ({ from: String(from), to: String(to), action: null })),
    byId: new Map(states.map((item) => [item.id, item])),
  };
}

describe('flatten', () => {
  test('a scalar is one value under its path', () => {
    const out: Flat = {};
    flatten(3, 'big', out);
    expect(out).toEqual({ big: '3' });
  });

  test('a string, a boolean and null are written as text', () => {
    const out: Flat = {};
    flatten('a', 's', out);
    flatten(true, 'b', out);
    flatten(null, 'n', out);
    expect(out).toEqual({ s: 'a', b: 'true', n: 'null' });
  });

  test('a map opens into one value for each key', () => {
    const out: Flat = {};
    flatten(
      {
        map: [
          { key: 1, value: 'A' },
          { key: 2, value: 'B' },
        ],
      },
      'stage',
      out,
    );
    expect(out).toEqual({ 'stage[1]': 'A', 'stage[2]': 'B' });
  });

  test('a map in a map opens at both levels', () => {
    const out: Flat = {};
    const inner = (v: Value): Value => ({ map: [{ key: 'x', value: v }] });
    flatten(
      {
        map: [
          { key: 1, value: inner(5) },
          { key: 2, value: inner(6) },
        ],
      },
      'm',
      out,
    );
    expect(out).toEqual({ 'm[1][x]': '5', 'm[2][x]': '6' });
  });

  test('a set and a record stay one value', () => {
    const out: Flat = {};
    flatten({ set: [1, 2] }, 's', out);
    flatten({ record: 'P', fields: { a: 1 } }, 'r', out);
    expect(out).toEqual({ s: '{1, 2}', r: 'P(a: 1)' });
  });

  test('an empty map gives no value', () => {
    const out: Flat = {};
    flatten({ map: [] }, 'm', out);
    expect(out).toEqual({});
  });
});

describe('fromGraph', () => {
  test('map keys become part of the name, and a scalar keeps the variable name', () => {
    const data = fromGraph(small);
    expect(data.states).toHaveLength(5);
    expect(data.states[1]).toEqual({
      id: '1',
      flat: { 'stage[1]': 'Checked', 'stage[2]': 'Browsing', tickets: '1' },
      initial: false,
    });
    expect(data.states[4]?.flat.tickets).toBe('0');
  });

  test('the initial states are marked', () => {
    const data = fromGraph(small);
    expect(data.states.map((item) => item.initial)).toEqual([true, false, false, false, false]);
  });

  test('edges are read as triples, with the action name', () => {
    const data = fromGraph(small);
    expect(data.edges).toHaveLength(6);
    expect(data.edges[0]).toEqual({ from: '0', to: '1', action: 'check' });
    expect(data.edges[4]).toEqual({ from: '1', to: '4', action: 'buy' });
    expect(data.edges[5]).toEqual({ from: '3', to: '3', action: 'check' });
  });

  test('a trailing partial triple is ignored', () => {
    const data = fromGraph({ ...small, edges: [0, 1, 0, 2, 3] });
    expect(data.edges).toHaveLength(1);
  });

  test('an action index with no action gives a null action', () => {
    const data = fromGraph({ ...small, edges: [0, 1, 9] });
    expect(data.edges[0]?.action).toBeNull();
  });

  test('byId finds a state by its id', () => {
    const data = fromGraph(small);
    expect(data.byId.get('3')).toBe(data.states[3]);
  });

  test('a state with no value at a path has no entry for it', () => {
    const data = fromGraph({
      ...small,
      states: [
        [0, null, 0],
        [1, 1, null],
      ],
      initial: [0],
      edges: [],
    });
    expect(data.states[0]?.flat).toEqual({ 'stage[1]': 'Browsing', tickets: '1' });
    expect(data.states[1]?.flat).toEqual({ 'stage[1]': 'Checked', 'stage[2]': 'Checked' });
  });

  test('field cells of a record make one record value', () => {
    const graph: Graph = {
      variables: ['r'],
      paths: [
        { variable: 0, steps: [{ record: 'P', field: 'a' }] },
        { variable: 0, steps: [{ record: 'P', field: 'b' }] },
      ],
      values: [[1, 2], [7]],
      states: [
        [0, 0],
        [1, 0],
      ],
      initial: [0],
      actions: [],
      edges: [],
    };
    const data = fromGraph(graph);
    expect(data.states.map((item) => item.flat.r)).toEqual(['P(a: 1, b: 7)', 'P(a: 2, b: 7)']);
  });

  test('a map of records keeps the key in the name and the record as the value', () => {
    const steps = (key: number, field: string): GraphStep[] => [{ key }, { record: 'P', field }];
    const graph: Graph = {
      variables: ['m'],
      paths: [
        { variable: 0, steps: steps(1, 'a') },
        { variable: 0, steps: steps(1, 'b') },
        { variable: 0, steps: steps(2, 'a') },
        { variable: 0, steps: steps(2, 'b') },
      ],
      values: [[1], [2], [3], [4]],
      states: [[0, 0, 0, 0]],
      initial: [0],
      actions: [],
      edges: [],
    };
    expect(fromGraph(graph).states[0]?.flat).toEqual({ 'm[1]': 'P(a: 1, b: 2)', 'm[2]': 'P(a: 3, b: 4)' });
  });
});

describe('candidates', () => {
  test('a path with one value is not an axis', () => {
    const data = dataOf([
      { a: '1', b: 'x' },
      { a: '1', b: 'y' },
    ]);
    expect(candidates(data)).toEqual(['b']);
  });

  test('a path with two values is an axis', () => {
    const data = dataOf([{ a: '1' }, { a: '2' }]);
    expect(candidates(data)).toEqual(['a']);
  });

  test('a path with GRID.maxValues values is an axis and one with more is not', () => {
    const rows: Flat[] = [];
    for (let i = 0; i <= GRID.maxValues; i++) {
      rows.push({ at: String(i), under: String(Math.min(i, GRID.maxValues - 1)) });
    }
    const data = dataOf(rows);
    expect(candidates(data)).toEqual(['under']);
  });

  test('the paths come in the order of their first state', () => {
    const data = dataOf([
      { z: '1', a: '1' },
      { z: '2', a: '2' },
    ]);
    expect(candidates(data)).toEqual(['z', 'a']);
  });

  test('a graph from the report gives its three paths', () => {
    expect(candidates(fromGraph(small))).toEqual(['stage[1]', 'stage[2]', 'tickets']);
  });

  test('no states give no candidates', () => {
    expect(candidates(dataOf([]))).toEqual([]);
  });
});

describe('autoAxes', () => {
  test('there are no axes when no path has two values', () => {
    expect(autoAxes(dataOf([{ a: '1' }, { a: '1' }]))).toBeNull();
    expect(autoAxes(dataOf([{ a: '1' }, { a: '2' }]))).toBeNull();
  });

  test('two paths with two values each are the axes', () => {
    const data = dataOf([
      { a: '0', b: '0' },
      { a: '1', b: '0' },
      { a: '0', b: '1' },
    ]);
    const axes = autoAxes(data);
    expect([axes?.x, axes?.y].sort()).toEqual(['a', 'b']);
  });

  test('the pair that hides least is chosen', () => {
    // `c` follows `a`, so `a` and `c` put two states in one cell, and `b` with `a` or `c` does not.
    const data = dataOf(
      [
        { a: '0', b: '0', c: '0' },
        { a: '1', b: '0', c: '1' },
        { a: '0', b: '1', c: '0' },
        { a: '1', b: '1', c: '1' },
      ],
      [[0, 1]],
    );
    const axes = autoAxes(data);
    expect(axes).not.toBeNull();
    expect(new Set([axes?.x, axes?.y])).not.toEqual(new Set(['a', 'c']));
    const grid = buildGrid(data, axes?.x as string, axes?.y as string);
    expect(grid.shared + grid.inside).toBe(0);
  });

  test('on the small graph the chosen pair hides no more than any other pair', () => {
    const data = fromGraph(small);
    const hidden = (x: string, y: string) => {
      const grid = buildGrid(data, x, y);
      return grid.shared + grid.inside;
    };
    const axes = autoAxes(data);
    expect(axes).not.toBeNull();
    const best = hidden(axes?.x as string, axes?.y as string);
    for (const [x, y] of [
      ['stage[2]', 'stage[1]'],
      ['tickets', 'stage[1]'],
      ['tickets', 'stage[2]'],
    ] as const) {
      expect(best).toBeLessThanOrEqual(hidden(x, y));
    }
  });

  test('a tie goes to two entries of one map', () => {
    const data = dataOf([
      { 'm[1]': '0', 'm[2]': '0', other: '0' },
      { 'm[1]': '1', 'm[2]': '1', other: '1' },
    ]);
    // `other` is listed last, so a pair with it comes later in source order.
    const axes = autoAxes(data);
    expect(new Set([axes?.x, axes?.y])).toEqual(new Set(['m[1]', 'm[2]']));
  });
});

describe('buildGrid', () => {
  const data = fromGraph(small);
  const grid = buildGrid(data, 'stage[1]', 'stage[2]');

  test('the axes name the columns and rows in order', () => {
    expect(grid.x).toBe('stage[1]');
    expect(grid.y).toBe('stage[2]');
    expect(grid.cols).toEqual(['Browsing', 'Checked']);
    expect(grid.rows).toEqual(['Browsing', 'Checked']);
  });

  test('each pair of values gets a cell, and states that agree share one', () => {
    expect(grid.cells).toHaveLength(4);
    const shared = grid.cells.find((cell) => cell.count === 2);
    expect(shared?.ids).toEqual(['1', '4']);
    expect(shared?.col).toBe(1);
    expect(shared?.row).toBe(0);
    expect(grid.shared).toBe(1);
  });

  test('the cell counts add up to the number of states', () => {
    expect(grid.cells.reduce((sum, cell) => sum + cell.count, 0)).toBe(data.states.length);
  });

  test('only the cell of an initial state is initial', () => {
    expect(grid.cells.filter((cell) => cell.initial).map((cell) => cell.ids)).toEqual([['0']]);
  });

  test('links join cells, and a step inside a cell and a self step make none', () => {
    expect(grid.links).toHaveLength(4);
    expect(grid.links.every((link) => link.from !== link.to)).toBe(true);
    const first = grid.links.find((link) => link.from.ids.includes('0') && link.to.ids.includes('1'));
    expect(first?.count).toBe(1);
    expect(first?.actions).toEqual(['check']);
  });

  test('steps count the steps that change the state, and inside counts those that stay in a cell', () => {
    expect(grid.steps).toBe(5);
    expect(grid.inside).toBe(1);
  });

  test('a step with a different action in the same link adds the action once', () => {
    const more: GridData = {
      ...data,
      edges: [
        { from: '0', to: '1', action: 'check' },
        { from: '0', to: '4', action: 'buy' },
        { from: '0', to: '1', action: 'check' },
      ],
    };
    const out = buildGrid(more, 'stage[1]', 'stage[2]');
    expect(out.links).toHaveLength(1);
    expect(out.links[0]?.count).toBe(3);
    expect(out.links[0]?.actions).toEqual(['check', 'buy']);
  });

  test('a link is marked back when the opposite link exists', () => {
    const two = buildGrid(
      dataOf(
        [
          { a: '0', b: '0' },
          { a: '1', b: '0' },
        ],
        [
          [0, 1],
          [1, 0],
        ],
      ),
      'a',
      'b',
    );
    expect(two.links.map((link) => link.back)).toEqual([true, true]);
    const one = buildGrid(
      dataOf(
        [
          { a: '0', b: '0' },
          { a: '1', b: '0' },
        ],
        [[0, 1]],
      ),
      'a',
      'b',
    );
    expect(one.links[0]?.back).toBe(false);
  });

  test('a link that passes over a cell it does not stop at is blocked', () => {
    const rows: Flat[] = [
      { a: '0', b: '0' },
      { a: '1', b: '0' },
      { a: '2', b: '0' },
      { a: '0', b: '1' },
    ];
    const blocked = buildGrid(dataOf(rows, [[0, 2]]), 'a', 'b');
    expect(blocked.links[0]?.span).toBe(2);
    expect(blocked.links[0]?.blocked).toBe(true);
    const clear = buildGrid(
      dataOf(
        rows.filter((_, i) => i !== 1),
        [[0, 1]],
      ),
      'a',
      'b',
    );
    expect(clear.links[0]?.blocked).toBe(false);
  });

  test('numbers are ordered by value', () => {
    const out = buildGrid(
      dataOf([
        { a: '10', b: '1' },
        { a: '9', b: '1' },
        { a: '2', b: '0' },
      ]),
      'a',
      'b',
    );
    expect(out.cols).toEqual(['2', '9', '10']);
    expect(out.rows).toEqual(['0', '1']);
  });

  test('false comes before true', () => {
    const out = buildGrid(
      dataOf([
        { a: 'true', b: '0' },
        { a: 'false', b: '1' },
      ]),
      'a',
      'b',
    );
    expect(out.cols).toEqual(['false', 'true']);
  });

  test('two entries of one map share the order of their values', () => {
    const out = buildGrid(
      dataOf(
        [
          { 'm[1]': 'Idle', 'm[2]': 'Idle' },
          { 'm[1]': 'Busy', 'm[2]': 'Idle' },
          { 'm[1]': 'Idle', 'm[2]': 'Done' },
        ],
        [
          [0, 1],
          [0, 2],
        ],
      ),
      'm[1]',
      'm[2]',
    );
    expect(out.rows).toBe(out.cols);
    expect([...out.cols].sort()).toEqual(['Busy', 'Done', 'Idle']);
  });

  test('cellOf gives the key of the cell of a state', () => {
    const state = data.states[1];
    expect(grid.cellOf(state?.flat as Flat)).toBe(
      grid.cells.find((cell) => cell.ids.includes('1'))?.key as string,
    );
  });

  test('an edge that names a state not in the data is skipped', () => {
    const out = buildGrid(
      { ...data, edges: [{ from: '0', to: '99', action: null }] },
      'stage[1]',
      'stage[2]',
    );
    expect(out.steps).toBe(0);
    expect(out.links).toHaveLength(0);
  });
});

/** Legacy fixture graph shape before the columnar `(variables, paths, values)` wire format. */
type OldGraph = {
  states: { id: number; values: Record<string, Value>; initial: boolean }[];
  edges: { from: number; to: number; action: string; line: number }[];
};

function isColumnGraph(raw: Graph | OldGraph): raw is Graph {
  return Array.isArray((raw as Graph).variables) && Array.isArray((raw as Graph).paths);
}

function toGraph(old: OldGraph): Graph {
  const variables: string[] = [];
  const paths: Graph['paths'] = [];
  const values: Value[][] = [];
  const cells = new Map<string, number>();
  const states: (number | null)[][] = old.states.map(() => []);
  const keyOf = (path: number, value: Value) => `${path}:${JSON.stringify(value)}`;
  const pathOf = new Map<string, number>();
  old.states.forEach((state, row) => {
    for (const [name, value] of Object.entries(state.values)) {
      let variable = variables.indexOf(name);
      if (variable < 0) variable = variables.push(name) - 1;
      const leaves: { steps: GraphStep[]; value: Value }[] = [];
      const walk = (v: Value, steps: GraphStep[]) => {
        if (v && typeof v === 'object' && 'map' in v) {
          for (const item of v.map) walk(item.value, [...steps, { key: item.key }]);
        } else leaves.push({ steps, value: v });
      };
      walk(value, []);
      for (const leaf of leaves) {
        const id = `${variable}/${JSON.stringify(leaf.steps)}`;
        let path = pathOf.get(id);
        if (path === undefined) {
          path = paths.push({ variable, steps: leaf.steps }) - 1;
          values.push([]);
          pathOf.set(id, path);
        }
        let cell = cells.get(keyOf(path, leaf.value));
        if (cell === undefined) {
          cell = (values[path] as Value[]).push(leaf.value) - 1;
          cells.set(keyOf(path, leaf.value), cell);
        }
        (states[row] as (number | null)[])[path] = cell;
      }
    }
  });
  const width = paths.length;
  const actions: Graph['actions'] = [];
  const edges: number[] = [];
  for (const edge of old.edges) {
    let index = actions.findIndex((item) => item.action === edge.action);
    if (index < 0) index = actions.push({ action: edge.action, line: edge.line }) - 1;
    edges.push(edge.from, edge.to, index);
  }
  return {
    variables,
    paths,
    values,
    states: states.map((row) => Array.from({ length: width }, (_, i) => row[i] ?? null)),
    initial: old.states.filter((state) => state.initial).map((state) => state.id),
    actions,
    edges,
  };
}

function normalizeFixtureGraph(raw: Graph | OldGraph): {
  graph: Graph;
  edgeCount: number;
  legacyStates?: OldGraph['states'];
} {
  if (isColumnGraph(raw)) {
    return { graph: raw, edgeCount: Math.floor(raw.edges.length / 3) };
  }
  return { graph: toGraph(raw), edgeCount: raw.edges.length, legacyStates: raw.states };
}

describe('a real report', () => {
  for (const name of ['tickets', 'tickets_fixed', 'diehard', 'multi', 'two_phase']) {
    test(`${name}: the grid has one cell count for each state`, async () => {
      const report = (await Bun.file(`${import.meta.dir}/../fixtures/${name}.check.json`).json()) as {
        graph: Graph | OldGraph;
      };
      const { graph, edgeCount } = normalizeFixtureGraph(report.graph);
      const data = fromGraph(graph);
      expect(data.states).toHaveLength(graph.states.length);
      expect(data.edges).toHaveLength(edgeCount);
      const axes = autoAxes(data);
      expect(axes).not.toBeNull();
      const grid = buildGrid(data, axes?.x as string, axes?.y as string);
      expect(grid.cells.reduce((sum, cell) => sum + cell.count, 0)).toBe(data.states.length);
      expect(grid.shared).toBe(data.states.length - grid.cells.length);
      expect(grid.inside).toBeLessThanOrEqual(grid.steps);
    });
  }

  test('tickets: the flat values match the values of the report in both columnar and legacy graph shapes', async () => {
    const report = (await Bun.file(`${import.meta.dir}/../fixtures/tickets.check.json`).json()) as {
      graph: Graph | OldGraph;
    };
    const { graph, legacyStates } = normalizeFixtureGraph(report.graph);
    const data = fromGraph(graph);
    if (legacyStates) {
      legacyStates.forEach((state, i) => {
        const expected: Flat = {};
        for (const [name, value] of Object.entries(state.values)) flatten(value, name, expected);
        expect(data.states[i]?.flat).toEqual(expected);
      });
    } else {
      // Present server columnar form: every state row indexes directly into `graph.values[col]` for each `graph.paths[col]`.
      graph.states.forEach((row, i) => {
        const expected: Flat = {};
        row.forEach((valIdx, col) => {
          if (valIdx === null || valIdx === undefined) return;
          const p = graph.paths[col];
          if (!p) return;
          let key = graph.variables[p.variable] ?? '';
          for (const step of p.steps) {
            if ('key' in step) key += `[${String(step.key)}]`;
          }
          flatten(graph.values[col]?.[valIdx] ?? null, key, expected);
        });
        expect(data.states[i]?.flat).toEqual(expected);
      });
    }
  });

  test('columnar server graph form (variables, paths, values) builds the same DieHard grid counts', () => {
    const diehardColumnar: Graph = {
      variables: ['big', 'small'],
      paths: [
        { variable: 0, steps: [] },
        { variable: 1, steps: [] },
      ],
      values: [
        [0, 5, 3, 2, 1, 4],
        [0, 3, 1, 2],
      ],
      states: [
        [0, 0],
        [0, 1],
        [1, 0],
        [1, 1],
        [2, 0],
        [3, 1],
        [2, 1],
        [3, 0],
        [1, 2],
        [0, 3],
        [0, 2],
        [1, 3],
        [4, 0],
        [5, 1],
        [4, 1],
        [5, 0],
      ],
      initial: [0],
      actions: [
        { action: 'fill_small', line: 12 },
        { action: 'fill_big', line: 16 },
      ],
      edges: [0, 1, 0, 0, 2, 1, 1, 3, 1, 2, 3, 0],
    };
    const data = fromGraph(diehardColumnar);
    expect(data.states).toHaveLength(16);
    expect(data.edges).toHaveLength(4);
    expect(data.states[0]?.flat).toEqual({ big: '0', small: '0' });
    expect(data.states[13]?.flat).toEqual({ big: '4', small: '3' });
    const axes = autoAxes(data);
    expect(axes).not.toBeNull();
    const grid = buildGrid(data, axes?.x as string, axes?.y as string);
    expect(grid.cells.reduce((sum, cell) => sum + cell.count, 0)).toBe(16);
  });

  test('declared enum variant order is preserved on grid axes instead of shortest-step permutation', () => {
    // Edges from NoWrongTries -> LockedOut heavily weight putting them adjacent,
    // which shortest-step permutation would reorder. Declared enum order must win.
    const data = dataOf(
      [
        { session: 'SignedOut', wrong_tries: 'NoWrongTries' },
        { session: 'SignedOut', wrong_tries: 'OneWrongTry' },
        { session: 'SignedOut', wrong_tries: 'TwoWrongTries' },
        { session: 'SignedOut', wrong_tries: 'LockedOut' },
        { session: 'SignedIn', wrong_tries: 'NoWrongTries' },
      ],
      [
        [0, 3],
        [3, 0],
        [3, 0],
        [3, 0],
        [1, 2],
        [2, 3],
        [0, 1],
      ],
    );
    const grid = buildGrid(data, 'wrong_tries', 'session', {
      wrong_tries: ['NoWrongTries', 'OneWrongTry', 'TwoWrongTries', 'LockedOut'],
      session: ['SignedOut', 'Checking', 'SignedIn'],
    });
    expect(grid.cols).toEqual(['NoWrongTries', 'OneWrongTry', 'TwoWrongTries', 'LockedOut']);
    expect(grid.rows).toEqual(['SignedOut', 'SignedIn']);
  });
});
