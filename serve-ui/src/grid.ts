import { formatValue } from './format';
import type { Graph, GraphStep, Model, Value } from './types';

/* The state grid: any model's reachable states, placed on two axes. Every state is flattened to scalar values
   (`stage[2]`, `big`), two of them become the axes, and each state goes to the cell of its two values. States that
   differ only elsewhere share a cell, and a step that changes neither axis stays inside its cell. The right panel says
   how many steps do. */

export const GRID = { cell: 64, left: 92, top: 56, r: 9, maxValues: 8 };

export type Flat = Record<string, string>;
export type GridState = { id: string; flat: Flat; initial: boolean };
export type GridEdge = { from: string; to: string; action: string | null };
export type GridData = { states: GridState[]; edges: GridEdge[]; byId: Map<string, GridState> };
export type Axes = { x: string; y: string };
export type Cell = {
  key: string;
  col: number;
  row: number;
  count: number;
  ids: string[];
  initial: boolean;
};
export type Link = {
  key: string;
  from: Cell;
  to: Cell;
  count: number;
  actions: string[];
  back: boolean;
  blocked: boolean;
  span: number;
};
export type Grid = {
  x: string;
  y: string;
  cols: string[];
  rows: string[];
  cells: Cell[];
  links: Link[];
  shared: number;
  /** Steps that change the state, and how many of them stay inside a cell. */
  steps: number;
  inside: number;
  cellOf: (flat: Flat) => string;
};

/** Writes `value` under `path`: a map opens into one entry per key, and anything else is one scalar. */
export function flatten(value: Value, path: string, out: Flat): void {
  if (value && typeof value === 'object' && 'map' in value) {
    for (const item of value.map) flatten(item.value, `${path}[${formatValue(item.key)}]`, out);
  } else {
    out[path] = formatValue(value);
  }
}

type Leaf = { steps: GraphStep[]; value: Value };

const sameStep = (a: GraphStep, b: GraphStep) =>
  'key' in a
    ? 'key' in b && JSON.stringify(a.key) === JSON.stringify(b.key)
    : !('key' in b) && a.record === b.record && a.field === b.field;

/** The value that `leaves` make from step `depth` on, in path order. A step equal to the one before it goes into the
    same entry or field, and any other step adds one, so map entries and record fields keep their order. */
function rebuild(leaves: Leaf[], depth: number): Value {
  const first = leaves[0] as Leaf;
  const step = first.steps[depth];
  if (!step) return first.value;
  const groups: Leaf[][] = [];
  for (const leaf of leaves) {
    const last = groups[groups.length - 1];
    if (last && sameStep((last[0] as Leaf).steps[depth] as GraphStep, leaf.steps[depth] as GraphStep))
      last.push(leaf);
    else groups.push([leaf]);
  }
  const stepOf = (group: Leaf[]) => (group[0] as Leaf).steps[depth] as GraphStep;
  if ('key' in step) {
    return {
      map: groups.map((group) => ({
        key: (stepOf(group) as { key: Value }).key,
        value: rebuild(group, depth + 1),
      })),
    };
  }
  return {
    record: step.record,
    fields: Object.fromEntries(
      groups.map((group) => [(stepOf(group) as { field: string }).field, rebuild(group, depth + 1)]),
    ),
  };
}

/** The grid's flat values from the report graph. A grid name is the variable, then `[key]` for each map key before
    the first record field, as `flatten` names a trace value. A record stays one value: it is made again from its field
    cells, once for each different set of cells. */
export function fromGraph(graph: Graph): GridData {
  const columns: { name: string; paths: number[]; depth: number[] }[] = [];
  graph.paths.forEach((path, index) => {
    let name = graph.variables[path.variable] as string;
    let depth = 0;
    for (const step of path.steps) {
      if (!('key' in step)) break;
      name += `[${formatValue(step.key)}]`;
      depth++;
    }
    const last = columns[columns.length - 1];
    if (last?.name === name) {
      last.paths.push(index);
      last.depth.push(depth);
    } else {
      columns.push({ name, paths: [index], depth: [depth] });
    }
  });
  const texts = columns.map(() => new Map<string, string | null>());
  const textOf = (column: number, row: (number | null)[]): string | null => {
    const { paths, depth } = columns[column] as (typeof columns)[number];
    const cells = paths.map((path) => row[path] ?? null);
    const key = cells.join(',');
    const known = texts[column]?.get(key);
    if (known !== undefined) return known;
    const leaves: Leaf[] = [];
    cells.forEach((cell, i) => {
      if (cell === null) return;
      const path = graph.paths[paths[i] as number] as Graph['paths'][number];
      leaves.push({ steps: path.steps, value: graph.values[paths[i] as number]?.[cell] as Value });
    });
    const first = leaves[0];
    const value = first ? rebuild(leaves, depth[0] as number) : null;
    // An empty map is a leaf here; `flatten` gives it no value.
    const text = !first || (value && typeof value === 'object' && 'map' in value) ? null : formatValue(value);
    texts[column]?.set(key, text);
    return text;
  };
  const initial = new Set(graph.initial);
  const states = graph.states.map((row, id) => {
    const flat: Flat = {};
    columns.forEach((column, i) => {
      const text = textOf(i, row);
      if (text !== null) flat[column.name] = text;
    });
    return { id: String(id), flat, initial: initial.has(id) };
  });
  const edges: GridEdge[] = [];
  for (let i = 0; i + 2 < graph.edges.length; i += 3) {
    edges.push({
      from: String(graph.edges[i]),
      to: String(graph.edges[i + 1]),
      action: graph.actions[graph.edges[i + 2] as number]?.action ?? null,
    });
  }
  return { states, edges, byId: new Map(states.map((item) => [item.id, item])) };
}

export const base = (path: string): string => path.split('[')[0] as string;

/** True when a grid shows one key of a map and a step belongs to a different key of that map: it names or moves that
    key, and it does not name or move a key on the grid. On a `stage[2]` grid, `check(1)` is not the step of key 2, also
    when it changes the other axis, and also when it does not change `stage` at all. */
export function byAnother(axes: Axes, before: Flat, after: Flat, args: string[]): boolean {
  const keyed = [axes.x, axes.y].filter((key) => key !== base(key));
  const named = (key: string) => args.includes(key.slice(base(key).length + 1, -1));
  if (keyed.some((key) => before[key] !== after[key] || named(key))) return false;
  return Object.keys(after).some(
    (other) =>
      (before[other] !== after[other] || named(other)) &&
      other !== base(other) &&
      keyed.some((key) => base(key) === base(other)),
  );
}

const candidatesOf = new WeakMap<GridData, string[]>();

/** The values that can be an axis: more than one value and few enough to draw. */
export function candidates(data: GridData): string[] {
  const known = candidatesOf.get(data);
  if (known) return known;
  const domains = new Map<string, Set<string>>();
  for (const item of data.states) {
    for (const [path, value] of Object.entries(item.flat)) {
      let domain = domains.get(path);
      if (!domain) {
        domain = new Set();
        domains.set(path, domain);
      }
      domain.add(value);
    }
  }
  const paths = [...domains]
    .filter(([, domain]) => domain.size >= 2 && domain.size <= GRID.maxValues)
    .map(([path]) => path);
  candidatesOf.set(data, paths);
  return paths;
}

/** Choosing axes compares every pair, so a large model decides on the first paths and on an even sample of the rest.
    Every path stays in the axis menus. */
const AXIS_CHOICE = { paths: 24, states: 2000, edges: 4000 };

function evenly<T>(items: T[], most: number): T[] {
  if (items.length <= most) return items;
  return Array.from({ length: most }, (_, i) => items[Math.floor((i * items.length) / most)] as T);
}

/** How much a pair of axes hides: states sharing a cell, plus steps that stay inside a cell. */
function hiddenBy(
  states: GridState[],
  edges: GridEdge[],
  byId: GridData['byId'],
  x: string,
  y: string,
): number {
  const cell = (item: GridState) => `${item.flat[y]}|${item.flat[x]}`;
  let hidden = states.length - new Set(states.map(cell)).size;
  for (const edge of edges) {
    const from = byId.get(edge.from);
    const to = byId.get(edge.to);
    if (from && to && from !== to && cell(from) === cell(to)) hidden++;
  }
  return hidden;
}

/** The pair that hides least. A tie goes to two entries of one map, such as two buyers, and then to source order. */
export function autoAxes(data: GridData): Axes | null {
  const paths = candidates(data).slice(0, AXIS_CHOICE.paths);
  const states = evenly(data.states, AXIS_CHOICE.states);
  const edges = evenly(data.edges, AXIS_CHOICE.edges);
  let best: (Axes & { cost: number; sibling: boolean }) | null = null;
  paths.forEach((y, i) => {
    for (const x of paths.slice(i + 1)) {
      const cost = hiddenBy(states, edges, data.byId, x, y);
      const sibling = base(x) === base(y);
      if (!best || cost < best.cost || (cost === best.cost && sibling && !best.sibling)) {
        best = { x, y, cost, sibling };
      }
    }
  });
  return best;
}

export type RankedAxes = Axes & { hidden: number };
const rankedOf = new WeakMap<GridData, { pairs: RankedAxes[]; sampled: boolean }>();

/** Every pair of the first axes, least hidden first, scored as `autoAxes` scores them. `sampled` says the score
    counted a sample of a large graph. */
export function rankAxes(data: GridData): { pairs: RankedAxes[]; sampled: boolean } {
  const known = rankedOf.get(data);
  if (known) return known;
  const paths = candidates(data).slice(0, AXIS_CHOICE.paths);
  const states = evenly(data.states, AXIS_CHOICE.states);
  const edges = evenly(data.edges, AXIS_CHOICE.edges);
  const pairs = paths.flatMap((y, i) =>
    paths.slice(i + 1).map((x) => ({ x, y, hidden: hiddenBy(states, edges, data.byId, x, y) })),
  );
  pairs.sort((a, b) => a.hidden - b.hidden);
  const ranked = { pairs, sampled: states.length < data.states.length || edges.length < data.edges.length };
  rankedOf.set(data, ranked);
  return ranked;
}

function permutations<T>(items: T[]): T[][] {
  if (items.length < 2) return [items];
  return items.flatMap((item, i) =>
    permutations([...items.slice(0, i), ...items.slice(i + 1)]).map((rest) => [item, ...rest]),
  );
}

/** Declared variant order for every enum machine in the model, keyed by state variable name. */
export function enumOrdersOf(model: Model | null): Record<string, string[]> {
  if (!model) return {};
  const orders: Record<string, string[]> = {};
  for (const machine of model.machines) {
    if ((machine.kind ?? 'enum') !== 'enum') continue;
    const names = machine.nodes.map((node) => node.name);
    if (names.length) orders[machine.state] = names;
  }
  return orders;
}

/** The order of one axis, which also serves its sibling: declared enum order when available, numbers in order,
    false before true, and otherwise the order that makes steps shortest. A tie goes to the initial value coming first. */
function axisOrder(data: GridData, paths: string[], declared?: string[]): string[] {
  const values = [
    ...new Set(
      data.states.flatMap((item) =>
        paths.map((path) => item.flat[path]).filter((value): value is string => value !== undefined),
      ),
    ),
  ];
  if (declared?.length && values.length && values.every((value) => declared.includes(value))) {
    const present = new Set(values);
    return declared.filter((value) => present.has(value));
  }
  if (values.every((value) => value !== '' && !Number.isNaN(Number(value)))) {
    return values.sort((a, b) => Number(a) - Number(b));
  }
  if (values.every((value) => value === 'true' || value === 'false')) return values.sort();
  const moves = new Map<string, number>();
  for (const edge of data.edges) {
    const from = data.byId.get(edge.from);
    const to = data.byId.get(edge.to);
    if (!from || !to) continue;
    for (const path of paths) {
      if (from.flat[path] !== to.flat[path]) {
        const key = JSON.stringify([from.flat[path], to.flat[path]]);
        moves.set(key, (moves.get(key) || 0) + 1);
      }
    }
  }
  const pairs = [...moves].map(([key, times]) => {
    const [a, b] = JSON.parse(key) as [string, string];
    return { a, b, times };
  });
  const start = data.states.find((item) => item.initial)?.flat[paths[0] as string];
  let best = values;
  let bestCost = Number.POSITIVE_INFINITY;
  let bestStart = Number.POSITIVE_INFINITY;
  for (const order of permutations(values)) {
    const at = new Map(order.map((value, i) => [value, i]));
    const cost = pairs.reduce(
      (sum, { a, b, times }) => sum + Math.abs((at.get(a) as number) - (at.get(b) as number)) * times,
      0,
    );
    const first = (start !== undefined && at.get(start)) || 0;
    if (cost < bestCost || (cost === bestCost && first < bestStart)) {
      best = order;
      bestCost = cost;
      bestStart = first;
    }
  }
  return best;
}

export function buildGrid(data: GridData, x: string, y: string, enumOrders?: Record<string, string[]>): Grid {
  const sibling = base(x) === base(y);
  const cols = axisOrder(data, sibling ? [x, y] : [x], enumOrders?.[base(x)]);
  const rows = sibling ? cols : axisOrder(data, [y], enumOrders?.[base(y)]);
  const cellOf = (flat: Flat) => `${flat[y]}|${flat[x]}`;
  const cells = new Map<string, Cell>();
  const byState = new Map<string, Cell>();
  for (const item of data.states) {
    const key = cellOf(item.flat);
    let cell = cells.get(key);
    if (!cell) {
      cell = {
        key,
        col: cols.indexOf(item.flat[x] as string),
        row: rows.indexOf(item.flat[y] as string),
        count: 0,
        ids: [],
        initial: false,
      };
      cells.set(key, cell);
    }
    cell.count++;
    cell.ids.push(item.id);
    cell.initial = cell.initial || item.initial;
    byState.set(item.id, cell);
  }
  const links = new Map<string, Link>();
  let steps = 0;
  let inside = 0;
  for (const edge of data.edges) {
    const from = byState.get(edge.from);
    const to = byState.get(edge.to);
    if (!from || !to) continue;
    if (edge.from !== edge.to) steps++;
    if (from === to) {
      // A step back to the same state changes nothing, so the grid hides nothing by leaving it out.
      if (edge.from !== edge.to) inside++;
      continue;
    }
    const key = `${from.key}>${to.key}`;
    let link = links.get(key);
    if (!link) {
      link = { key, from, to, count: 0, actions: [], back: false, blocked: false, span: 0 };
      links.set(key, link);
    }
    link.count++;
    if (edge.action && !link.actions.includes(edge.action)) link.actions.push(edge.action);
  }
  const occupied = new Set([...cells.values()].map((cell) => `${cell.row},${cell.col}`));
  for (const link of links.values()) {
    link.back = links.has(`${link.to.key}>${link.from.key}`);
    const span = Math.max(Math.abs(link.to.col - link.from.col), Math.abs(link.to.row - link.from.row));
    link.span = span;
    // A straight line would run through a cell it does not stop at.
    for (let i = 1; i < span; i++) {
      const row = link.from.row + ((link.to.row - link.from.row) * i) / span;
      const col = link.from.col + ((link.to.col - link.from.col) * i) / span;
      if (occupied.has(`${row},${col}`)) link.blocked = true;
    }
  }
  return {
    x,
    y,
    cols,
    rows,
    cells: [...cells.values()],
    links: [...links.values()],
    shared: data.states.length - cells.size,
    steps,
    inside,
    cellOf,
  };
}
