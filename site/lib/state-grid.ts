import type { CheckGraph, GraphStep } from '@/lib/talia-wasm';

/* The state grid: any model's reachable states, placed on two axes. Every state is flattened to scalar values
   (`stage[2]`, `big`), two of them become the axes, and each state goes to the cell of its two values. States that
   differ only elsewhere share a cell, and a step that changes neither axis stays inside its cell. Those are counted,
   never hidden: see Grid.sharedStates and Grid.stepsInside. */

export type Flat = Record<string, string>;

const MAX_AXIS_VALUES = 8;

export function show(v: unknown): string {
  if (typeof v === 'boolean') return v ? 'True' : 'False';
  if (v && typeof v === 'object') {
    if ('map' in v) {
      const map = (v as { map: { key: unknown; value: unknown }[] }).map;
      return `{${map.map((e) => `${show(e.key)}: ${show(e.value)}`).join(', ')}}`;
    }
    if ('set' in v) return `{${(v as { set: unknown[] }).set.map(show).join(', ')}}`;
    if ('sequence' in v) return `[${(v as { sequence: unknown[] }).sequence.map(show).join(', ')}]`;
  }
  return String(v);
}

/** Writes `value` under `path`: a map opens into one entry per key, and anything else is one scalar. */
export function flatten(value: unknown, path: string, out: Flat) {
  if (value && typeof value === 'object' && 'map' in value) {
    for (const e of (value as { map: { key: unknown; value: unknown }[] }).map) {
      flatten(e.value, `${path}[${show(e.key)}]`, out);
    }
  } else {
    out[path] = show(value);
  }
}

export type GridState = { id: string; flat: Flat; initial: boolean };
export type GridEdge = { from: string; to: string; action: string };
export type FlatGraph = { states: GridState[]; edges: GridEdge[]; byId: Map<string, GridState> };

type Leaf = { steps: GraphStep[]; value: unknown };

const sameStep = (a: GraphStep, b: GraphStep) =>
  'key' in a
    ? 'key' in b && JSON.stringify(a.key) === JSON.stringify(b.key)
    : !('key' in b) && a.record === b.record && a.field === b.field;

/** The value that `leaves` make from step `depth` on, in path order. A step equal to the one before it goes into the
    same entry or field, and any other step adds one, so map entries and record fields keep their order. */
function rebuild(leaves: Leaf[], depth: number): unknown {
  const step = leaves[0].steps[depth];
  if (!step) return leaves[0].value;
  const groups: Leaf[][] = [];
  for (const leaf of leaves) {
    const last = groups[groups.length - 1];
    if (last && sameStep(last[0].steps[depth], leaf.steps[depth])) last.push(leaf);
    else groups.push([leaf]);
  }
  if ('key' in step) {
    return {
      map: groups.map((group) => ({
        key: (group[0].steps[depth] as { key: unknown }).key,
        value: rebuild(group, depth + 1),
      })),
    };
  }
  return {
    record: step.record,
    fields: Object.fromEntries(
      groups.map((group) => [(group[0].steps[depth] as { field: string }).field, rebuild(group, depth + 1)]),
    ),
  };
}

/** The grid's flat values from the report graph. A grid name is the variable, then `[key]` for each map key before
    the first record field, as `flatten` names a trace value. A record stays one value: it is made again from its field
    cells, once for each different set of cells. */
export function flatGraph(graph: CheckGraph): FlatGraph {
  const columns: { name: string; paths: number[]; depth: number }[] = [];
  graph.paths.forEach((path, index) => {
    let name = graph.variables[path.variable];
    let depth = 0;
    for (const step of path.steps) {
      if (!('key' in step)) break;
      name += `[${show(step.key)}]`;
      depth++;
    }
    const last = columns[columns.length - 1];
    if (last?.name === name) last.paths.push(index);
    else columns.push({ name, paths: [index], depth });
  });
  const texts = columns.map(() => new Map<string, string | null>());
  const textOf = (column: number, row: (number | null)[]): string | null => {
    const { paths, depth } = columns[column];
    const cells = paths.map((path) => row[path] ?? null);
    const key = cells.join(',');
    const known = texts[column].get(key);
    if (known !== undefined) return known;
    const leaves: Leaf[] = [];
    cells.forEach((cell, i) => {
      if (cell !== null) leaves.push({ steps: graph.paths[paths[i]].steps, value: graph.values[paths[i]][cell] });
    });
    const value = leaves.length ? rebuild(leaves, depth) : null;
    // An empty map is a leaf here; `flatten` gives it no value.
    const text = !leaves.length || (value && typeof value === 'object' && 'map' in value) ? null : show(value);
    texts[column].set(key, text);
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
      action: graph.actions[graph.edges[i + 2]]?.action ?? '',
    });
  }
  return { states, edges, byId: new Map(states.map((s) => [s.id, s])) };
}

const base = (path: string) => path.split('[')[0];

/** The values that can be an axis: more than one value and few enough to draw. */
export function axisCandidates(g: FlatGraph): string[] {
  const domains = new Map<string, Set<string>>();
  for (const s of g.states) {
    for (const [path, value] of Object.entries(s.flat)) {
      if (!domains.has(path)) domains.set(path, new Set());
      domains.get(path)?.add(value);
    }
  }
  return [...domains.entries()].filter(([, d]) => d.size >= 2 && d.size <= MAX_AXIS_VALUES).map(([path]) => path);
}

/** How much a pair of axes hides: states sharing a cell, plus steps that stay inside a cell. */
function hidden(g: FlatGraph, x: string, y: string) {
  const cell = (s: GridState) => `${s.flat[y]}|${s.flat[x]}`;
  const shared = g.states.length - new Set(g.states.map(cell)).size;
  let inside = 0;
  for (const e of g.edges) {
    const from = g.byId.get(e.from);
    const to = g.byId.get(e.to);
    if (from && to && from !== to && cell(from) === cell(to)) inside++;
  }
  return shared + inside;
}

/** The pair that hides least. A tie goes to two entries of one map, such as two buyers, and then to source order. */
export function chooseAxes(g: FlatGraph): { x: string; y: string } | null {
  const paths = axisCandidates(g);
  let best: { x: string; y: string; cost: number; sibling: boolean } | null = null;
  for (let i = 0; i < paths.length; i++) {
    for (let j = i + 1; j < paths.length; j++) {
      const cost = hidden(g, paths[j], paths[i]);
      const sibling = base(paths[i]) === base(paths[j]);
      if (!best || cost < best.cost || (cost === best.cost && sibling && !best.sibling)) {
        best = { y: paths[i], x: paths[j], cost, sibling };
      }
    }
  }
  return best && { x: best.x, y: best.y };
}

function permutations<T>(items: T[]): T[][] {
  if (items.length <= 1) return [items];
  return items.flatMap((item, i) =>
    permutations([...items.slice(0, i), ...items.slice(i + 1)]).map((rest) => [item, ...rest]),
  );
}

/** The order of one axis, which also serves its sibling: numbers in order, False before True, and otherwise the order
    that makes steps shortest. A tie goes to the initial value coming first. */
function axisOrder(g: FlatGraph, paths: string[]): string[] {
  const values = [...new Set(g.states.flatMap((s) => paths.map((p) => s.flat[p]).filter((v) => v !== undefined)))];
  if (values.every((v) => v !== '' && !Number.isNaN(Number(v)))) return values.sort((a, b) => Number(a) - Number(b));
  if (values.every((v) => v === 'True' || v === 'False')) return values.sort();
  const moves: [string, string][] = [];
  for (const e of g.edges) {
    const from = g.byId.get(e.from);
    const to = g.byId.get(e.to);
    if (!from || !to) continue;
    for (const p of paths) if (from.flat[p] !== to.flat[p]) moves.push([from.flat[p], to.flat[p]]);
  }
  const start = g.states.find((s) => s.initial)?.flat[paths[0]];
  let best = values;
  let bestCost = Number.POSITIVE_INFINITY;
  let bestStart = Number.POSITIVE_INFINITY;
  for (const order of permutations(values)) {
    const at = new Map(order.map((v, i) => [v, i]));
    const cost = moves.reduce((sum, [a, b]) => sum + Math.abs((at.get(a) ?? 0) - (at.get(b) ?? 0)), 0);
    const first = start === undefined ? 0 : (at.get(start) ?? 0);
    if (cost < bestCost || (cost === bestCost && first < bestStart)) {
      best = order;
      bestCost = cost;
      bestStart = first;
    }
  }
  return best;
}

export type Cell = { key: string; col: number; row: number; states: GridState[]; initial: boolean };
export type Link = { from: Cell; to: Cell; actions: string[]; count: number; back: boolean; blocked: boolean };
export type Grid = {
  x: string;
  y: string;
  cols: string[];
  rows: string[];
  cells: Cell[];
  links: Link[];
  sharedStates: number;
  stepsInside: number;
  cellOf: (flat: Flat) => string;
};

export function buildGrid(g: FlatGraph, x: string, y: string): Grid {
  const sibling = base(x) === base(y);
  const cols = axisOrder(g, sibling ? [x, y] : [x]);
  const rows = sibling ? cols : axisOrder(g, [y]);
  const cellOf = (flat: Flat) => `${flat[y]}|${flat[x]}`;
  const cells = new Map<string, Cell>();
  const cellByState = new Map<string, Cell>();
  for (const s of g.states) {
    const key = cellOf(s.flat);
    let cell = cells.get(key);
    if (!cell) {
      cell = { key, col: cols.indexOf(s.flat[x]), row: rows.indexOf(s.flat[y]), states: [], initial: false };
      cells.set(key, cell);
    }
    cell.states.push(s);
    cell.initial ||= s.initial;
    cellByState.set(s.id, cell);
  }
  const links = new Map<string, Link>();
  let stepsInside = 0;
  for (const e of g.edges) {
    const from = cellByState.get(e.from);
    const to = cellByState.get(e.to);
    if (!from || !to) continue;
    if (from === to) {
      // A step back to the same state changes nothing, so the grid hides nothing by leaving it out.
      if (e.from !== e.to) stepsInside++;
      continue;
    }
    const key = `${from.key}>${to.key}`;
    const link = links.get(key) ?? { from, to, actions: [], count: 0, back: false, blocked: false };
    link.count++;
    if (!link.actions.includes(e.action)) link.actions.push(e.action);
    links.set(key, link);
  }
  const occupied = new Set([...cells.values()].map((c) => `${c.row},${c.col}`));
  for (const link of links.values()) {
    link.back = links.has(`${link.to.key}>${link.from.key}`);
    // A straight line would run through a cell it does not stop at.
    const steps = Math.max(Math.abs(link.to.col - link.from.col), Math.abs(link.to.row - link.from.row));
    for (let i = 1; i < steps; i++) {
      const col = link.from.col + ((link.to.col - link.from.col) * i) / steps;
      const row = link.from.row + ((link.to.row - link.from.row) * i) / steps;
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
    sharedStates: g.states.length - cells.size,
    stepsInside,
    cellOf,
  };
}

export type TraceChange = { path: string; before: unknown; after: unknown };
export type TraceInput = {
  steps: { action: { name: string; arguments?: { value: unknown }[] }; changes: TraceChange[] }[];
};

/** The flat state after each trace step, for placing the trace on the grid. */
export function traceStates(trace: TraceInput): Flat[] {
  const out: Flat[] = [];
  let current: Flat = {};
  for (const step of trace.steps) {
    current = { ...current };
    for (const c of step.changes) flatten(c.after, c.path, current);
    out.push(current);
  }
  return out;
}

/** A large model has no graph, only its trace. The trace becomes a small graph of its own, so the axes and their order
    come from the same rules, over the values the trace visits and nothing else. */
export function traceGraph(trace: TraceInput): FlatGraph {
  const flats = traceStates(trace);
  const states = flats.map((flat, i) => ({ id: String(i), flat, initial: i === 0 }));
  return {
    states,
    edges: states.slice(1).map((s, i) => ({ from: String(i), to: s.id, action: trace.steps[i + 1].action.name })),
    byId: new Map(states.map((s) => [s.id, s])),
  };
}
