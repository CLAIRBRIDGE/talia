import { formatValue } from './format';
import { overviewVariables } from './overview';
import type { Graph, Model, Report, Value } from './types';

/** One row per starting state. Only single-writer columns are read from terminal states. */
export type DecisionTable = { actions: string[]; columns: string[]; values: Value[][]; rows: number[][] };

/** Find a scalar control variable that advances through the actions in a fixed order. */
export function pipeline(model: Model | null) {
  if (!model || model.actions.length < 2) return;
  for (const machine of model.machines) {
    if (machine.map || machine.nodes.filter((n) => n.initial).length !== 1) continue;
    let node = machine.nodes.find((n) => n.initial)?.name;
    const steps = [];
    const edges = machine.edges.filter((e) => !e.preserves);
    if (edges.length !== model.actions.length) continue;
    const visited = new Set<string>();
    while (node && !visited.has(node)) {
      const next = edges.filter((e) => e.from === node);
      if (next.length !== 1 || next[0].to.kind !== 'state') break;
      const action = model.actions.find((a) => a.name === next[0].action);
      if (!action) break;
      visited.add(node);
      node = next[0].to.name;
      steps.push(action);
    }
    if (
      node &&
      !visited.has(node) &&
      new Set(steps).size === edges.length &&
      overviewVariables(model).inputs.length
    )
      return { control: machine.state, steps };
  }
}

/** A branching, cyclic or incomplete graph cannot be represented by one outcome per input. */
export function projectGraph(graph: Graph): DecisionTable | undefined {
  if (
    new Set(graph.initial).size !== graph.initial.length ||
    !graph.initial.length ||
    !graph.edges.length ||
    graph.edges.length % 3
  )
    return;
  const next = new Map<number, { to: number; action: string }>();
  for (let i = 0; i < graph.edges.length; i += 3) {
    const from = graph.edges[i],
      to = graph.edges[i + 1],
      action = graph.actions[graph.edges[i + 2]]?.action;
    if (next.has(from) || !action || !graph.states[from] || !graph.states[to]) return;
    next.set(from, { to, action });
  }
  const scalar = graph.paths.flatMap((p, i) => (p.steps.length ? [] : [i]));
  const rows: number[][] = [];
  const actions: string[] = [];
  const reached = new Set<number>();
  for (const start of graph.initial) {
    let at = start,
      depth = 0;
    while (next.has(at)) {
      reached.add(at);
      const step = next.get(at);
      if (!step || depth >= graph.actions.length) return;
      if (!rows.length) actions.push(step.action);
      if (actions[depth++] !== step.action) return;
      at = step.to;
    }
    reached.add(at);
    if (depth !== actions.length || !graph.states[at]) return;
    rows.push(scalar.map((i) => graph.states[at][i] ?? -1));
  }
  if (reached.size !== graph.states.length || !actions.length) return;
  return {
    actions,
    columns: scalar.map((i) => graph.variables[graph.paths[i].variable]),
    values: scalar.map((i) => graph.values[i]),
    rows,
  };
}

export type Dimension = { name: string; labels: string[]; codes: number[]; fields: string[] };
export type Stage = { action: string; dimensions: Dimension[] };
export type Decision = { stages: Stage[]; inputs: Dimension[]; total: number };

function dimension(name: string, fields: string[], items: string[]): Dimension {
  const labels = [...new Set(items)];
  const index = new Map(labels.map((v, i) => [v, i]));
  return { name, fields, labels, codes: items.map((item) => index.get(item) ?? -1) };
}

/** Group related switches by the model's own naming and downstream reads. */
export function decisions(model: Model, table: DecisionTable): Decision | undefined {
  const pipe = pipeline(model);
  if (
    !pipe ||
    !Array.isArray(table.rows) ||
    !Array.isArray(table.actions) ||
    !Array.isArray(table.columns) ||
    !Array.isArray(table.values) ||
    !table.rows.every(Array.isArray) ||
    !table.rows.length ||
    pipe.steps.length !== table.actions.length ||
    pipe.steps.some((s, i) => s.name !== table.actions[i])
  )
    return;
  const fields = new Map<string, Dimension>();
  const flags = new Set<string>();
  for (const { name } of model.state ?? []) {
    const i = table.columns.indexOf(name);
    if (i < 0 || name === pipe.control || pipe.steps.filter((a) => a.writes.includes(name)).length > 1)
      continue;
    const domain = table.values[i];
    if (
      !Array.isArray(domain) ||
      domain.length > 64 ||
      table.rows.some((row) => domain[row[i]] === undefined)
    )
      continue;
    if (domain.every((v) => typeof v === 'boolean')) flags.add(name);
    fields.set(
      name,
      dimension(
        name,
        [name],
        table.rows.map((row) => formatValue(domain[row[i]])),
      ),
    );
  }
  const inputs = [...fields.values()].filter(
    (f) => f.labels.length > 1 && !pipe.steps.some((a) => a.writes.includes(f.name)),
  );
  const primary =
    inputs.find((f) => !flags.has(f.name) && f.labels.length <= 6) ??
    inputs.find((f) => f.labels.length <= 6);
  if (!primary) return;
  const stages: Stage[] = [{ action: 'init', dimensions: [primary] }];
  for (const [i, action] of pipe.steps.entries()) {
    const outputs = [...fields.values()].filter((f) => action.writes.includes(f.name));
    const reads = new Set(pipe.steps.slice(i + 1).flatMap((a) => a.reads));
    const feed = outputs.filter((f) => !reads.size || reads.has(f.name));
    const candidates = feed.length ? feed : outputs;
    const groups = new Map<string, Dimension[]>();
    for (const f of candidates) {
      if (!flags.has(f.name) || !f.name.includes('_')) continue;
      const key = f.name.split('_')[0];
      const group = groups.get(key) ?? [];
      group.push(f);
      groups.set(key, group);
    }
    const dimensions: Dimension[] = [];
    const group = [...groups.entries()].sort((a, b) => b[1].length - a[1].length)[0];
    if (group && group[1].length >= 3) {
      const [prefix, members] = group;
      const names = members.map((f) => f.name);
      const sets = table.rows.map(
        (_, r) =>
          members
            .filter((f) => f.labels[f.codes[r]] === 'true')
            .map((f) => f.name.slice(prefix.length + 1))
            .join(' + ') || 'None',
      );
      const bundles = dimension(prefix, names, sets);
      if (bundles.labels.length <= 10) dimensions.push(bundles);
    }
    if (!dimensions.length) {
      const main = candidates.find((f) => !flags.has(f.name) && f.labels.length > 1 && f.labels.length <= 7);
      if (main) dimensions.push(main);
      // Prefer a predicate whose outcomes narrow when an initial choice is made.
      const split = candidates.find(
        (f) =>
          flags.has(f.name) &&
          f.labels.length === 2 &&
          primary.labels.some((_, n) => {
            let first = -1;
            for (let row = 0; row < primary.codes.length; row++)
              if (primary.codes[row] === n) {
                if (first !== -1 && first !== f.codes[row]) return false;
                first = f.codes[row];
              }
            return true;
          }),
      );
      if (split) dimensions.push(split);
    }
    const fallback = candidates.find((f) => f.labels.length > 1 && f.labels.length <= 7) ?? candidates[0];
    if (!dimensions.length && fallback && fallback.labels.length <= 7) dimensions.push(fallback);
    if (!dimensions.length) return;
    stages.push({ action: action.name, dimensions });
  }
  return { stages, inputs, total: table.rows.length };
}

const cache = new WeakMap<Report, Decision | null>();
export function decisionFor(model: Model | null, report: Report | null) {
  if (
    !model ||
    !report ||
    report.stopped ||
    report.jobs.some((j) => j.incomplete || j.actual === 'Timeout' || j.actual === 'ToolError') ||
    new Set(report.jobs.filter((j) => j.reason !== 'not selected').map((j) => j.scenario)).size > 1 ||
    (!report.decision_flow && !report.graph)
  )
    return;
  if (!cache.has(report)) {
    const table =
      report.decision_flow ?? (report.graph && pipeline(model) ? projectGraph(report.graph) : undefined);
    cache.set(report, table ? (decisions(model, table) ?? null) : null);
  }
  return cache.get(report) ?? undefined;
}

export function matchingRows(data: Decision, pins: ReadonlyMap<Dimension, number>) {
  const matches = [];
  outer: for (let i = 0; i < data.total; i++) {
    for (const [field, value] of pins) if (field.codes[i] !== value) continue outer;
    matches.push(i);
  }
  return matches;
}

export type Pins = ReadonlyMap<Dimension, number>;

function choices(data: Decision) {
  return [...new Set([...data.inputs, ...data.stages.flatMap((s) => s.dimensions)])];
}

export function filtersFor(data: Decision, filters: Record<string, string>) {
  const pins = new Map<Dimension, number>();
  const fields = choices(data);
  for (const [name, value] of Object.entries(filters)) {
    const matches = fields.filter((f) => f.name === name);
    if (matches.length !== 1) return 'Unknown or ambiguous decision field ' + name;
    const code = matches[0].labels.indexOf(value);
    if (code < 0) return 'Unknown value for ' + name + '. Choose from ' + matches[0].labels.join(', ');
    pins.set(matches[0], code);
  }
  return pins;
}

export function decisionSummary(data: Decision, pins: Pins) {
  const rows = matchingRows(data, pins);
  return {
    total: data.total,
    matching: rows.length,
    filters: Object.fromEntries([...pins].map(([f, n]) => [f.name, f.labels[n]])),
    fields: choices(data).map((f) => {
      const counts = f.labels.map(() => 0);
      for (const row of rows) counts[f.codes[row]]++;
      return {
        name: f.name,
        stage: data.stages.find((s) => s.dimensions.includes(f))?.action ?? 'init',
        labels: Object.fromEntries(f.labels.map((label, i) => [label, counts[i]])),
      };
    }),
  };
}
