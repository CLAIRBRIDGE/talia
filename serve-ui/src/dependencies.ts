import { base, type Flat } from './grid';
import { type Subject, subjectLink } from './inspection';
import { overviewVariables } from './overview';
import type { PathStep } from './store';
import type { Model } from './types';

type Row = Subject & { note?: string; live?: boolean; group?: string[] };
type Group = { label: string; rows: Row[] };
const tally = (n: number, label: string) => `${n} ${label}${n === 1 ? '' : 's'}`;
type Edge = { from: Row; to: Row; check?: boolean };

/** Edges are source dependencies. Trace data only annotates values and actual changes. */
export function dependencies(model: Model, focus?: Subject, step?: PathStep, previous?: Flat) {
  const { inputs, writes } = overviewVariables(model);
  const changed = new Set(step?.action ? step.changes.map((c) => base(c.path)) : []);
  const edges: Edge[] = [];
  let summary = [
    tally(inputs.length, 'input'),
    tally(model.actions.length, 'action'),
    tally(writes.length, 'writable variable'),
    tally(model.properties.length, 'check'),
  ];
  const columns: Group[][] = [[], [], []];
  const group = (column: number, label: string, rows: Row[]) => {
    if (rows.length) columns[column]?.push({ label, rows });
  };
  const variable = (name: string): Row => {
    const value = step?.flat[name];
    const before = previous?.[name];
    const live = changed.has(name);
    const type = model.state?.find((v) => v.name === name)?.type;
    const delta =
      live && value != null && before != null && before !== value ? `${before} → ${value}` : undefined;
    const note = delta && delta.length <= 22 ? delta : (value ?? type);
    return { kind: 'variable', name, note, live };
  };
  const action = (name: string, note?: string): Row => ({
    kind: 'action',
    name,
    note,
    live: step?.action === name,
  });
  const property = (name: string, note: string): Row => ({ kind: 'property', name, note });
  const check = model.properties.find((p) => focus?.kind === 'property' && p.name === focus.name);
  const rule = model.actions.find((a) => focus?.kind === 'action' && a.name === focus.name);
  if (check) {
    const target = property(check.name, check.kind);
    const values = check.reads.map(variable);
    const writers: Row[] = [];
    for (const a of model.actions) {
      const outputs = values.filter((v) => a.writes.includes(v.name));
      if (!outputs.length) continue;
      const writer = action(a.name);
      writers.push(writer);
      for (const to of outputs) edges.push({ from: writer, to });
    }
    summary = [tally(writers.length, 'possible writer'), tally(values.length, 'variable'), check.kind];
    group(0, 'Possible writers', writers);
    group(
      1,
      'Inputs',
      values.filter((v) => inputs.includes(v.name)),
    );
    group(
      1,
      'State',
      values.filter((v) => !inputs.includes(v.name)),
    );
    group(2, 'Check', [target]);
    for (const from of values) edges.push({ from, to: target, check: true });
  } else if (rule) {
    const target = action(rule.name, `${rule.reads.length} read · ${rule.writes.length} written`);
    const reads = rule.reads.map((name) => {
      const row = variable(name);
      if (step?.action === rule.name && previous)
        row.note = previous[name] ?? model.state?.find((v) => v.name === name)?.type;
      return { ...row, live: false };
    });
    const outputs = rule.writes.map(variable);
    summary = [tally(reads.length, 'read'), tally(outputs.length, 'write')];
    group(
      0,
      'Inputs',
      reads.filter((v) => inputs.includes(v.name)),
    );
    group(
      0,
      step?.action === rule.name && previous ? 'Before the step' : 'State read',
      reads.filter((v) => !inputs.includes(v.name)),
    );
    group(1, 'Action', [target]);
    group(2, 'State written', outputs);
    for (const from of reads) edges.push({ from, to: target });
    for (const to of outputs) edges.push({ from: target, to });
  } else if (focus?.kind === 'variable') {
    const target = variable(focus.name);
    const writers = model.actions.filter((a) => a.writes.includes(focus.name)).map((a) => action(a.name));
    const readers = model.actions.filter((a) => a.reads.includes(focus.name)).map((a) => action(a.name));
    const checks = model.properties
      .filter((p) => p.reads.includes(focus.name))
      .map((p) => property(p.name, p.kind));
    summary = [
      tally(writers.length, 'writer'),
      tally(readers.length, 'reader'),
      tally(checks.length, 'check'),
    ];
    group(0, 'Written by', writers);
    group(1, inputs.includes(focus.name) ? 'Initial input' : 'State', [target]);
    group(2, 'Read by', readers);
    group(2, 'Checks', checks);
    for (const from of writers) edges.push({ from, to: target });
    for (const to of readers) edges.push({ from: target, to });
    for (const to of checks) edges.push({ from: target, to, check: true });
  } else {
    // Group variables with identical writers. Opening an action exposes every individual output.
    const initial = inputs.map(variable);
    const actions = model.actions.map((a) =>
      action(a.name, `${a.reads.length} read · ${a.writes.length} written`),
    );
    const outputs: Row[] = [];
    const byWriter = new Map<string, string[]>();
    for (const name of writes) {
      const key = JSON.stringify(model.actions.filter((a) => a.writes.includes(name)).map((a) => a.name));
      const names = byWriter.get(key) ?? [];
      names.push(name);
      byWriter.set(key, names);
    }
    for (const names of byWriter.values()) {
      const [first] = names;
      if (!first) continue;
      // A grouped row represents its visible variable. Prefer one that actually changed.
      const item = variable(names.find((n) => changed.has(n)) ?? first);
      if (names.length > 1) {
        item.group = names;
        item.note = `+ ${names.length - 1} more`;
      }
      outputs.push(item);
    }
    model.actions.forEach((a, i) => {
      const node = actions[i];
      if (!node) return;
      for (const from of initial) if (a.reads.includes(from.name)) edges.push({ from, to: node });
      for (const to of outputs) if (a.writes.includes(to.name)) edges.push({ from: node, to });
    });
    group(0, 'Initial inputs', initial);
    group(1, 'Actions', actions);
    group(2, 'State written', outputs);
  }
  return { columns, edges, summary: summary.join(' · ') };
}

export type Dependencies = ReturnType<typeof dependencies>;
const WIDTH = 180;
const GAP = 42;
const TOP = 82;
function linesOf(text: string) {
  const lines: string[] = [];
  while (text.length > 19) {
    const at = text.lastIndexOf('_', 18);
    const end = at >= 7 ? at + 1 : 19;
    lines.push(text.slice(0, end));
    text = text.slice(end);
  }
  return [...lines, text];
}

/** Center short columns on their neighbors. Keep heights independent of trace values. */
export function positionDependencies(data: Dependencies, phone: boolean) {
  const positions = new Map<Row, { x: number; y: number; h: number; lines: string[]; key: string }>();
  const headings: { x: number; y: number; label: string }[] = [];
  const columns = data.columns.map((groups, i) => {
    let y = 0;
    const x = i * (WIDTH + GAP);
    const rows = groups.flatMap((g) => g.rows);
    const compact = rows.length > 11;
    const labels = [];
    for (const group of groups) {
      labels.push({ x, y: y + 15, label: group.label });
      y += 28;
      for (const row of group.rows) {
        const lines = linesOf(row.name);
        const h = (compact ? 26 : row.kind === 'action' ? 46 : 43) + 16 * (lines.length - 1);
        positions.set(row, { x, y: y + h / 2, h, lines, key: i + subjectLink(row) });
        y += h + (compact ? 1 : 7);
      }
      y += 12;
    }
    return { rows, labels, height: y, compact };
  });
  // A kept check can arrive after the first paint. Leave its context in the same frame.
  const height = Math.max(phone ? 0 : 500, ...columns.map((c) => c.height));
  for (const col of columns) {
    // The phone camera starts at the top left. Keep the first action in sight even for long lists.
    const shift = phone ? TOP : TOP + (height - col.height) / 2;
    for (const row of col.rows) {
      const pos = positions.get(row);
      if (pos) pos.y += shift;
    }
    for (const label of col.labels) headings.push({ ...label, y: label.y + shift });
  }
  return { positions, headings, columns, width: WIDTH, box: { w: 3 * WIDTH + 2 * GAP, h: TOP + height + 8 } };
}
