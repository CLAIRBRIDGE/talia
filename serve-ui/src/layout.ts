import { edgeTarget, keptEdges } from './diagram';
import {
  type Box,
  charWidth,
  clipPoints,
  fromFrameEdge,
  insideBox,
  KNOBS,
  LABEL_H,
  type Pt,
  pathPoints,
  readLayout,
  requestHead,
  roundedPath,
  wrap,
} from './diagram-route';
import type { DiagramEdge, Model, Machine as ModelMachine } from './types';

export { type Box, LABEL_H, pathPoints } from './diagram-route';

/* A machine's diagram, laid out by Talia's own engine (src/view/diagram_layout.rs) through `POST /api/layout`. The
   site uses the same engine from talia.wasm; the part both read the same way is diagram-route.ts (a copy of the site's
   lib/diagram-route.ts). All sizes are viewbox units: the SVG is drawn 1:1.

   The engine routes every arrow as straight runs with right angles; an arrow against the flow runs back on a lane
   under the drawing. The diagram follows statechart notation: a filled dot and an arrow mark the initial state; a
   frame around all the states starts the arrows "from any state"; a frame around a few states starts one arrow for all
   of them. */

export type MachineNode = { name: string; initial: boolean; any: boolean };
/** Every action that moves between the same two nodes shares one arrow. `edge` is the action's arrow as the model has
    it, which the page lights and selects by. The workbench shows names only, so `guard` and `effects` stay empty. */
export type MachineEdge = {
  from: string;
  to: string;
  preserves: boolean;
  actions: {
    name: string;
    qualifier: string | null;
    guard: string[];
    effects: string[];
    /** The written expression, for an arrow that ends on the frame: the value is computed, not a named state. */
    value: string | null;
    edge: DiagramEdge;
  }[];
  group?: string[];
};
/** `each`: the key set of a map-valued variable, which is one machine for each key. */
export type Machine = {
  state: string;
  label: string;
  enum: string;
  each: string | null;
  nodes: MachineNode[];
  edges: MachineEdge[];
};

/** The width of a character of a label. */
export const LABEL_CHAR = charWidth(KNOBS.label);
/** The least height of a state; the engine makes a state with many arrows on one side taller. */
export const NODE_H = 36;
/** The diagram's room across the flow on a phone: the diagram area on a 360 px wide screen. */
export const PHONE_WIDTH = 310;
// Less the engine's own padding (2 × 16).
const PHONE_MAX = PHONE_WIDTH - 32;
/** The start dot's size. */
export const DOT = 10;
/** How far each copy behind the frame of a machine with one copy per key is moved. */
export const STACK = 4;

export type Placed = {
  name: string;
  x: number;
  y: number;
  w: number;
  h: number;
  initial: boolean;
  any: boolean;
};
export type Anchor = 'start' | 'middle' | 'end';
/** Where an arrow goes and where its labels sit: `points` its corners, `d` the path drawn through them, `box` its label
    box, and label(i) the baseline point of line i of the label. */
export type EdgeGeom = {
  d: string;
  points: Pt[];
  anchor: Anchor;
  /** The arrow goes against the flow. */
  back: boolean;
  box: Box | null;
  label: (i: number) => { x: number; y: number };
};
/** `frame`: the statechart frame around all the states, when some arrow starts "from any state" (`anyFrame`) or the
    machine has one copy for each key. `groups`: the frames around a few states, one for each arrow with a `group`.
    `dot`: the start dot's centre; `starts`: the arrows from it, one for each initial state. */
export type Layout = {
  nodes: Placed[];
  width: number;
  height: number;
  geom: Map<string, EdgeGeom>;
  frame: Box | null;
  anyFrame: boolean;
  groups: Box[];
  dot: { x: number; y: number } | null;
  /** The start dot's box: a circle, or a rounded bar where the engine made room for the ports of several arrows. */
  dotBox: Box | null;
  starts: string[];
};
/** The machine as drawn (arrows of a group are one arrow), and its layout. */
export type Drawn = { machine: Machine; layout: Layout };
type Action = MachineEdge['actions'][number];

export const edgeKey = (e: MachineEdge) => `${e.from}>${e.to}`;
export const nodeWidth = (name: string) => name.length * charWidth(KNOBS.state) + 28;
export const valueText = (a: Action) => `= ${a.value}`;
/** Wraps an action name cleanly: qualified names (`lease_lock.acquire`) break at `.` instead of mid-word at `_`. */
export function wrapActionName(name: string): string[] {
  if (!name.includes('.')) return wrap(name);
  if (name.length <= KNOBS.wrap) return [name];
  const lines: string[] = [];
  for (const part of name.split(/(?<=\.)/)) {
    const last = lines[lines.length - 1];
    if (last !== undefined && last.length + part.length <= KNOBS.wrap) lines[lines.length - 1] = last + part;
    else lines.push(part);
  }
  return lines.length ? lines : [''];
}
/** The lines of one action's label: its name, wrapped, then the computed value of an arrow that ends on the frame. */
export const labelLines = (a: Action) => [...wrapActionName(a.name), ...(a.value ? [valueText(a)] : [])];
export const labelWidth = (a: Action) =>
  Math.max(...labelLines(a).map((l, i) => l.length + (i === 0 && a.qualifier === 'all' ? 2 : 0))) *
    LABEL_CHAR +
  10;
/** Lines of one action's label, of a whole arrow, and the line where action i starts. */
export const actionLines = (a: Action) => labelLines(a).length;
const edgeLines = (e: MachineEdge) => e.actions.reduce((n, a) => n + actionLines(a), 0);
export const lineStart = (e: MachineEdge, i: number) =>
  e.actions.slice(0, i).reduce((n, a) => n + actionLines(a), 0);

/** The machine as the diagram draws it. A statechart frame replaces the `any` box: an arrow from `any` starts on a frame
    around all the states, which says "from any state". A dashed `any` to `any` loop goes: it only says that these
    actions leave the variable alone. */
export function machineFor(m: Machine, _vertical: boolean): Machine {
  const edges = m.edges.filter((e) => !(e.from === 'any' && e.to === 'any' && e.preserves));
  return { ...m, nodes: m.nodes.filter((n) => !n.any), edges };
}

/** An arrow that starts on the frame: it comes from `any`, and the machine has no `any` box. */
export const fromFrame = (m: Machine, e: MachineEdge) => e.from === 'any' && !m.nodes.some((n) => n.any);
/** The words for an arrow's start in text: "any state" for one that starts on the frame. */
export const fromName = (e: MachineEdge) =>
  e.group ? e.group.join(' or ') : e.from === 'any' ? 'any state' : e.from;

/** An arrow that ends on the frame: a computed value, which can be any of the named states. */
const toFrame = (e: MachineEdge) => e.to === 'any';
/** An arrow from any state to a computed value: a loop on the frame, which the engine does not lay out. */
const frameLoop = (e: MachineEdge) => e.from === 'any' && e.to === 'any';
const routed = (m: Machine) => m.edges.filter((e) => !frameLoop(e));
export const FRAME_NAME = 'any state';
const LOOP_REACH = 34; // how far a loop's controls go past the frame, so it bulges about three quarters of that
const LOOP_SPAN = 18; // from where a loop leaves the frame to where it comes back

const tenths = (v: number) => String(Math.round(v * 10));

/** The engine's input for one machine, already passed through machineFor. Also the key of a layout made ahead.
    `withDot`: the start dot goes in as a small node (its sixth flag) with an arrow to each initial state; for a machine
    with one initial state the engine keeps the room for the page's own start arrow instead. `phone`: a top to bottom
    drawing no wider than a phone. */
export function engineInput(m: Machine, vertical: boolean, withDot = false, phone = vertical): string {
  const index = new Map(m.nodes.map((n, i) => [n.name, i]));
  const lines = [
    ...requestHead(),
    `dir ${vertical ? 'D' : 'R'}`,
    ...(vertical && phone ? [`max ${tenths(PHONE_MAX)}`] : []),
  ];
  for (const n of m.nodes) {
    lines.push(`node ${tenths(nodeWidth(n.name))} ${tenths(NODE_H)} ${n.initial ? 1 : 0} ${n.any ? 1 : 0}`);
  }
  // One border point for each arrow from the frame, after the states, so each arrow has its own start.
  const edges = routed(m);
  let border = m.nodes.length;
  for (const e of edges) if (fromFrame(m, e)) lines.push('node 0 0 0 0 1');
  // One end point (size 0) for each arrow that ends on the frame, after the border points.
  let end = border + edges.filter((e) => fromFrame(m, e)).length;
  for (const e of edges) if (toFrame(e)) lines.push('node 0 0 0 0 0');
  // The start dot, after the end points.
  const dot = end + edges.filter(toFrame).length;
  const initials = withDot ? m.nodes.filter((n) => n.initial) : [];
  if (initials.length) lines.push(`node ${tenths(DOT)} ${tenths(DOT)} 0 0 0 1`);
  for (const e of edges) {
    const lw = Math.max(...e.actions.map(labelWidth));
    const from = fromFrame(m, e) ? border++ : index.get(e.from);
    const to = toFrame(e) ? end++ : index.get(e.to);
    lines.push(`edge ${from} ${to} ${tenths(lw)} ${tenths(edgeLines(e) * LABEL_H)}`);
  }
  for (const n of initials) lines.push(`edge ${dot} ${index.get(n.name)} 0 0`);
  return lines.join('\n');
}

const FRAME_PAD = 12; // between the frame and what it holds
const GROUP_PAD = 10; // between a group's frame and its states

/** The engine's output as the renderer's Layout. */
export function parseLayout(m: Machine, out: string, vertical: boolean, withDot = false): Layout {
  const E = readLayout(out);
  const edges = routed(m);
  const loops = m.edges.filter(frameLoop);
  const borders = edges.filter((e) => fromFrame(m, e)).length;
  const initials = m.nodes.filter((nd) => nd.initial);
  const held: Box = { x0: Infinity, y0: Infinity, x1: -Infinity, y1: -Infinity };
  const hold = (b: Box) => {
    held.x0 = Math.min(held.x0, b.x0);
    held.y0 = Math.min(held.y0, b.y0);
    held.x1 = Math.max(held.x1, b.x1);
    held.y1 = Math.max(held.y1, b.y1);
  };
  const nodes: Placed[] = m.nodes.map((nd, i) => {
    const b = E.nodes[i] ?? { x0: 0, y0: 0, x1: nodeWidth(nd.name), y1: NODE_H };
    hold(b);
    return {
      name: nd.name,
      x: b.x0,
      y: b.y0,
      w: b.x1 - b.x0,
      h: b.y1 - b.y0,
      initial: nd.initial,
      any: nd.any,
    };
  });
  const points = new Map<string, Pt[]>();
  const geom = new Map<string, EdgeGeom>();
  const geomOf = (pts: Pt[], back: boolean, box: Box | null): EdgeGeom => ({
    d: '',
    points: pts,
    anchor: 'middle',
    back,
    box,
    label: (i) => ({ x: box ? (box.x0 + box.x1) / 2 : 0, y: (box ? box.y0 : 0) + i * LABEL_H + 13 }),
  });
  edges.forEach((e, k) => {
    const r = E.routes.get(k);
    if (!r) return;
    if (r.label) hold(r.label);
    for (const p of r.points) hold({ x0: p.x, y0: p.y, x1: p.x, y1: p.y });
    points.set(edgeKey(e), r.points);
    geom.set(edgeKey(e), geomOf(r.points, r.back, r.label));
  });
  // A group's frame: around its states. Its arrow is drawn from where it leaves the frame.
  const groups: Box[] = [];
  for (const e of m.edges) {
    if (!e.group) continue;
    const members = nodes.filter((p) => e.group?.includes(p.name));
    const box = {
      x0: Math.min(...members.map((p) => p.x)) - GROUP_PAD,
      y0: Math.min(...members.map((p) => p.y)) - GROUP_PAD,
      x1: Math.max(...members.map((p) => p.x + p.w)) + GROUP_PAD,
      y1: Math.max(...members.map((p) => p.y + p.h)) + GROUP_PAD,
    };
    groups.push(box);
    hold(box);
    const pts = points.get(edgeKey(e));
    if (pts) points.set(edgeKey(e), clipPoints(pts, box) ?? pts);
  }
  // The start dot and its arrows: the engine's dot with an arrow to each initial state, or the one start arrow that the
  // engine made room for before the single initial state.
  let dot: Layout['dot'] = E.dot;
  const starts: Pt[][] = [];
  if (withDot && initials.length) {
    initials.forEach((_, k) => {
      const r = E.routes.get(edges.length + k);
      if (r) starts.push(r.points);
    });
  } else if (E.start) {
    starts.push(E.start);
  } else {
    dot = null;
  }
  const round = dot && { x0: dot.x - DOT / 2, y0: dot.y - DOT / 2, x1: dot.x + DOT / 2, y1: dot.y + DOT / 2 };
  const dotBox = round && ((withDot ? E.nodes[m.nodes.length + borders] : undefined) ?? round);
  if (dotBox) hold(dotBox);
  let width = E.width;
  let height = E.height;
  let frame: Box | null = null;
  const tails = new Map<string, string>();
  const ends = edges.filter(toFrame).length;
  if (borders > 0 || ends > 0 || loops.length > 0 || m.each) {
    const box: Box = {
      x0: held.x0 - FRAME_PAD,
      y0: held.y0 - FRAME_PAD,
      x1: held.x1 + FRAME_PAD,
      y1: held.y1 + FRAME_PAD,
    };
    frame = box;
    // Each arrow from the frame starts on the frame: its first run goes on to the frame's edge.
    for (const e of edges) {
      const pts = points.get(edgeKey(e));
      if (pts && fromFrame(m, e)) points.set(edgeKey(e), fromFrameEdge(pts, box, vertical));
    }
    // The frame's name must fit on its edge.
    if (borders > 0 || ends > 0 || loops.length > 0) {
      box.x1 = Math.max(box.x1, box.x0 + FRAME_NAME.length * LABEL_CHAR + 40);
      width = Math.max(width, box.x1 + 4 + (m.each ? 2 * STACK : 0));
    }
    // An arrow that ends on the frame crosses it, turns outside and comes back in: it enters the group of states, so
    // the value is one of them.
    const outside = (y: number) =>
      `C${box.x1 + LOOP_REACH},${y} ${box.x1 + LOOP_REACH},${y + LOOP_SPAN} ${box.x1},${y + LOOP_SPAN}`;
    for (const e of edges.filter(toFrame)) {
      const pts = points.get(edgeKey(e));
      if (!pts || pts.length === 0) continue;
      const last = pts[pts.length - 1];
      points.set(edgeKey(e), [...pts, { x: box.x1, y: last.y }]);
      tails.set(edgeKey(e), ` ${outside(last.y)}`);
      width = Math.max(width, box.x1 + LOOP_REACH);
    }
    // A loop on the frame: from any state to a computed value. Its label sits outside, to its right.
    let loopY = box.y0 + FRAME_PAD;
    for (const e of loops) {
      const y = loopY;
      const lw = Math.max(...e.actions.map(labelWidth));
      const lines = edgeLines(e);
      const g = geomOf([{ x: box.x1, y }], false, {
        x0: box.x1 + LOOP_REACH,
        y0: y,
        x1: box.x1 + LOOP_REACH + lw,
        y1: y + lines * LABEL_H,
      });
      geom.set(edgeKey(e), g);
      points.set(edgeKey(e), [{ x: box.x1, y }]);
      tails.set(edgeKey(e), ` ${outside(y)}`);
      loopY += Math.max(LOOP_SPAN + 12, lines * LABEL_H + 8);
      width = Math.max(width, box.x1 + LOOP_REACH + lw + 4);
      height = Math.max(height, y + lines * LABEL_H + 4);
    }
    // Room for the frame's name, which sits on its bottom edge, and for the copies behind it.
    const behind = m.each ? 2 * STACK : 0;
    width = Math.max(width, box.x1 + 4 + behind);
    height = Math.max(height, box.y1 + 10 + behind);
  }
  for (const [key, g] of geom) {
    g.points = points.get(key) ?? g.points;
    g.d = roundedPath(g.points) + (tails.get(key) ?? '');
  }
  return {
    nodes,
    width,
    height,
    geom,
    frame,
    anyFrame: borders > 0 || ends > 0 || loops.length > 0,
    groups,
    dot,
    dotBox,
    starts: starts.map((p) => roundedPath(p)),
  };
}

const inside = insideBox;

/* ---------- Groups: one arrow from a frame around a few states ---------- */

type Group = { members: string[]; to: string; names: string[] };

/** Actions that go to one state from two or more states (not all), with the same guard from each: each set of such
    states with one target is a candidate group. The largest go first. */
function groupCandidates(m: Machine): Group[] {
  const states = m.nodes.filter((nd) => !nd.any).map((nd) => nd.name);
  const byAction = new Map<
    string,
    { froms: string[]; guard: string; ok: boolean; to: string; name: string }
  >();
  for (const e of m.edges) {
    if (e.from === 'any' || e.to === 'any' || e.preserves) continue;
    for (const a of e.actions) {
      const key = `${e.to}>${a.name}`;
      const sig = a.guard.join('\n');
      const it = byAction.get(key) ?? { froms: [], guard: sig, ok: true, to: e.to, name: a.name };
      it.froms.push(e.from);
      if (it.guard !== sig) it.ok = false;
      byAction.set(key, it);
    }
  }
  const groups = new Map<string, Group>();
  for (const it of byAction.values()) {
    const members = [...new Set(it.froms)];
    if (!it.ok || members.length < 2 || members.length >= states.length || members.includes(it.to)) continue;
    members.sort((a, b) => states.indexOf(a) - states.indexOf(b));
    const key = `${it.to}<${members.join(',')}|${it.guard}`;
    const g = groups.get(key) ?? { members, to: it.to, names: [] };
    g.names.push(it.name);
    groups.set(key, g);
  }
  return [...groups.values()].sort((a, b) => b.members.length - a.members.length);
}

/** The machine with each group's arrows made one arrow from `rep`, one of its states. null when two groups share a
    state, or `rep` already has another arrow to the target. */
function withGroups(m: Machine, gs: (Group & { rep: string })[]): Machine | null {
  let edges: MachineEdge[] = m.edges.map((e) => ({ ...e, actions: [...e.actions] }));
  const used = new Set<string>();
  for (const g of gs) {
    if (g.members.some((s) => used.has(s))) return null;
    for (const s of g.members) used.add(s);
    const at = edges.findIndex((e) => e.from === g.rep && e.to === g.to);
    if (at < 0) return null;
    const moved = edges[at].actions.filter((a) => g.names.includes(a.name));
    for (const e of edges) {
      if (e.to === g.to && g.members.includes(e.from))
        e.actions = e.actions.filter((a) => !g.names.includes(a.name));
    }
    if (edges[at].actions.length > 0) return null;
    edges[at] = { from: g.rep, to: g.to, preserves: false, actions: moved, group: g.members };
    edges = edges.filter((e) => e.actions.length > 0);
  }
  return { ...m, edges };
}

const overlaps = (a: Box, b: Box) => a.x0 < b.x1 && b.x0 < a.x1 && a.y0 < b.y1 && b.y0 < a.y1;

/** Labels of an arrow, as boxes: one for each action, its lines inside the arrow's label box. */
export function labelBoxes(e: MachineEdge, g: EdgeGeom): Box[] {
  const box = g.box;
  if (!box) return [];
  const mid = (box.x0 + box.x1) / 2;
  return e.actions.map((a, i) => {
    const w = labelWidth(a);
    const y0 = box.y0 + lineStart(e, i) * LABEL_H;
    return { x0: mid - w / 2, y0, x1: mid + w / 2, y1: y0 + actionLines(a) * LABEL_H };
  });
}

/** A group's frame reads right only when it holds its states and nothing else: no other state, no start dot, no label
    of an arrow that does not stay inside, no arrow that only passes through, and its own arrow leaves it. */
function groupsClear(m: Machine, L: Layout): boolean {
  const grouped = m.edges.filter((e) => e.group);
  for (const [i, e] of grouped.entries()) {
    const box = L.groups[i];
    const members = e.group ?? [];
    if (L.groups.some((o, j) => j !== i && overlaps(o, box))) return false;
    for (const p of L.nodes) {
      if (members.includes(p.name)) continue;
      if (overlaps(box, { x0: p.x - 6, y0: p.y - 6, x1: p.x + p.w + 6, y1: p.y + p.h + 6 })) return false;
    }
    if (L.dotBox && overlaps(box, L.dotBox)) return false;
    for (const f of m.edges) {
      const g = L.geom.get(edgeKey(f));
      if (!g) return false;
      const inner = members.includes(f.from) && members.includes(f.to);
      if (!inner && labelBoxes(f, g).some((b) => overlaps(b, box))) return false;
      const touches = members.includes(f.from) || members.includes(f.to) || f === e;
      if (!touches && pathPoints(g.d).some((p) => inside(p, box))) return false;
    }
    const own = L.geom.get(edgeKey(e));
    if (!own || pathPoints(own.d).every((p) => inside(p, box))) return false;
  }
  return true;
}

/** Gives the engine's output for one input. */
export type Run = (input: string) => string;

/** The diagram for one machine: the layout as the engine gives it, then with each candidate group that reads right.
    A group is tried from each of its states in turn (the arrow's start in the engine), and kept at the first that
    works; a group that never works stays as separate arrows. */
export function plan(full: Machine, vertical: boolean, run: Run, phone = vertical): Drawn {
  // One initial state: the engine keeps the room for the start arrow before it. More: the engine places a start dot.
  const draw = (m: Machine): Layout => {
    const withDot = m.nodes.filter((n) => n.initial).length > 1;
    return parseLayout(m, run(engineInput(m, vertical, withDot, phone)), vertical, withDot);
  };
  const base = machineFor(full, vertical);
  let drawn: Drawn = { machine: base, layout: draw(base) };
  const kept: (Group & { rep: string })[] = [];
  for (const g of groupCandidates(base)) {
    for (const rep of [...g.members].reverse()) {
      const m = withGroups(base, [...kept, { ...g, rep }]);
      if (!m) continue;
      const L = draw(m);
      if (!groupsClear(m, L)) continue;
      kept.push({ ...g, rep });
      drawn = { machine: m, layout: L };
      break;
    }
  }
  return drawn;
}

/* ---------- The engine, through the server ---------- */

const MISSING = Symbol('layout not fetched yet');
const outputs = new Map<string, string>();
/** Each machine drawn both ways: left to right, and top to bottom with no width limit. */
const drawings = new WeakMap<ModelMachine, { across: Drawn; down: Drawn }>();

export const drawingOf = (machine: ModelMachine, down: boolean) =>
  drawings.get(machine)?.[down ? 'down' : 'across'];

function drawable(model: Model, machine: ModelMachine): Machine {
  const arrows = new Map<string, MachineEdge>();
  for (const edge of keptEdges(model, machine)) {
    const to = edgeTarget(edge);
    const key = `${edge.from}>${to}`;
    const arrow = arrows.get(key) ?? { from: edge.from, to, preserves: !!edge.preserves, actions: [] };
    const action = arrow.actions.find((item) => item.name === edge.action);
    const value = edge.to.source ?? null;
    if (action) {
      action.edge = {
        ...action.edge,
        also: [...new Set([...(action.edge.also ?? []), ...(edge.also ?? [])])],
      };
      if (action.value !== value) action.value = null;
    } else {
      arrow.actions.push({
        name: edge.action,
        qualifier: edge.qualifier ?? null,
        guard: [],
        effects: [],
        value,
        edge,
      });
    }
    arrows.set(key, arrow);
  }
  return {
    state: machine.state,
    label: machine.map && machine.domain ? `${machine.state}[${machine.domain}]` : machine.state,
    enum: machine.enum ?? '',
    each: machine.map ? machine.domain || 'key' : null,
    nodes: machine.nodes.map((item) => ({
      name: item.name,
      initial: item.initial,
      any: item.kind === 'any',
    })),
    edges: [...arrows.values()],
  };
}

async function fetchLayout(input: string): Promise<string> {
  const response = await fetch('/api/layout', { method: 'POST', body: input });
  if (!response.ok) throw new Error(`the server answered ${response.status}`);
  return response.text();
}

/** Draws every machine of a model ahead of showing it. `plan` asks for layouts one at a time and its next question can
    depend on the last answer, so each new input is fetched and the plan runs again. Gives the error's text, if any. */
export async function drawModel(model: Model, layout = fetchLayout): Promise<string | null> {
  try {
    for (const machine of model.machines) {
      if (machine.trivial) continue;
      const full = drawable(model, machine);
      const both: Partial<Record<'across' | 'down', Drawn>> = {};
      for (const down of [false, true]) {
        for (;;) {
          let wanted = '';
          try {
            const run = (input: string) => {
              const output = outputs.get(input);
              if (output !== undefined) return output;
              wanted = input;
              throw MISSING;
            };
            both[down ? 'down' : 'across'] = plan(full, down, run, false);
            break;
          } catch (error) {
            if (error !== MISSING) throw error;
          }
          outputs.set(wanted, await layout(wanted));
        }
      }
      drawings.set(machine, both as { across: Drawn; down: Drawn });
    }
    return null;
  } catch (error) {
    return `Cannot draw the diagrams: ${(error as Error).message}`;
  }
}
