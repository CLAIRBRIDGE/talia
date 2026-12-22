import { type ReactNode, useEffect, useState } from 'react';
import type { Box } from '../camera';
import {
  autoVisibleMachines,
  computedOnlyFallbackMachines,
  edgeRuns,
  edgeTarget,
  isFallbackMachine,
  keyLabel,
  machineKind,
  machineNodeOf,
  overflowFallbackMachines,
  unwrittenFallbackMachines,
} from '../diagram';
import { base, type Flat, flatten } from '../grid';
import { actionLink, joinLinks, nodeLink, varLink } from '../hover';
import {
  actionLines,
  DOT,
  type Drawn,
  drawingOf,
  edgeKey,
  FRAME_NAME,
  LABEL_CHAR,
  LABEL_H,
  labelLines,
  labelWidth,
  lineStart,
  pathPoints,
  STACK,
} from '../layout';
import { type AppState, currentIndex, currentPath, type StepFields, stepFails } from '../store';
import type { DiagramEdge, Instances, Machine, Model } from '../types';
import type { MenuOption } from './Menu';

/** One action's edge on a drawn arrow, with the arrow's key. */
type ArrowEdge = { edge: DiagramEdge; key: string };

/** One key of a machine, standing on the state it is in at the current step. */
type Marker = {
  key: string;
  label: string;
  node: string;
  changed: boolean;
  bad: boolean;
};

/** What the machines read from the state. */
type MachinesFields = StepFields &
  Pick<
    AppState,
    'model' | 'diagnostics' | 'flow' | 'scenario' | 'selection' | 'isolate' | 'views' | 'hiddenMachines'
  >;

/** What the current step and selection light up. */
function marks(s: StepFields & Pick<AppState, 'selection'>, machines: Machine[]) {
  const path = currentPath(s);
  const index = currentIndex(s, path);
  const at = path[index];
  const failing = stepFails(s, index);
  const metaOf = new Map(
    machines.map((m) => [
      m.state,
      {
        kind: machineKind(m),
        nodes: new Set(m.nodes.filter((n) => n.kind !== 'any').map((n) => n.name)),
      },
    ]),
  );
  const nodeOf = (diagram: string, value: string): string | null => {
    const meta = metaOf.get(diagram);
    return meta ? machineNodeOf(value, meta.kind, meta.nodes) : value;
  };
  const pair = (diagram: string, node: string) => JSON.stringify([diagram, node]);
  const changed: Flat = {};
  if (at && index > 0) for (const change of at.changes) flatten(change.after, change.path, changed);

  // A trace dims what it never used. A walk is still making its path, so it dims nothing.
  const dimming = !s.walk && path.length > 0;
  const visited = new Set<string>();
  const used = new Set<string>();
  if (dimming) {
    for (const step of path) {
      if (step.action) used.add(step.action);
      for (const [key, value] of Object.entries(step.flat)) {
        const diagram = base(key);
        const node = nodeOf(diagram, value);
        if (node) visited.add(pair(diagram, node));
      }
    }
  }
  const edgeUsed = (diagram: string, edge: DiagramEdge) =>
    (used.has(edge.action) || !!edge.also?.some((name) => used.has(name))) &&
    visited.has(pair(diagram, edgeTarget(edge)));

  const selectedNodes = new Set<string>();
  const sel = s.selection;
  if (sel?.kind === 'node') selectedNodes.add(pair(sel.diagram, sel.name));
  if (sel?.kind === 'cell') {
    for (const [key, value] of Object.entries(sel.values)) {
      const diagram = base(key);
      const node = nodeOf(diagram, value);
      if (node) selectedNodes.add(pair(diagram, node));
    }
  }
  const enabled = new Set(s.walk?.transitions.map((item) => item.action));
  const activeAction = at?.action;
  const selectedAction = sel?.kind === 'action' ? sel.name : null;
  const clicked = sel?.kind === 'action' ? sel.arrow : undefined;
  /** A clicked arrow is the only one selected in its own diagram. Other diagrams show every arrow of the action. */
  const selects = (diagram: string, arrow: ArrowEdge) =>
    edgeRuns(arrow.edge, selectedAction) &&
    (!clicked?.startsWith(`${diagram}|`) || clicked === `${diagram}|${arrow.key}`);
  return {
    node: (diagram: string, name: string, edges: ArrowEdge[]) => {
      const onSelectedAction = edges.some(
        (arrow) => selects(diagram, arrow) && (arrow.edge.from === name || edgeTarget(arrow.edge) === name),
      );
      const selected = selectedNodes.has(pair(diagram, name)) || onSelectedAction;
      const reached =
        visited.has(pair(diagram, name)) ||
        edges.some((arrow) => arrow.edge.from === name && edgeUsed(diagram, arrow.edge));
      return `${selected ? ' sel' : ''}${dimming && !selected && !reached ? ' dim' : ''}`;
    },
    action: (diagram: string, arrow: ArrowEdge) => {
      const { edge } = arrow;
      const active = edgeRuns(edge, activeAction);
      const open = enabled.has(edge.action) || !!edge.also?.some((name) => enabled.has(name));
      return `${active ? ' active' : ''}${active && failing ? ' bad' : ''}${open ? ' enabled' : ''}${selects(diagram, arrow) ? ' sel' : ''}`;
    },
    edgeDim: (diagram: string, arrow: ArrowEdge) =>
      dimming && !selects(diagram, arrow) && !edgeUsed(diagram, arrow.edge),
    selectedNode: (diagram: string) => (sel?.kind === 'node' && sel.diagram === diagram ? sel.name : null),
    markers: (diagram: string): Marker[] =>
      Object.entries(at?.flat || {})
        .filter(([key]) => base(key) === diagram)
        .flatMap(([key, value]) => {
          const node = nodeOf(diagram, value);
          if (!node) return [];
          return [
            {
              key,
              label: keyLabel(key, diagram),
              node,
              changed: key in changed,
              bad: failing && key in changed,
            },
          ];
        }),
  };
}

type Marks = ReturnType<typeof marks>;

const PILL = { height: 18, gap: 2, maxLabel: 6 };
/** Hover on `+N` shows the keys it hides, in rows under it. The State panel names any that do not fit. */
const MORE = { perRow: 6, rows: 3 };
const pillText = (label: string) =>
  label.length > PILL.maxLabel ? `${label.slice(0, PILL.maxLabel - 1)}…` : label;
const pillWidth = (label: string) => Math.max(PILL.height, pillText(label).length * 6.7 + 10);
const rowWidth = (labels: string[]) =>
  labels.reduce((sum, label) => sum + pillWidth(label) + PILL.gap, -PILL.gap);

type Pill = {
  key: string;
  label: string;
  node: string;
  x: number;
  y: number;
  cls: string;
  hidden?: Marker[];
  center?: number;
};

const markerClass = (marker: Marker) => `${marker.changed ? ' changed' : ''}${marker.bad ? ' bad' : ''}`;

function PillMark({ pill, ...rest }: { pill: Pill } & Record<string, unknown>) {
  const width = pillWidth(pill.label);
  const height = PILL.height;
  return (
    <g
      className={`marker${pill.cls}`}
      style={{ transform: `translate(${pill.x}px, ${pill.y}px)` }}
      aria-hidden="true"
      {...rest}
    >
      <rect x={-width / 2} y={-height / 2} width={width} height={height} rx={height / 2} />
      <text y={4}>{pillText(pill.label)}</text>
    </g>
  );
}

/** The keys a `+N` pill hides, in rows centred under the state. Past the last row, one more `+N` stands for the rest. */
function hiddenRows(more: Pill): {
  pills: Pill[];
  x: number;
  y: number;
  w: number;
  h: number;
} {
  const hidden = more.hidden ?? [];
  const room = MORE.perRow * MORE.rows;
  const over = hidden.length > room;
  const labels = (over ? hidden.slice(0, room - 1) : hidden).map((marker) => ({
    key: marker.key,
    label: marker.label,
    cls: markerClass(marker),
  }));
  if (over)
    labels.push({
      key: 'rest',
      label: `+${hidden.length - room + 1}`,
      cls: ' more',
    });
  const pills: Pill[] = [];
  const center = more.center ?? more.x;
  const step = PILL.height + PILL.gap;
  let w = 0;
  for (let row = 0; row * MORE.perRow < labels.length; row++) {
    const items = labels.slice(row * MORE.perRow, (row + 1) * MORE.perRow);
    const rowW = rowWidth(items.map((item) => item.label));
    w = Math.max(w, rowW);
    let x = center - rowW / 2;
    for (const item of items) {
      const width = pillWidth(item.label);
      pills.push({
        ...item,
        node: more.node,
        x: x + width / 2,
        y: more.y + step * (row + 1),
      });
      x += width + PILL.gap;
    }
  }
  const top = more.y + PILL.height / 2 - 1;
  const rows = Math.ceil(labels.length / MORE.perRow);
  return {
    pills,
    x: Math.min(center - w / 2, more.x - PILL.height),
    y: top,
    w: Math.max(w, 2 * PILL.height),
    h: step * rows + 1,
  };
}

/** Sits the markers on the bottom edge of their state, in key order. Keys that do not fit become `+N`, and a key that
    just changed is the last to go. */
function placeMarkers(markers: Marker[], layout: Drawn['layout']) {
  const placed: Pill[] = [];
  for (const item of layout.nodes) {
    const here = markers.filter((marker) => marker.node === item.name && marker.label);
    if (!here.length) continue;
    let shown = here;
    if (rowWidth(here.map((marker) => marker.label)) > item.w) {
      const keep = new Set<Marker>();
      let used = pillWidth('+99');
      for (const marker of [...here.filter((m) => m.changed), ...here.filter((m) => !m.changed)]) {
        used += pillWidth(marker.label) + PILL.gap;
        if (used > item.w) break;
        keep.add(marker);
      }
      shown = here.filter((marker) => keep.has(marker));
    }
    const hidden = here.length - shown.length;
    const labels = [...shown.map((marker) => marker.label), ...(hidden ? [`+${hidden}`] : [])];
    const y = item.y + item.h;
    let x = item.x + item.w / 2 - rowWidth(labels) / 2;
    labels.forEach((label, i) => {
      const marker = shown[i];
      const width = pillWidth(label);
      placed.push({
        key: marker ? marker.key : `more:${item.name}`,
        label,
        node: item.name,
        x: x + width / 2,
        y,
        cls: marker ? markerClass(marker) : ' more',
        hidden: marker ? undefined : here.filter((other) => !shown.includes(other)),
        center: item.x + item.w / 2,
      });
      x += width + PILL.gap;
    });
  }
  return placed;
}

/** The arrowhead at the end of a path, pointing along its last piece. */
function arrowHead(d: string): string {
  const points = pathPoints(d);
  const tip = points[points.length - 1] as { x: number; y: number };
  const before = [...points].reverse().find((p) => Math.hypot(tip.x - p.x, tip.y - p.y) > 0.5) ?? tip;
  const length = Math.hypot(tip.x - before.x, tip.y - before.y) || 1;
  const dir = {
    x: (tip.x - before.x) / length,
    y: (tip.y - before.y) / length,
  };
  return `${tip.x},${tip.y} ${tip.x - dir.x * 8 - dir.y * 4},${tip.y - dir.y * 8 + dir.x * 4} ${tip.x - dir.x * 8 + dir.y * 4},${tip.y - dir.y * 8 - dir.x * 4}`;
}

const uniqueWords = (texts: string[]) => [...new Set(texts.join(' ').split(' ').filter(Boolean))].join(' ');

/** The hover tokens of an action on an arrow: its own name and the names of the actions that run it. */
const actionLinks = (action: { name: string; edge: DiagramEdge }) => [
  actionLink(action.name),
  ...(action.edge.also ?? []).map(actionLink),
];

function Diagram({
  diagram,
  drawn,
  label,
  x,
  y,
  mark,
  isolate,
  selectedAction,
}: {
  diagram: Machine;
  drawn: Drawn;
  label: string;
  x: number;
  y: number;
  mark: Marks;
  isolate: boolean;
  selectedAction: string | null;
}) {
  const { machine, layout } = drawn;
  const { width, height, frame } = layout;
  const edges = machine.edges.flatMap((arrow) =>
    arrow.actions.map((action) => ({ edge: action.edge, key: edgeKey(arrow) })),
  );
  const markers = mark.markers(diagram.state);
  // A state under the pointer, or selected, keeps its own arrows and neighbours forward and the rest fades.
  const [hovered, setHovered] = useState<string | null>(null);
  const focus = hovered ?? mark.selectedNode(diagram.state);
  const [moreOf, setMoreOf] = useState<string | null>(null);
  const showMore = (node: string | null) => {
    setMoreOf(node);
    setHovered(node);
  };
  const pills = placeMarkers(markers, layout);
  const open = pills.find((pill) => pill.hidden && pill.node === moreOf);
  const rows = open ? hiddenRows(open) : null;
  // A step can take the `+N` away from under the pointer, and then no leave event comes.
  useEffect(() => {
    if (moreOf && !open) setMoreOf(null);
  }, [moreOf, open]);
  const touches = (arrow: Drawn['machine']['edges'][number]) =>
    arrow.from === 'any' ||
    arrow.to === 'any' ||
    arrow.to === focus ||
    (arrow.group ?? [arrow.from]).includes(focus as string);
  const matchesAction = (arrow: Drawn['machine']['edges'][number]) =>
    arrow.actions.some((a) => a.name === selectedAction);
  const actionActive = !focus && !!selectedAction;
  const isolating = isolate && (Boolean(focus) || actionActive);
  const near = new Set<string>(focus ? [focus] : []);
  if (focus) {
    for (const arrow of machine.edges) {
      if (touches(arrow)) for (const name of [...(arrow.group ?? [arrow.from]), arrow.to]) near.add(name);
    }
  } else if (actionActive) {
    for (const arrow of machine.edges) {
      if (matchesAction(arrow))
        for (const name of [...(arrow.group ?? [arrow.from]), arrow.to]) near.add(name);
    }
  }
  return (
    <svg
      x={x}
      y={y}
      width={width}
      height={height}
      viewBox={`0 0 ${width} ${height}`}
      role="group"
      aria-label={`State diagram for ${label}`}
      className={`diagram${isolating ? ' isolated' : ''}`}
    >
      {frame ? (
        <>
          {(machine.each ? [2, 1, 0] : [0]).map((k) => (
            <rect
              key={k}
              x={frame.x0 + k * STACK}
              y={frame.y0 + k * STACK}
              width={frame.x1 - frame.x0}
              height={frame.y1 - frame.y0}
              rx={12}
              className="frame"
            />
          ))}
          {layout.anyFrame && (
            <>
              <rect
                x={frame.x1 - 16 - FRAME_NAME.length * LABEL_CHAR - 8}
                y={frame.y1 - 8}
                width={FRAME_NAME.length * LABEL_CHAR + 8}
                height={16}
                className="frame-gap"
              />
              <text x={frame.x1 - 20} y={frame.y1 + 4} className="frame-name">
                {FRAME_NAME}
              </text>
            </>
          )}
        </>
      ) : (
        <rect x={1} y={1} width={width - 2} height={height - 2} rx={12} className="frame" />
      )}
      {layout.groups.map((box) => (
        <rect
          key={`${box.x0},${box.y0}`}
          x={box.x0}
          y={box.y0}
          width={box.x1 - box.x0}
          height={box.y1 - box.y0}
          rx={10}
          className="group-frame"
        />
      ))}
      {machine.edges.map((arrow) => {
        const geom = layout.geom.get(edgeKey(arrow));
        if (!geom) return null;
        const first = arrow.actions[0]?.name;
        const faded = (!!focus && !touches(arrow)) || (actionActive && !matchesAction(arrow));
        const back = geom.back && !(focus && touches(arrow)) ? ' back' : '';
        // An arrow from any state can also leave the state in focus, unless it ends there.
        const leaves =
          (arrow.group ?? [arrow.from]).includes(focus as string) ||
          (arrow.from === 'any' && arrow.to !== focus);
        const way = focus && touches(arrow) ? (leaves ? ' out' : ' in') : '';
        const key = edgeKey(arrow);
        const parts = arrow.actions.map((action) => ({
          edge: action.edge,
          key,
        }));
        const lit = uniqueWords(parts.map((part) => mark.action(diagram.state, part)));
        const dim = parts.every((part) => mark.edgeDim(diagram.state, part));
        return (
          <g
            key={key}
            className={`arrow${dim ? ' dim' : ''}${faded ? ' faded' : ''}`}
            data-links={joinLinks(...arrow.actions.flatMap(actionLinks))}
          >
            <path
              d={geom.d}
              className="edge-hit"
              data-sel={`action:${first}`}
              data-arrow={`${diagram.state}|${key}`}
            />
            <path
              d={geom.d}
              className={`edge${arrow.preserves ? ' preserve' : ''}${back}${way}${lit ? ` ${lit}` : ''}`}
            />
            <polygon points={arrowHead(geom.d)} className={`edge head${back}${way}${lit ? ` ${lit}` : ''}`} />
            {arrow.actions.map((action, i) => {
              const at = geom.label(lineStart(arrow, i));
              const wide = labelWidth(action);
              return (
                <g
                  key={action.name}
                  data-sel={`action:${action.name}`}
                  data-arrow={`${diagram.state}|${key}`}
                  data-links={joinLinks(...actionLinks(action))}
                  tabIndex={0}
                  role="button"
                  aria-label={`Action ${action.name}, from ${arrow.from} to ${arrow.to}`}
                >
                  <rect
                    x={at.x - wide / 2}
                    y={at.y - 13}
                    width={wide}
                    height={actionLines(action) * LABEL_H - 1}
                    rx={4}
                    fill="transparent"
                    className="edge-label-hit"
                  />
                  {labelLines(action).map((line, j) => {
                    const p = geom.label(lineStart(arrow, i) + j);
                    const value = action.value !== null && j === actionLines(action) - 1;
                    return (
                      <text
                        key={p.y}
                        x={p.x}
                        y={p.y}
                        textAnchor="middle"
                        className={
                          value
                            ? 'edge-label value'
                            : `edge-label name${back}${way}${mark.action(diagram.state, { edge: action.edge, key })}`
                        }
                      >
                        {j === 0 && action.qualifier === 'all' ? `${line} ∀` : line}
                      </text>
                    );
                  })}
                </g>
              );
            })}
          </g>
        );
      })}
      {layout.dot && (
        <g>
          {layout.starts.map((d) => (
            <g key={d}>
              <path d={d} className="edge" />
              <polygon points={arrowHead(d)} className="edge head" />
            </g>
          ))}
          {layout.dotBox && (
            <rect
              x={layout.dotBox.x0}
              y={layout.dotBox.y0}
              width={layout.dotBox.x1 - layout.dotBox.x0}
              height={layout.dotBox.y1 - layout.dotBox.y0}
              rx={DOT / 2}
              className="start"
            />
          )}
        </g>
      )}
      {layout.nodes.map((item) => {
        const holders = markers.filter((marker) => marker.node === item.name).map((marker) => marker.label);
        // A state with no keys has one value: the box itself shows it. Keys need a pill each.
        const single = markers.find((marker) => marker.node === item.name && !marker.label);
        const now = single ? ` now${single.changed ? ' changed' : ''}${single.bad ? ' bad' : ''}` : '';
        return (
          <g
            key={item.name}
            className={`node${item.any ? ' meta' : ''}${now}${mark.node(diagram.state, item.name, edges)}${focus && !near.has(item.name) ? ' faded' : ''}`}
            onPointerEnter={() => setHovered(item.name)}
            onPointerLeave={() => setHovered(null)}
            onFocus={() => setHovered(item.name)}
            onBlur={() => setHovered(null)}
            data-sel={`node:${diagram.state}:${item.name}`}
            data-links={item.any ? undefined : nodeLink(diagram.state, item.name)}
            tabIndex={0}
            role="button"
            aria-label={`State ${item.name} of ${label}${holders.length ? `, now ${holders.join(', ') || 'here'}` : ''}`}
          >
            <rect x={item.x} y={item.y} width={item.w} height={item.h} rx={9} />
            <text x={item.x + item.w / 2} y={item.y + item.h / 2 + 6}>
              {item.name}
            </text>
          </g>
        );
      })}
      {pills.map((pill) =>
        pill.hidden ? (
          <PillMark
            key={pill.key}
            pill={pill}
            data-sel={`node:${diagram.state}:${pill.node}`}
            onPointerEnter={() => showMore(pill.node)}
            onPointerLeave={() => showMore(null)}
          />
        ) : (
          <PillMark key={pill.key} pill={pill} />
        ),
      )}
      {rows && open && (
        <g
          className="more-keys"
          aria-hidden="true"
          data-sel={`node:${diagram.state}:${open.node}`}
          onPointerEnter={() => showMore(open.node)}
          onPointerLeave={() => showMore(null)}
        >
          <rect className="more-bridge" x={rows.x} y={rows.y} width={rows.w} height={rows.h} />
          {rows.pills.map((pill) => (
            <PillMark key={pill.key} pill={pill} />
          ))}
        </g>
      )}
    </svg>
  );
}

function instancesOf(s: Pick<AppState, 'scenario'>, diagram: Machine): Instances {
  return (
    diagram.scenario_instances?.find((item) => item.scenario === s.scenario)?.instances ||
    diagram.instances || { keys: [], total: 0, generic: false }
  );
}

export type CanvasContent = {
  box: Box | null;
  message?: ReactNode;
  /** Notice shown on an empty canvas or in the bottom note when no machine can be drawn (e.g. computed-only Bool). */
  emptyNotice?: string;
  body?: ReactNode;
  top?: ReactNode;
  /** The machines are drawn top to bottom. */
  down?: boolean;
  /** Font size (SVG units) used for the static-code disclosure note on machines. */
  noteFontSize?: number;
  /** Anchor position and display label for each visible machine (used in the phone view-jump bar). */
  machineAnchors?: { key: string; label: string; x: number; y: number }[];
  axisMenu?: (
    facet: number,
    key: 'x' | 'y',
  ) => {
    label: string;
    options: MenuOption[];
    value: string;
    onChange: (next: string) => void;
  } | null;
};

const TITLE_H = 24;
const MACHINE_GAP = 36;
const COLUMN_GAP = 64;

/** Disclosure shown near the first machine (enum, tags, or bool): static code extraction is not an observed run. */
export function machinesDisclosure(
  machines: Machine[],
  hiddenOverflow: number,
  unwritten: Machine[] = [],
  computedOnly: Machine[] = [],
): string {
  const hasTags = machines.some((m) => machineKind(m) === 'tags');
  const parts = [
    hasTags
      ? "Drawn from the actions' code by constructor tag, not from a run: a step shown here may never run."
      : "Drawn from the actions' code, not from a run: a step shown here may never run.",
  ];
  if (hiddenOverflow > 0) parts.push(`${hiddenOverflow} more in Add view.`);
  if (computedOnly.length > 0) {
    parts.push(`Written only with computed values: ${computedOnly.map((m) => m.state).join(', ')}.`);
  }
  if (unwritten.length > 0) {
    parts.push(`Not written by any action: ${unwritten.map((m) => m.state).join(', ')}.`);
  }
  return parts.join(' ');
}

function wrapNote(text: string, maxChars: number): string[] {
  const words = text.split(' ');
  const lines: string[] = [];
  let line = '';
  for (const word of words) {
    const next = line ? `${line} ${word}` : word;
    if (line && next.length > maxChars) {
      lines.push(line);
      line = word;
    } else {
      line = next;
    }
  }
  if (line) lines.push(line);
  return lines;
}

/** The room the machines take: one under another when drawn left to right, side by side when drawn top to bottom. */
function stackBox(drawn: Drawn[], down: boolean): Box {
  const widths = drawn.map((item) => item.layout.width);
  const heights = drawn.map((item) => TITLE_H + item.layout.height);
  return down
    ? {
        w: widths.reduce((sum, w) => sum + w, 0) + COLUMN_GAP * (drawn.length - 1),
        h: Math.max(...heights),
      }
    : {
        w: Math.max(...widths),
        h: heights.reduce((sum, h) => sum + h, 0) + MACHINE_GAP * (drawn.length - 1),
      };
}

/** The page's own choice of direction, made once for each model, from the first canvas size it is drawn in. */
const chosen = new WeakMap<Model, boolean>();

/** True when the machines are drawn top to bottom. `auto` takes the direction that a fit draws larger in `room`. */
function drawsDown(
  s: Pick<AppState, 'flow'>,
  model: Model,
  drawn: (down: boolean) => Drawn[],
  room: Box,
): boolean {
  if (s.flow !== 'auto') return s.flow === 'down';
  const known = chosen.get(model);
  if (known !== undefined) return known;
  // Before the canvas has its size, nothing can be measured, so nothing is decided.
  if (room.w < 100 || room.h < 100) return false;
  const scale = (box: Box) => Math.min(1.3, room.w / box.w, room.h / box.h);
  const down = scale(stackBox(drawn(true), true)) > scale(stackBox(drawn(false), false));
  chosen.set(model, down);
  return down;
}

/** Font size (SVG units) for the static-code disclosure note so it stays >= 10 CSS px at first sight. */
export function disclosureNoteFontSize(rawBox: Box, room: Box, phone = false, scaleHint?: number): number {
  if (phone) return 11;
  const soloFit =
    room.w < 100 || room.h < 100
      ? 1
      : Math.max(
          0.2,
          Math.min(1, (0.96 * room.w) / Math.max(1, rawBox.w), (0.96 * room.h) / Math.max(1, rawBox.h + 48)),
        );
  const fitScale = scaleHint !== undefined ? Math.max(0.2, Math.min(soloFit, scaleHint)) : soloFit;
  return fitScale >= 0.95 ? 11 : Math.min(20, Math.max(11, Math.ceil(11.2 / fitScale)));
}

export function machinesContent(
  s: MachinesFields,
  room: Box,
  phone = false,
  scaleHint?: number,
): CanvasContent {
  const model = s.model;
  if (!model) {
    if (s.diagnostics.some((item) => item.source)) {
      return {
        box: null,
        message: 'Fix the source diagnostic to restore the model.',
      };
    }
    // The error box says why a load failed.
    return {
      box: null,
      message: s.diagnostics.length ? null : 'Loading the model…',
    };
  }
  const auto = autoVisibleMachines(model.machines);
  const overflow = overflowFallbackMachines(model.machines);
  const unwritten = unwrittenFallbackMachines(model.machines);
  const computedOnly = computedOnlyFallbackMachines(model.machines);
  const hidden = new Set(s.hiddenMachines);
  const addedViewByState = new Map<string, number>();
  s.views.forEach((v, i) => {
    if (v.kind === 'machine') addedViewByState.set(v.state, i + 1);
  });
  const visibleAuto = auto.filter((m) => !(isFallbackMachine(m) && hidden.has(m.state)));
  const machines = [...visibleAuto, ...overflow.filter((m) => addedViewByState.has(m.state))];
  if (!machines.length) {
    if (auto.length > 0) {
      return {
        box: null,
        message: 'All machines are closed. Open them from Add view.',
      };
    }
    const details: string[] = [];
    if (computedOnly.length > 0) {
      details.push(`Written only with computed values: ${computedOnly.map((m) => m.state).join(', ')}.`);
    }
    if (unwritten.length > 0) {
      details.push(`Not written by any action: ${unwritten.map((m) => m.state).join(', ')}.`);
    }
    return {
      box: null,
      emptyNotice: details.length ? details.join(' ') : undefined,
      message: details.length
        ? `${details.join(' ')} Press Run check to draw reachable states.`
        : 'No state variable here has an enum, sum or Bool type to draw as a machine. Press Run check to draw reachable states.',
    };
  }
  const drawnAll = (down: boolean) =>
    machines.map((diagram) => drawingOf(diagram, down)).filter((item): item is Drawn => !!item);
  if (!drawnAll(false).length) return { box: null, message: 'The diagrams could not be drawn.' };
  const down = drawsDown(s, model, drawnAll, room);
  const mark = marks(s, machines);
  const drawnNow = drawnAll(down);
  const rawBox = stackBox(drawnNow, down);
  const hiddenOverflow =
    auto.filter((m) => isFallbackMachine(m) && hidden.has(m.state)).length +
    overflow.filter((m) => !addedViewByState.has(m.state)).length;
  const note = machinesDisclosure(machines, hiddenOverflow, unwritten, computedOnly);
  // Size the static-code disclosure for the diagram's first-fit scale so it renders at >= 10 px even on large models.
  // On phones (<= 760 px) the camera never zooms below 1, and we wrap inside the viewport width so text is never clipped.
  const noteFontSize = disclosureNoteFontSize(rawBox, room, phone, scaleHint);
  const noteCharW = noteFontSize * 0.56;
  const noteLineH = Math.ceil(noteFontSize * 1.36);
  const wrapWidth = phone ? Math.max(200, Math.min(rawBox.w, room.w - 16)) : Math.max(rawBox.w, 220);
  const noteMaxChars = Math.max(phone ? 28 : 40, Math.floor(wrapWidth / noteCharW));
  const noteLines = wrapNote(note, noteMaxChars);
  const noteW = Math.max(...noteLines.map((line) => Math.ceil(line.length * noteCharW)));
  const noteBlockH = noteLines.length * noteLineH + Math.ceil(noteFontSize * 0.9);
  let headerMaxRight = rawBox.w;
  let at = 0;
  const machineAnchors: { key: string; label: string; x: number; y: number }[] = [];
  const body = (
    <>
      <g data-machines-note="1" data-base-fs={noteFontSize}>
        <text
          className="machines-note"
          x={0}
          y={noteFontSize}
          fontSize={noteFontSize}
          fontFamily="var(--sans)"
          fill="var(--muted)"
        >
          {noteLines.map((line, i) => (
            <tspan key={line} x={0} dy={i === 0 ? 0 : noteLineH}>
              {i < noteLines.length - 1 ? `${line} ` : line}
            </tspan>
          ))}
        </text>
      </g>
      {machines.map((diagram, machineIndex) => {
        const drawn = drawingOf(diagram, down);
        if (!drawn) return null;
        const display = instancesOf(s, diagram);
        const label = drawn.machine.label;
        const keys = diagram.map && !display.generic && display.total > 0;
        const byTag = machineKind(diagram) === 'tags';
        const removeId = addedViewByState.get(diagram.state);
        const x = down ? at : 0;
        const top = noteBlockH + (down ? 0 : at);
        machineAnchors.push({ key: diagram.state, label, x, y: machineIndex === 0 ? 0 : top });
        at += down ? drawn.layout.width + COLUMN_GAP : TITLE_H + drawn.layout.height + MACHINE_GAP;
        const subParts: string[] = [];
        if (byTag) subParts.push('by tag');
        if (keys) subParts.push(`one for each of ${display.total} keys`);
        const subText = `${diagram.enum ?? ''}${subParts.length > 0 ? `${diagram.enum ? ', ' : ''}${subParts.join(', ')}` : ''}`;
        const headerEnd = label.length * 8.2 + 10 + Math.ceil(subText.length * 6.6);
        const closeX = Math.max(x + drawn.layout.width - 28, x + headerEnd + 8);
        if (isFallbackMachine(diagram)) headerMaxRight = Math.max(headerMaxRight, closeX + 28);
        return (
          <g key={diagram.state}>
            <text x={x} y={top + 14} className="m-title" data-links={varLink(diagram.state)}>
              {label}
            </text>
            <text x={x + label.length * 7.9 + 10} y={top + 14} className="m-sub">
              {diagram.enum && <tspan className="m-enum">{diagram.enum}</tspan>}
              {subParts.length > 0 && `${diagram.enum ? ', ' : ''}${subParts.join(', ')}`}
            </text>
            {isFallbackMachine(diagram) && (
              // biome-ignore lint/a11y/useSemanticElements: SVG close button inside canvas machine
              <g
                className="sg-pick"
                data-remove-view={removeId ?? undefined}
                data-hide-machine={removeId == null ? diagram.state : undefined}
                tabIndex={0}
                role="button"
                aria-label={`Remove machine ${label}`}
              >
                <title>{`Remove machine ${label}`}</title>
                <rect x={closeX} y={top - 4} width={28} height={28} rx={5} />
                <path d={`M${closeX + 9.5},${top + 5.5}l9,9m0,-9l-9,9`} className="sg-caret" />
              </g>
            )}
            <Diagram
              diagram={diagram}
              drawn={drawn}
              label={label}
              x={x}
              y={top + TITLE_H}
              mark={mark}
              isolate={s.isolate}
              selectedAction={s.selection?.kind === 'action' ? s.selection.name : null}
            />
          </g>
        );
      })}
    </>
  );
  const box: Box = {
    w: Math.max(rawBox.w, noteW, headerMaxRight),
    h: noteBlockH + rawBox.h,
  };
  return {
    box,
    body,
    down,
    noteFontSize,
    machineAnchors,
  };
}
