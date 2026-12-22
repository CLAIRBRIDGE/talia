// Pure formatting, trace-overlay resolution, and deterministic layered SVG layout for the State graph sheet.
import { compactValue, formatBytes, shortAction } from './refinement';
import { chooseMultiLayerSide, countMultiLayerRails } from './sheetRouter';
import type {
  Model,
  StateGraphAnswer,
  StateGraphData,
  StateGraphOmitted,
  StateGraphState,
  StateGraphTrace,
  TraceStep,
  Value,
} from './types';

export const MAX_DRAWN_GRAPH_STATES = 24;
const MONO_CH = 6.6;

/** Provisional auto-open condition: true when the model has no non-trivial enum machine (fallback tags/bool machines or not). */
export function shouldAutoOpenStateGraph(model: Model | null): boolean {
  if (!model) return false;
  return !model.machines.some((m) => !m.trivial && (m.kind ?? 'enum') === 'enum');
}

export function isGraphOmitted(answer: StateGraphAnswer): answer is StateGraphOmitted {
  return typeof answer.omitted === 'string';
}

export function graphOmittedSentence(reason: string, bytes?: number, limitBytes?: number): string {
  switch (reason) {
    case 'too_large':
      if (bytes != null && limitBytes != null) {
        return `Not available: state graph is ${formatBytes(bytes)} (limit ${formatBytes(limitBytes)}). Use State grid for larger models.`;
      }
      return 'Not available: state graph exceeded the response size limit. Use State grid for larger models.';
    case 'too_many_states':
      return 'Not available: the explored state graph exceeded the server graph limit.';
    case 'incomplete':
      return 'Not available: the search did not finish before completing the state graph.';
    case 'engine':
      return 'Not available with TLC (requires a native check graph). Start the server without --engine tlc.';
    case 'not_requested':
      return 'No state graph was kept for this check run. Choose one scenario and press Run check.';
    case 'not_run':
      return 'No kept check matches this selection. Press Run check.';
    case 'report_file':
      return 'Not available for a saved --report file (requires a live check run).';
    case 'scenarios':
      return 'Not available across multiple scenarios at once; choose one scenario.';
    case 'specs':
      return 'Not available across multiple specs (their graphs are merged). Check a single property alone.';
    default:
      return `State graph is not available (${reason}).`;
  }
}

export function reducedBannerText(reduced: string): string {
  if (reduced === 'symmetric') {
    return 'Reduced graph (symmetry): one state of each symmetric group. Traces are not overlaid on a reduced graph.';
  }
  if (reduced === 'view') {
    return 'Reduced graph (view): one state of each view class. Traces are not overlaid on a reduced graph.';
  }
  return `Reduced graph (${reduced}): traces are not overlaid on a reduced graph.`;
}

export function traceOmittedReasonText(reason: string): string {
  switch (reason) {
    case 'not_stored':
      return 'the search kept no state ids for this trace';
    case 'reduced':
      return 'the graph is reduced';
    default:
      return reason;
  }
}

function clamp(text: string, maxChars: number): string {
  return text.length > maxChars ? `${text.slice(0, maxChars - 1)}…` : text;
}

/** Concise 1- or 2-line display inside a state graph box, plus full single-line summary for hover/readout. */
export function formatStateLines(values: Record<string, Value>): {
  lines: string[];
  full: string;
} {
  const entries = Object.entries(values);
  if (!entries.length) return { lines: ['{}'], full: '{}' };
  const parts = entries.map(([k, v]) => ({
    text: `${k}=${compactValue(v)}`,
    scalar: v === null || typeof v !== 'object',
  }));
  const full = parts.map((p) => p.text).join(', ');
  if (parts.length <= 2 && full.length <= 28) {
    return { lines: [full], full };
  }
  // Prefer short scalar variables on top when summarizing rich multi-variable states.
  const ordered = [...parts]
    .sort((a, b) => Number(b.scalar) - Number(a.scalar) || a.text.length - b.text.length)
    .map((p) => p.text);
  const first = clamp(ordered[0] as string, 24);
  if (ordered.length === 2) {
    return { lines: [first, clamp(ordered[1] as string, 24)], full };
  }
  const secondRaw =
    ordered.length === 3 ? `${ordered[1]}, ${ordered[2]}` : `${ordered[1]} (+${ordered.length - 2} more)`;
  return {
    lines: [first, clamp(secondRaw, 26)],
    full,
  };
}

export type PlacedGraphNode = {
  id: number;
  initial: boolean;
  layer: number;
  col: number;
  lines: string[];
  full: string;
  x: number;
  y: number;
  w: number;
  h: number;
  loopSide: 'left' | 'right' | 'top';
};

export type CollapsedGraphEdge = {
  key: string;
  from: number;
  to: number;
  actions: string[];
};

export type StateGraphLayout = {
  tooManyToDraw: boolean;
  bodyW: number;
  bodyH: number;
  nodes: PlacedGraphNode[];
  edges: CollapsedGraphEdge[];
  leftMargin: number;
  rightMargin: number;
  railStep: number;
};

/** Picks which outer side (`1` right, `-1` left) a multi-layer edge routes around. Shared between layout margin sizing and edge geometry. */
export function pickMultiLayerSide(
  a: PlacedGraphNode,
  b: PlacedGraphNode,
  rowA: PlacedGraphNode[],
  rowB: PlacedGraphNode[],
  hasReverse: boolean,
  contentW: number,
): 1 | -1 {
  return chooseMultiLayerSide(a, b, rowA, rowB, hasReverse, contentW);
}

export function collapseGraphEdges(edges: [number, number, string][]): CollapsedGraphEdge[] {
  const byKey = new Map<string, CollapsedGraphEdge>();
  for (const [from, to, action] of edges) {
    const key = `${from}->${to}`;
    const cur = byKey.get(key);
    if (cur) {
      if (!cur.actions.includes(action)) cur.actions.push(action);
    } else {
      byKey.set(key, { key, from, to, actions: [action] });
    }
  }
  return [...byKey.values()];
}

export type TraceOverlay = {
  job: string;
  states: (number | null)[];
  loop: number | null;
  /** Map from graph state id to trace step indices visiting it. */
  visitedSteps: Map<number, number[]>;
  /** Map from `from->to` edge key to trace step indices traversing it (step i -> i+1). */
  traversedEdges: Map<string, number[]>;
  /** Edge key closing a lasso loop (`lastId->loopTargetId`), if present. */
  loopBackEdgeKey: string | null;
  /** State id where a lasso loop starts, if present. */
  loopStartId: number | null;
  /** Non-null when a trace step lands on `null` (not stored in the graph): draw one arrow out from `fromId`. */
  nullExit: {
    fromId: number;
    stepIndex: number;
    actionLabel: string;
    changesSummary: string | null;
  } | null;
};

export function buildTraceOverlay(
  trace: StateGraphTrace | null | undefined,
  traceSteps?: TraceStep[],
): TraceOverlay | null {
  if (!trace?.states.length) return null;
  const visitedSteps = new Map<number, number[]>();
  const traversedEdges = new Map<string, number[]>();

  trace.states.forEach((id, idx) => {
    if (typeof id === 'number') {
      const list = visitedSteps.get(id) ?? [];
      list.push(idx);
      visitedSteps.set(id, list);
    }
  });

  let nullExit: TraceOverlay['nullExit'] = null;
  for (let i = 0; i + 1 < trace.states.length; i++) {
    const a = trace.states[i];
    const b = trace.states[i + 1];
    if (typeof a === 'number' && typeof b === 'number') {
      const key = `${a}->${b}`;
      const list = traversedEdges.get(key) ?? [];
      list.push(i + 1);
      traversedEdges.set(key, list);
    } else if (typeof a === 'number' && b === null && !nullExit) {
      const step = traceSteps?.[i + 1];
      const actionLabel = step?.action?.call || step?.action?.name || 'step outside graph';
      const changes = (step?.changes ?? []).map((ch) => `${ch.path}=${compactValue(ch.after)}`);
      const changesSummary = changes.length ? clamp(changes.join(', '), 24) : null;
      nullExit = { fromId: a, stepIndex: i + 1, actionLabel, changesSummary };
    }
  }

  const loop = typeof trace.loop === 'number' ? trace.loop : null;
  const loopStartId =
    loop !== null && typeof trace.states[loop] === 'number' ? (trace.states[loop] as number) : null;
  let loopBackEdgeKey: string | null = null;
  if (loop !== null && loopStartId !== null && trace.states.length >= 2) {
    const lastNonNull = [...trace.states].reverse().find((s): s is number => typeof s === 'number');
    // For lassos like [0, 1, 2, 3, 4, 3, 4, 3], the last edge into loopStartId is (4 -> 3).
    for (let i = trace.states.length - 1; i >= 1; i--) {
      const cur = trace.states[i];
      const prev = trace.states[i - 1];
      if (cur === loopStartId && typeof prev === 'number') {
        loopBackEdgeKey = `${prev}->${cur}`;
        break;
      }
    }
    if (!loopBackEdgeKey && lastNonNull !== undefined && lastNonNull !== loopStartId) {
      loopBackEdgeKey = `${lastNonNull}->${loopStartId}`;
    }
  }

  return {
    job: trace.job,
    states: trace.states,
    loop,
    visitedSteps,
    traversedEdges,
    loopBackEdgeKey,
    loopStartId,
    nullExit,
  };
}

/** Deterministic BFS-layered layout for a small concrete state graph (<= MAX_DRAWN_GRAPH_STATES). */
export function layoutStateGraph(data: StateGraphData, hasNullExit = false): StateGraphLayout {
  if (data.states.length > MAX_DRAWN_GRAPH_STATES) {
    return {
      tooManyToDraw: true,
      bodyW: 540,
      bodyH: 72,
      nodes: [],
      edges: [],
      leftMargin: 0,
      rightMargin: 0,
      railStep: 22,
    };
  }

  const edges = collapseGraphEdges(data.edges);
  const byId = new Map<number, StateGraphState>(data.states.map((s) => [s.id, s]));
  const adj = new Map<number, number[]>();
  for (const e of edges) {
    if (e.from === e.to) continue;
    const list = adj.get(e.from) ?? [];
    list.push(e.to);
    adj.set(e.from, list);
  }

  // BFS from initial states to assign deterministic depth layers.
  const depth = new Map<number, number>();
  const queue: number[] = [];
  for (const s of data.states) {
    if (s.initial) {
      depth.set(s.id, 0);
      queue.push(s.id);
    }
  }
  while (queue.length) {
    const cur = queue.shift() as number;
    const d = depth.get(cur) ?? 0;
    for (const nxt of adj.get(cur) ?? []) {
      if (!depth.has(nxt) && byId.has(nxt)) {
        depth.set(nxt, d + 1);
        queue.push(nxt);
      }
    }
  }
  // Place any unreachable/disconnected states at the bottom layer.
  const maxReachable = Math.max(0, ...depth.values());
  for (const s of data.states) {
    if (!depth.has(s.id)) depth.set(s.id, maxReachable + 1);
  }

  // Keep each BFS layer in a single horizontal row so edges never cross a wrapped sub-row.
  const byLayer = new Map<number, StateGraphState[]>();
  for (const s of data.states) {
    const l = depth.get(s.id) ?? 0;
    const list = byLayer.get(l) ?? [];
    list.push(s);
    byLayer.set(l, list);
  }
  const sortedLayers = [...byLayer.keys()].sort((a, b) => a - b);
  const rows: { layer: number; items: StateGraphState[] }[] = sortedLayers.map((l) => ({
    layer: l,
    items: byLayer.get(l) ?? [],
  }));

  const colOf = new Map<number, number>();
  for (const row of rows) {
    row.items.forEach((s, col) => {
      colOf.set(s.id, col);
    });
  }

  // Measure every state box.
  const meta = new Map<number, { lines: string[]; full: string; w: number; h: number }>();
  for (const s of data.states) {
    const { lines, full } = formatStateLines(s.values);
    const maxLen = Math.max(6, ...lines.map((ln) => ln.length));
    const w = Math.max(88, Math.min(200, Math.round(maxLen * MONO_CH + 18)));
    const h = lines.length > 1 ? 42 : 30;
    meta.set(s.id, { lines, full, w, h });
  }

  const edgeKeys = new Set(edges.map((e) => e.key));
  const selfLoopIds = new Set(edges.filter((e) => e.from === e.to).map((e) => e.from));
  const multiLayerCount = edges.filter((e) => {
    const d1 = depth.get(e.from) ?? 0;
    const d2 = depth.get(e.to) ?? 0;
    return Math.abs(d1 - d2) >= 2;
  }).length;

  // Track non-adjacent same-row edge spans per layer so arches never collide with neighboring rows or sheet edges.
  const archAboveByLayer = new Map<number, number>();
  const archBelowByLayer = new Map<number, number>();
  for (const e of edges) {
    if (e.from === e.to) continue;
    const d1 = depth.get(e.from) ?? 0;
    const d2 = depth.get(e.to) ?? 0;
    if (d1 !== d2) continue;
    const c1 = colOf.get(e.from) ?? 0;
    const c2 = colOf.get(e.to) ?? 0;
    const span = Math.abs(c1 - c2);
    if (span <= 1) continue;
    const hasRev = edgeKeys.has(`${e.to}->${e.from}`);
    const dir = hasRev ? (c2 > c1 ? -1 : 1) : -1;
    const archH = 28 + (span - 1) * 18;
    if (dir < 0) {
      archAboveByLayer.set(d1, Math.max(archAboveByLayer.get(d1) ?? 0, archH));
    } else {
      archBelowByLayer.set(d1, Math.max(archBelowByLayer.get(d1) ?? 0, archH));
    }
  }

  const colGapX = 28;
  const baseRowGapY = rows.length >= 7 ? 60 : 72;

  const rowWidths = rows.map((row) => {
    const content =
      row.items.reduce((sum, s) => sum + (meta.get(s.id)?.w ?? 96), 0) +
      Math.max(0, row.items.length - 1) * colGapX;
    return content;
  });
  const maxContentW = Math.max(200, ...rowWidths);

  // Place nodes initially relative to content origin (x = 0..maxContentW), then compute exact left/right overhang.
  const draftNodes: PlacedGraphNode[] = [];
  const firstLayer = rows[0]?.layer ?? 0;
  let curY = 24 + (archAboveByLayer.get(firstLayer) ?? 0);
  rows.forEach((row, rIdx) => {
    const rowH = Math.max(30, ...row.items.map((s) => meta.get(s.id)?.h ?? 30));
    const contentW = rowWidths[rIdx] ?? 0;
    let sx = Math.round((maxContentW - contentW) / 2);
    const cy = curY + rowH / 2;
    row.items.forEach((s, col) => {
      const m = meta.get(s.id) ?? {
        lines: [`#${s.id}`],
        full: `#${s.id}`,
        w: 96,
        h: 30,
      };
      const loopSide: 'left' | 'right' | 'top' =
        col === 0 ? 'left' : col === row.items.length - 1 ? 'right' : 'top';
      draftNodes.push({
        id: s.id,
        initial: s.initial,
        layer: row.layer,
        col,
        lines: m.lines,
        full: m.full,
        x: sx + m.w / 2,
        y: cy,
        w: m.w,
        h: m.h,
        loopSide,
      });
      sx += m.w + colGapX;
    });
    const nextRow = rows[rIdx + 1];
    if (nextRow) {
      const belowArch = archBelowByLayer.get(row.layer) ?? 0;
      const aboveArch = archAboveByLayer.get(nextRow.layer) ?? 0;
      const gapY = Math.max(baseRowGapY, 28 + belowArch + aboveArch);
      curY += rowH + gapY;
    } else {
      curY += rowH;
    }
  });

  // Compute exact horizontal margins needed for initial arrows, self-loops, outer back-edges, multi-layer rails, and null exits.
  const draftById = new Map(draftNodes.map((n) => [n.id, n]));
  const traceIds = new Set(
    (data.traces ?? []).flatMap((t) => t.states.filter((id): id is number => typeof id === 'number')),
  );
  const minNodeLeft = draftNodes.length ? Math.min(...draftNodes.map((n) => n.x - n.w / 2)) : 0;
  const maxNodeRight = draftNodes.length ? Math.max(...draftNodes.map((n) => n.x + n.w / 2)) : maxContentW;
  let minExtentX = 0;
  let maxExtentX = maxContentW;
  for (const n of draftNodes) {
    const left = n.x - n.w / 2;
    const right = n.x + n.w / 2;
    if (n.initial) minExtentX = Math.min(minExtentX, left - 26);
    if (traceIds.has(n.id) && n.w < 140) minExtentX = Math.min(minExtentX, left - 96);
    if (selfLoopIds.has(n.id)) {
      if (n.loopSide === 'left') minExtentX = Math.min(minExtentX, left - 64);
      else if (n.loopSide === 'right') maxExtentX = Math.max(maxExtentX, right + 64);
    }
    if (hasNullExit) {
      maxExtentX = Math.max(maxExtentX, right + 196);
    }
  }
  // Count multi-layer rails per side and blocked channels per gap using the shared router's exact side rule.
  const {
    left: leftMultiCount,
    right: rightMultiCount,
    gapChannels,
  } = countMultiLayerRails(draftNodes, edges, maxContentW, 0);
  // Expand any inter-row gap carrying many blocked-endpoint channels so channels stay comfortably spaced inside it.
  if (gapChannels.size > 0) {
    let extraY = 0;
    const rowLayerOrder = rows.map((r) => r.layer);
    const extraByLayer = new Map<number, number>();
    for (let i = 0; i < rowLayerOrder.length; i++) {
      const layer = rowLayerOrder[i] as number;
      extraByLayer.set(layer, extraY);
      const nextLayer = rowLayerOrder[i + 1];
      if (nextLayer !== undefined) {
        const gk = layer < nextLayer ? `${layer}:${nextLayer}` : `${nextLayer}:${layer}`;
        const cCount = gapChannels.get(gk) ?? 0;
        if (cCount > 4) extraY += (cCount - 4) * 10;
      }
    }
    if (extraY > 0) {
      for (const n of draftNodes) {
        n.y += extraByLayer.get(n.layer) ?? 0;
      }
      curY += extraY;
    }
  }
  for (const e of edges) {
    if (e.from === e.to) continue;
    const a = draftById.get(e.from);
    const b = draftById.get(e.to);
    if (!a || !b) continue;
    if (a.layer - b.layer === 1 && Math.abs(b.x - a.x) <= 40) {
      const rowA = draftNodes.filter((n) => n.layer === a.layer);
      const rowB = draftNodes.filter((n) => n.layer === b.layer);
      const rightOpen =
        !rowA.some((n) => n.id !== a.id && n.x > a.x) && !rowB.some((n) => n.id !== b.id && n.x > b.x);
      const leftOpen =
        !rowA.some((n) => n.id !== a.id && n.x < a.x) && !rowB.some((n) => n.id !== b.id && n.x < b.x);
      if (rightOpen && rightMultiCount === 0) {
        maxExtentX = Math.max(maxExtentX, Math.max(a.x + a.w / 2, b.x + b.w / 2) + 108);
      } else if (leftOpen && leftMultiCount === 0) {
        minExtentX = Math.min(minExtentX, Math.min(a.x - a.w / 2, b.x - b.w / 2) - 108);
      }
    }
  }
  const maxSideRails = Math.max(leftMultiCount, rightMultiCount);
  // Keep multi-layer rails at least 12 px apart even on dense graphs.
  const railStep = maxSideRails > 8 ? 12 : maxSideRails > 4 ? 14 : 22;
  const baseClearance = railStep < 22 ? 24 : 36;
  if (leftMultiCount > 0) {
    minExtentX = Math.min(minExtentX, minNodeLeft - (baseClearance + (leftMultiCount - 1) * railStep + 24));
  }
  if (rightMultiCount > 0) {
    maxExtentX = Math.max(maxExtentX, maxNodeRight + (baseClearance + (rightMultiCount - 1) * railStep + 24));
  }

  const leftMargin = Math.max(24, Math.ceil(-minExtentX));
  const rightMargin = Math.max(24, Math.ceil(maxExtentX - maxContentW));
  const bodyW = leftMargin + maxContentW + rightMargin;
  const nodes: PlacedGraphNode[] = draftNodes.map((n) => ({
    ...n,
    x: n.x + leftMargin,
  }));

  const lastLayer = rows[rows.length - 1]?.layer ?? 0;
  const botPad = 14 + (archBelowByLayer.get(lastLayer) ?? 0);
  const bodyH = Math.max(120, curY + botPad);
  return {
    tooManyToDraw: false,
    bodyW,
    bodyH,
    nodes,
    edges,
    leftMargin,
    rightMargin,
    railStep,
  };
}

/** Compact action label for a graph edge (`lease_lock.release, tick` -> `release, tick`).
    Preserves module qualifiers when stripping them would make two distinct actions collide. */
export function formatEdgeActions(actions: string[], maxItems = 2): string {
  const distinct = [...new Set(actions)];
  const shortCounts = new Map<string, number>();
  for (const action of distinct) {
    const s = shortAction(action);
    shortCounts.set(s, (shortCounts.get(s) ?? 0) + 1);
  }
  const labels = distinct.map((action) => {
    const s = shortAction(action);
    return (shortCounts.get(s) ?? 0) > 1 ? action : s;
  });
  if (labels.length <= maxItems) return labels.join(', ');
  return `${labels.slice(0, maxItems).join(', ')} +${labels.length - maxItems}`;
}

type PathSeg =
  | { kind: 'L'; x0: number; y0: number; x1: number; y1: number; len: number }
  | {
      kind: 'Q';
      x0: number;
      y0: number;
      cx: number;
      cy: number;
      x1: number;
      y1: number;
      len: number;
    }
  | {
      kind: 'C';
      x0: number;
      y0: number;
      cx1: number;
      cy1: number;
      cx2: number;
      cy2: number;
      x1: number;
      y1: number;
      len: number;
    };

function evalSeg(seg: PathSeg, u: number): { x: number; y: number; tx: number; ty: number } {
  if (seg.kind === 'L') {
    return {
      x: seg.x0 + (seg.x1 - seg.x0) * u,
      y: seg.y0 + (seg.y1 - seg.y0) * u,
      tx: seg.x1 - seg.x0,
      ty: seg.y1 - seg.y0,
    };
  }
  if (seg.kind === 'Q') {
    const m = 1 - u;
    return {
      x: m * m * seg.x0 + 2 * m * u * seg.cx + u * u * seg.x1,
      y: m * m * seg.y0 + 2 * m * u * seg.cy + u * u * seg.y1,
      tx: 2 * m * (seg.cx - seg.x0) + 2 * u * (seg.x1 - seg.cx),
      ty: 2 * m * (seg.cy - seg.y0) + 2 * u * (seg.y1 - seg.cy),
    };
  }
  const m = 1 - u;
  return {
    x: m * m * m * seg.x0 + 3 * m * m * u * seg.cx1 + 3 * m * u * u * seg.cx2 + u * u * u * seg.x1,
    y: m * m * m * seg.y0 + 3 * m * m * u * seg.cy1 + 3 * m * u * u * seg.cy2 + u * u * u * seg.y1,
    tx: 3 * m * m * (seg.cx1 - seg.x0) + 6 * m * u * (seg.cx2 - seg.cx1) + 3 * u * u * (seg.x1 - seg.cx2),
    ty: 3 * m * m * (seg.cy1 - seg.y0) + 6 * m * u * (seg.cy2 - seg.cy1) + 3 * u * u * (seg.y1 - seg.cy2),
  };
}

function approxSegLen(seg: PathSeg): number {
  if (seg.kind === 'L') return Math.hypot(seg.x1 - seg.x0, seg.y1 - seg.y0);
  const steps = 16;
  let total = 0;
  let prev = evalSeg(seg, 0);
  for (let i = 1; i <= steps; i++) {
    const cur = evalSeg(seg, i / steps);
    total += Math.hypot(cur.x - prev.x, cur.y - prev.y);
    prev = cur;
  }
  return total;
}

function parseSvgPath(d: string): PathSeg[] {
  const tokens = d.match(/[MLQC]|-?\d*\.?\d+(?:e[-+]?\d+)?/gi) ?? [];
  const segs: PathSeg[] = [];
  let i = 0;
  let x = 0;
  let y = 0;
  let cmd = '';
  const num = () => Number(tokens[i++] ?? 0);
  while (i < tokens.length) {
    const tok = tokens[i] as string;
    if (/^[MLQC]$/i.test(tok)) {
      cmd = tok.toUpperCase();
      i++;
    }
    if (cmd === 'M') {
      x = num();
      y = num();
      cmd = 'L';
    } else if (cmd === 'L') {
      const x1 = num();
      const y1 = num();
      const seg: PathSeg = { kind: 'L', x0: x, y0: y, x1, y1, len: 0 };
      seg.len = approxSegLen(seg);
      segs.push(seg);
      x = x1;
      y = y1;
    } else if (cmd === 'Q') {
      const cx = num();
      const cy = num();
      const x1 = num();
      const y1 = num();
      const seg: PathSeg = { kind: 'Q', x0: x, y0: y, cx, cy, x1, y1, len: 0 };
      seg.len = approxSegLen(seg);
      segs.push(seg);
      x = x1;
      y = y1;
    } else if (cmd === 'C') {
      const cx1 = num();
      const cy1 = num();
      const cx2 = num();
      const cy2 = num();
      const x1 = num();
      const y1 = num();
      const seg: PathSeg = {
        kind: 'C',
        x0: x,
        y0: y,
        cx1,
        cy1,
        cx2,
        cy2,
        x1,
        y1,
        len: 0,
      };
      seg.len = approxSegLen(seg);
      segs.push(seg);
      x = x1;
      y = y1;
    } else {
      break;
    }
  }
  return segs;
}

/** Evaluates an SVG path (`M`/`L`/`Q`/`C`) at normalized arc-length fraction `t` in `[0, 1]`. */
export function evalSvgPathAt(d: string, t: number): { x: number; y: number; tx: number; ty: number } {
  const segs = parseSvgPath(d);
  if (!segs.length) return { x: 0, y: 0, tx: 1, ty: 0 };
  const total = segs.reduce((sum, s) => sum + s.len, 0);
  const clamped = Math.max(0, Math.min(1, t));
  if (total <= 1e-6) return evalSeg(segs[0] as PathSeg, clamped);
  const target = clamped * total;
  let acc = 0;
  for (const seg of segs) {
    if (acc + seg.len >= target || seg === segs[segs.length - 1]) {
      const u = seg.len > 1e-6 ? Math.max(0, Math.min(1, (target - acc) / seg.len)) : 0;
      return evalSeg(seg, u);
    }
    acc += seg.len;
  }
  return evalSeg(segs[segs.length - 1] as PathSeg, 1);
}

/** Samples `count` evenly spaced points along an SVG path between `tMin` and `tMax`. */
export function sampleSvgPath(d: string, count = 50, tMin = 0.04, tMax = 0.96): { x: number; y: number }[] {
  const segs = parseSvgPath(d);
  if (!segs.length) return [];
  const total = segs.reduce((sum, s) => sum + s.len, 0);
  const out: { x: number; y: number }[] = [];
  for (let i = 0; i < count; i++) {
    const t = count === 1 ? (tMin + tMax) / 2 : tMin + ((tMax - tMin) * i) / (count - 1);
    const target = t * total;
    let acc = 0;
    let pt = evalSeg(segs[segs.length - 1] as PathSeg, 1);
    for (const seg of segs) {
      if (acc + seg.len >= target || seg === segs[segs.length - 1]) {
        const u = seg.len > 1e-6 ? Math.max(0, Math.min(1, (target - acc) / seg.len)) : 0;
        pt = evalSeg(seg, u);
        break;
      }
      acc += seg.len;
    }
    out.push({ x: pt.x, y: pt.y });
  }
  return out;
}

/** Samples every segment of an SVG path at most `maxStepPx` apart so no box can sit between two samples. */
export function sampleSvgPathDense(d: string, maxStepPx = 4): { x: number; y: number }[] {
  const segs = parseSvgPath(d);
  if (!segs.length) return [];
  const out: { x: number; y: number }[] = [];
  for (let si = 0; si < segs.length; si++) {
    const seg = segs[si] as PathSeg;
    const steps = Math.max(6, Math.ceil(seg.len / Math.max(1, maxStepPx)));
    const startK = si === 0 ? 0 : 1;
    for (let k = startK; k <= steps; k++) {
      const pt = evalSeg(seg, k / steps);
      out.push({ x: pt.x, y: pt.y });
    }
  }
  return out;
}

/** Extracts all straight vertical line segments (`L`) of length `>= minLen` from an SVG path. */
export function extractVerticalSegments(d: string, minLen = 20): { x: number; y0: number; y1: number }[] {
  const out: { x: number; y0: number; y1: number }[] = [];
  for (const seg of parseSvgPath(d)) {
    if (seg.kind !== 'L') continue;
    if (Math.abs(seg.x1 - seg.x0) < 0.8 && Math.abs(seg.y1 - seg.y0) >= minLen) {
      out.push({
        x: (seg.x0 + seg.x1) / 2,
        y0: Math.min(seg.y0, seg.y1),
        y1: Math.max(seg.y0, seg.y1),
      });
    }
  }
  return out;
}
