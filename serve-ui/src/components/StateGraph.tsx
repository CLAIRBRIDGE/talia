// Observed concrete State graph canvas sheet (`Add view -> State graph`): renders `POST /api/graph` responses
// with optional trace overlay (including lasso loops and `null` out-of-graph witness exits).
import { type MouseEvent, useEffect, useId, useRef, useState } from 'react';
import { count } from '../format';
import { formatBytes, shortAction } from '../refinement';
import { boxToPathDistance, type RoutedEdgeGeom, routeLayeredEdges } from '../sheetRouter';
import {
  buildTraceOverlay,
  type CollapsedGraphEdge,
  evalSvgPathAt,
  formatEdgeActions,
  graphOmittedSentence,
  isGraphOmitted,
  layoutStateGraph,
  MAX_DRAWN_GRAPH_STATES,
  type PlacedGraphNode,
  reducedBannerText,
  sampleSvgPath,
  sampleSvgPathDense,
  type StateGraphLayout,
  type TraceOverlay,
  traceOmittedReasonText,
} from '../stateGraph';
import {
  type CanvasFields,
  currentJob,
  currentReport,
  currentRun,
  goToStep,
  runCheck,
  type StateGraphEntry,
  setScenario,
  stateGraphEntryOf,
  stepIndex,
  viewId,
} from '../store';
import type { StateGraphData } from '../types';
import { useSheetReadout } from '../sheetReadout';
import type { CanvasContent } from './Machines';

const EMPTY_W = 540;
const EMPTY_H = 126;

export type EdgeGeometry = RoutedEdgeGeom;

export type LabelBox = {
  x: number;
  y: number;
  w: number;
  h: number;
};

export type PlacedEdgeLabel = {
  lx: number;
  ly: number;
  anchor: 'start' | 'middle' | 'end';
  box: LabelBox;
};

/** Computes the approximate SVG bounding box of an 11px monospace edge label. */
export function edgeLabelBox(
  lx: number,
  ly: number,
  anchor: 'start' | 'middle' | 'end',
  text: string,
  fontSize = 11,
): LabelBox {
  const chW = fontSize * 0.64;
  const w = Math.max(12, Math.ceil(text.length * chW) + 4);
  const h = Math.ceil(fontSize * 1.25);
  const x = anchor === 'start' ? lx - 2 : anchor === 'end' ? lx - w + 2 : lx - w / 2;
  const y = ly - fontSize;
  return { x, y, w, h };
}

function boxesOverlap(a: LabelBox, b: LabelBox, pad = 2): boolean {
  return a.x - pad < b.x + b.w && a.x + a.w + pad > b.x && a.y - pad < b.y + b.h && a.y + a.h + pad > b.y;
}

/** Computes geometries for every edge in `layout` via the shared box-avoiding layered router. */
export function computeGraphEdgeGeometries(
  layout: StateGraphLayout,
): { edge: CollapsedGraphEdge; geom: EdgeGeometry }[] {
  const contentW = Math.max(200, layout.bodyW - layout.leftMargin - layout.rightMargin);
  return routeLayeredEdges(layout.nodes, layout.edges, {
    contentW,
    leftOffset: layout.leftMargin,
    railStep: layout.railStep,
    allowOuterAdjacentUp: true,
  });
}

export type PlacedStepLabel = {
  lx: number;
  ly: number;
  anchor: 'start' | 'middle' | 'end';
  text: string;
  box: LabelBox;
};

export function stepLabelText(steps: number[], isLoopStart: boolean): string {
  return `${isLoopStart ? '↺ ' : ''}step ${steps.slice(0, 3).join(',')}${steps.length > 3 ? '…' : ''}`;
}

function pointInBox(pt: { x: number; y: number }, box: LabelBox, pad = 3): boolean {
  return (
    pt.x >= box.x - pad && pt.x <= box.x + box.w + pad && pt.y >= box.y - pad && pt.y <= box.y + box.h + pad
  );
}

/** Places every trace step label clear of all edge paths, state boxes, start/null arrows, and other step labels. */
export function resolveStepLabels(
  layout: StateGraphLayout,
  overlay: TraceOverlay | null,
  geoms: { edge: CollapsedGraphEdge; geom: EdgeGeometry }[],
): Map<number, PlacedStepLabel> {
  const placed = new Map<number, PlacedStepLabel>();
  if (!overlay) return placed;

  const nodeBoxes: LabelBox[] = layout.nodes.map((n) => ({
    x: n.x - n.w / 2,
    y: n.y - n.h / 2,
    w: n.w,
    h: n.h,
  }));
  const arrowBoxes: LabelBox[] = [];
  for (const n of layout.nodes) {
    if (n.initial) {
      arrowBoxes.push({ x: n.x - n.w / 2 - 24, y: n.y - 6, w: 24, h: 12 });
    }
  }
  if (overlay.nullExit) {
    const from = layout.nodes.find((n) => n.id === overlay.nullExit?.fromId);
    if (from) {
      arrowBoxes.push({
        x: from.x + from.w / 2,
        y: from.y - 16,
        w: 180,
        h: 32,
      });
    }
  }

  const edgeSamples = geoms.flatMap(({ geom }) => sampleSvgPath(geom.d, 80, 0, 1));
  const placedBoxes: LabelBox[] = [];

  for (const node of layout.nodes) {
    const steps = overlay.visitedSteps.get(node.id);
    if (!steps?.length) continue;
    const text = stepLabelText(steps, overlay.loopStartId === node.id);
    const leftEdge = node.x - node.w / 2;
    const rightEdge = node.x + node.w / 2;
    const topEdge = node.y - node.h / 2;
    const botEdge = node.y + node.h / 2;

    const candidates: {
      lx: number;
      ly: number;
      anchor: 'start' | 'middle' | 'end';
    }[] = [
      { lx: leftEdge + 2, ly: topEdge - 5, anchor: 'start' },
      { lx: rightEdge - 2, ly: topEdge - 5, anchor: 'end' },
      { lx: node.x, ly: topEdge - 5, anchor: 'middle' },
      { lx: leftEdge - 8, ly: node.y + 4, anchor: 'end' },
      { lx: rightEdge + 8, ly: node.y + 4, anchor: 'start' },
      { lx: leftEdge - 6, ly: topEdge - 5, anchor: 'end' },
      { lx: rightEdge + 6, ly: topEdge - 5, anchor: 'start' },
      { lx: leftEdge + 2, ly: botEdge + 15, anchor: 'start' },
      { lx: rightEdge - 2, ly: botEdge + 15, anchor: 'end' },
      { lx: node.x, ly: botEdge + 15, anchor: 'middle' },
      { lx: leftEdge - 6, ly: botEdge + 15, anchor: 'end' },
      { lx: rightEdge + 6, ly: botEdge + 15, anchor: 'start' },
      { lx: leftEdge - 14, ly: node.y - 8, anchor: 'end' },
      { lx: rightEdge + 14, ly: node.y - 8, anchor: 'start' },
      { lx: leftEdge - 14, ly: node.y + 16, anchor: 'end' },
      { lx: rightEdge + 14, ly: node.y + 16, anchor: 'start' },
      { lx: leftEdge + 2, ly: topEdge - 19, anchor: 'start' },
      { lx: rightEdge - 2, ly: topEdge - 19, anchor: 'end' },
      { lx: node.x, ly: topEdge - 19, anchor: 'middle' },
      { lx: leftEdge + 2, ly: botEdge + 29, anchor: 'start' },
      { lx: rightEdge - 2, ly: botEdge + 29, anchor: 'end' },
      { lx: node.x, ly: botEdge + 29, anchor: 'middle' },
      { lx: node.x, ly: topEdge - 33, anchor: 'middle' },
      { lx: node.x, ly: botEdge + 43, anchor: 'middle' },
    ];

    let best: PlacedStepLabel | null = null;
    let bestScore = Number.POSITIVE_INFINITY;

    for (const cand of candidates) {
      const box = edgeLabelBox(cand.lx, cand.ly, cand.anchor, text, 11);
      const outOfBounds = box.x < 1 || box.x + box.w > layout.bodyW - 1 ? 1 : 0;
      const pathHits = edgeSamples.filter((pt) => pointInBox(pt, box, 3)).length;
      const boxHits =
        nodeBoxes.filter((b) => boxesOverlap(box, b, 2)).length +
        arrowBoxes.filter((b) => boxesOverlap(box, b, 2)).length +
        placedBoxes.filter((b) => boxesOverlap(box, b, 2)).length;
      if (outOfBounds === 0 && pathHits === 0 && boxHits === 0) {
        best = { ...cand, text, box };
        break;
      }
      const score = boxHits * 10000 + pathHits * 1000 + outOfBounds * 500;
      if (score < bestScore) {
        bestScore = score;
        best = { ...cand, text, box };
      }
    }

    if (best) {
      placed.set(node.id, best);
      placedBoxes.push(best.box);
    }
  }

  return placed;
}

/** Places visible edge labels deterministically so no two visible labels overlap each other, any state box, or any step label,
    and every placed label stays within 12 px of its own path and nearer to its own path than to any other drawn path. */
export function resolveEdgeLabels(
  items: {
    key: string;
    from: number;
    to: number;
    geom: EdgeGeometry;
    text: string;
    priority?: number;
    /** True only for the single edge currently hovered, focused, or pinned (all other wires are dimmed). */
    active?: boolean;
  }[],
  nodes: PlacedGraphNode[],
  traceVisitedIds?: { has(id: number): boolean },
  stepLabelBoxes?: LabelBox[],
  allEdges?: { key: string; geom: EdgeGeometry }[],
): Map<string, PlacedEdgeLabel> {
  const placed = new Map<string, PlacedEdgeLabel>();
  const placedBoxes: LabelBox[] = [];
  const nodeBoxes: LabelBox[] = [
    ...nodes.map((n) => {
      const topExtra = !stepLabelBoxes && traceVisitedIds?.has(n.id) ? 16 : 0;
      return {
        x: n.x - n.w / 2,
        y: n.y - n.h / 2 - topExtra,
        w: n.w,
        h: n.h + topExtra,
      };
    }),
    ...(stepLabelBoxes ?? []),
  ];

  const allPaths = new Map<string, { x: number; y: number }[]>();
  for (const e of allEdges ?? items) {
    allPaths.set(e.key, sampleSvgPathDense(e.geom.d, 2));
  }

  const ordered = [...items].sort((a, b) => (b.priority ?? 0) - (a.priority ?? 0));

  for (const item of ordered) {
    const ownPts = allPaths.get(item.key) ?? sampleSvgPathDense(item.geom.d, 2);
    const candidates: {
      lx: number;
      ly: number;
      anchor: 'start' | 'middle' | 'end';
    }[] = [{ lx: item.geom.lx, ly: item.geom.ly, anchor: item.geom.anchor }];

    if (item.from === item.to) {
      for (const dy of [-4, 4, -10, 10, -14, 14]) {
        candidates.push({
          lx: item.geom.lx,
          ly: item.geom.ly + dy,
          anchor: item.geom.anchor,
        });
      }
      for (const t of [0.25, 0.5, 0.75]) {
        const pt = evalSvgPathAt(item.geom.d, t);
        candidates.push(
          { lx: pt.x + 6, ly: pt.y + 3, anchor: 'start' },
          { lx: pt.x - 6, ly: pt.y + 3, anchor: 'end' },
          { lx: pt.x, ly: pt.y - 4, anchor: 'middle' },
          { lx: pt.x, ly: pt.y + 14, anchor: 'middle' },
        );
      }
    } else {
      const ts = [0.28, 0.22, 0.36, 0.5, 0.44, 0.16, 0.62, 0.72, 0.08, 0.12, 0.84, 0.92];
      for (const t of ts) {
        const pt = evalSvgPathAt(item.geom.d, t);
        const len = Math.hypot(pt.tx, pt.ty) || 1;
        const nx = -pt.ty / len;
        const ny = pt.tx / len;
        const sides: {
          lx: number;
          ly: number;
          anchor: 'start' | 'middle' | 'end';
        }[] = [
          { lx: pt.x + 6, ly: pt.y + 3, anchor: 'start' },
          { lx: pt.x - 6, ly: pt.y + 3, anchor: 'end' },
          { lx: pt.x + 8, ly: pt.y + 3, anchor: 'start' },
          { lx: pt.x - 8, ly: pt.y + 3, anchor: 'end' },
          { lx: pt.x + 11, ly: pt.y + 3, anchor: 'start' },
          { lx: pt.x - 11, ly: pt.y + 3, anchor: 'end' },
          { lx: pt.x, ly: pt.y - 6, anchor: 'middle' },
          { lx: pt.x, ly: pt.y - 8, anchor: 'middle' },
          { lx: pt.x, ly: pt.y + 15, anchor: 'middle' },
          { lx: pt.x, ly: pt.y + 17, anchor: 'middle' },
          {
            lx: pt.x + nx * 10,
            ly: pt.y + ny * 10 + 3,
            anchor: nx > 0.25 ? 'start' : nx < -0.25 ? 'end' : 'middle',
          },
          {
            lx: pt.x - nx * 10,
            ly: pt.y - ny * 10 + 3,
            anchor: -nx > 0.25 ? 'start' : -nx < -0.25 ? 'end' : 'middle',
          },
          { lx: pt.x + 6, ly: pt.y - 6, anchor: 'start' },
          { lx: pt.x - 6, ly: pt.y - 6, anchor: 'end' },
          { lx: pt.x + 6, ly: pt.y + 15, anchor: 'start' },
          { lx: pt.x - 6, ly: pt.y + 15, anchor: 'end' },
        ];
        candidates.push(...sides);
      }
    }

    let best: PlacedEdgeLabel | null = null;
    let bestScore = Number.POSITIVE_INFINITY;
    // Fallback for a single actively hovered/focused edge (priority >= 3) when neighboring dimmed wires crowd
    // every side (e.g. an interior parallel rail): still stay strictly clear of its own lit wire and every box,
    // and rely on the var(--paper) halo to separate the label from the 14%-opacity dimmed wires behind it.
    let activeFallback: PlacedEdgeLabel | null = null;
    let activeFallbackScore = Number.POSITIVE_INFINITY;

    for (const cand of candidates) {
      const box = edgeLabelBox(cand.lx, cand.ly, cand.anchor, item.text);
      if (placedBoxes.some((b) => boxesOverlap(box, b, 2))) continue;
      if (nodeBoxes.some((b) => boxesOverlap(box, b, 2))) continue;
      const ownDist = boxToPathDistance(box, ownPts);
      // Keep every shown label strictly clear of its own wire (gap 2..12 px, never sitting on the stroke).
      if (ownDist < 2 || ownDist > 12) continue;

      let nearestOther = Number.POSITIVE_INFINITY;
      for (const [k, pts] of allPaths) {
        if (k === item.key) continue;
        const d = boxToPathDistance(box, pts);
        if (d < nearestOther) nearestOther = d;
      }

      if (item.active) {
        const fbScore = Math.abs(ownDist - 4) * 1.8 - Math.min(20, nearestOther) * 0.6;
        if (fbScore < activeFallbackScore) {
          activeFallbackScore = fbScore;
          activeFallback = { ...cand, box };
        }
      }

      if (nearestOther < 2 || ownDist >= nearestOther) continue;

      const margin = Number.isFinite(nearestOther) ? Math.min(40, nearestOther - ownDist) : 0;
      const score = Math.abs(ownDist - 4) * 1.8 - margin * 0.5;
      if (score < bestScore) {
        bestScore = score;
        best = { ...cand, box };
      }
    }

    const chosen = best ?? activeFallback;
    if (chosen) {
      placed.set(item.key, chosen);
      placedBoxes.push(chosen.box);
    }
  }

  return placed;
}

type GraphFocus = { kind: 'node'; id: number } | { kind: 'edge'; key: string } | null;

function pointToSegDist(
  pt: { x: number; y: number },
  a: { x: number; y: number },
  b: { x: number; y: number },
): number {
  const dx = b.x - a.x;
  const dy = b.y - a.y;
  const lenSq = dx * dx + dy * dy;
  if (lenSq <= 1e-6) return Math.hypot(pt.x - a.x, pt.y - a.y);
  const t = Math.max(0, Math.min(1, ((pt.x - a.x) * dx + (pt.y - a.y) * dy) / lenSq));
  return Math.hypot(pt.x - (a.x + t * dx), pt.y - (a.y + t * dy));
}

/** Resolves the geometrically nearest edge path to `pt` in body SVG coordinates (within `maxDist`),
    so overlapping 8 px hit strokes at a crossing always pick the nearest wire deterministically. */
export function nearestEdgeKey(
  pt: { x: number; y: number },
  paths: { key: string; pts: { x: number; y: number }[] }[],
  maxDist = 8,
): string | null {
  let bestKey: string | null = null;
  let bestDist = maxDist;
  for (const item of paths) {
    const { pts } = item;
    for (let i = 0; i < pts.length; i++) {
      const d =
        i + 1 < pts.length
          ? pointToSegDist(pt, pts[i]!, pts[i + 1]!)
          : Math.hypot(pt.x - pts[i]!.x, pt.y - pts[i]!.y);
      if (d < bestDist) {
        bestDist = d;
        bestKey = item.key;
      }
    }
  }
  return bestKey;
}

function reducedReadoutSuffix(reduced?: string | null): string {
  if (!reduced) return '';
  return reduced === 'symmetric'
    ? ' (each state stands for a symmetric group)'
    : ' (each state stands for a group)';
}

/** Formats the readout sentence for one focused State graph arrow, naming full source/target state values
    and every merged action carried by that arrow. */
export function formatEdgeReadout(
  edge: CollapsedGraphEdge,
  fromNode: PlacedGraphNode | undefined,
  toNode: PlacedGraphNode | undefined,
  isLoopBack: boolean,
  reduced?: string | null,
): string {
  const fromText = fromNode ? fromNode.full : `#${edge.from}`;
  const toText = toNode ? toNode.full : `#${edge.to}`;
  const allActions = formatEdgeActions(edge.actions, edge.actions.length);
  return `${fromText} → ${toText} — ${allActions}${isLoopBack ? ' (loop back)' : ''}${reducedReadoutSuffix(reduced)}`;
}

export function StateGraphBodySvg({
  runId,
  layout,
  overlay,
  traceTone,
  activeTraceStep,
  canScrubTrace,
  reduced,
  y,
  markerBase,
}: {
  runId: number;
  layout: StateGraphLayout;
  overlay: TraceOverlay | null;
  traceTone: 'bad' | 'info';
  activeTraceStep: number;
  canScrubTrace: boolean;
  reduced?: string | null;
  y: number;
  markerBase: string;
}) {
  const [hovered, setHovered] = useState<GraphFocus>(null);
  const [pinned, setPinned] = useState<GraphFocus>(null);
  const bodyRef = useRef<SVGGElement>(null);

  useEffect(() => {
    if (!pinned) return;
    const onKey = (ev: KeyboardEvent) => {
      if (ev.key === 'Escape') {
        setPinned(null);
        setHovered(null);
      }
    };
    const onDocClick = (ev: Event) => {
      const target = ev.target as Element | null;
      if (target && !target.closest('#canvas')) return;
      if (target?.closest('.phone-readout, .phone-jump')) return;
      setPinned(null);
      setHovered(null);
    };
    window.addEventListener('keydown', onKey);
    window.addEventListener('click', onDocClick);
    return () => {
      window.removeEventListener('keydown', onKey);
      window.removeEventListener('click', onDocClick);
    };
  }, [pinned]);

  const active = hovered ?? pinned;
  const activeId = active?.kind === 'node' ? active.id : null;
  const activeEdgeKey = active?.kind === 'edge' ? active.key : null;
  const byId = new Map(layout.nodes.map((n) => [n.id, n]));

  const traceColor = traceTone === 'bad' ? 'var(--violation)' : 'var(--mark-ink)';
  const traceSoft = traceTone === 'bad' ? 'var(--violation-soft)' : 'var(--mark)';
  const traceMarker = traceTone === 'bad' ? 'bad' : 'trace';

  const activeNode = activeId !== null ? byId.get(activeId) : null;
  const currentStepStateId =
    overlay && activeTraceStep >= 0 && typeof overlay.states[activeTraceStep] === 'number'
      ? (overlay.states[activeTraceStep] as number)
      : null;

  const edgesHidden = layout.edges.length > 14;
  const allNullTrace = Boolean(
    overlay && overlay.visitedSteps.size === 0 && overlay.states.some((st) => st === null),
  );

  // Precompute edge geometries and visibility BEFORE building the readout so the hidden-arrow count is exact.
  const edgeGeoms = computeGraphEdgeGeometries(layout);
  const computedEdges = edgeGeoms.map(({ edge, geom }) => {
    const onTrace = Boolean(overlay?.traversedEdges.has(edge.key));
    const isLoopBack = overlay?.loopBackEdgeKey === edge.key;
    const label = `${isLoopBack ? '↺ ' : ''}${formatEdgeActions(edge.actions, 2)}`;
    const showLabel = onTrace || activeId === edge.from || activeEdgeKey === edge.key || !edgesHidden;
    return { edge, geom, onTrace, isLoopBack, label, showLabel };
  });
  const activeEdgeItem = activeEdgeKey
    ? (computedEdges.find(({ edge }) => edge.key === activeEdgeKey) ?? null)
    : null;
  const sampledPaths = computedEdges.map(({ edge, geom }) => ({
    key: edge.key,
    pts: sampleSvgPathDense(geom.d, 4),
  }));

  const resolveNearestEdge = (ev: MouseEvent<SVGElement>, fallbackKey: string): string => {
    const gEl = bodyRef.current;
    const ctm = gEl?.getScreenCTM?.();
    if (!ctm || typeof DOMPoint !== 'function') return fallbackKey;
    try {
      const local = new DOMPoint(ev.clientX, ev.clientY).matrixTransform(ctm.inverse());
      return nearestEdgeKey({ x: local.x, y: local.y }, sampledPaths, 8) ?? fallbackKey;
    } catch {
      return fallbackKey;
    }
  };

  const toggleNode = (id: number) =>
    setPinned((p) => (p?.kind === 'node' && p.id === id ? null : { kind: 'node', id }));
  const toggleEdge = (key: string) =>
    setPinned((p) => (p?.kind === 'edge' && p.key === key ? null : { kind: 'edge', key }));

  const outEdgesByFrom = new Map<number, string[]>();
  for (const { edge } of computedEdges) {
    const list = outEdgesByFrom.get(edge.from) ?? [];
    list.push(edge.key);
    outEdgesByFrom.set(edge.from, list);
  }
  const focusGraphEdge = (key: string) => {
    const el = bodyRef.current?.querySelector<SVGElement>(`[data-sg-edge="${CSS.escape(key)}"]`);
    el?.focus();
  };
  const focusGraphState = (id: number) => {
    const el = bodyRef.current?.querySelector<SVGElement>(`[data-sg-state="${id}"]`);
    el?.focus();
  };

  const resolvedStepLabels = resolveStepLabels(layout, overlay, edgeGeoms);
  const stepLabelBoxes = [...resolvedStepLabels.values()].map((item) => item.box);

  const visibleLabelItems = computedEdges
    .filter((item) => item.showLabel)
    .map((item) => ({
      key: item.edge.key,
      from: item.edge.from,
      to: item.edge.to,
      geom: item.geom,
      text: item.label,
      priority: activeEdgeKey === item.edge.key ? 3 : item.onTrace ? 2 : activeId === item.edge.from ? 1 : 0,
      active: activeEdgeKey === item.edge.key,
    }));
  const resolvedLabels = resolveEdgeLabels(
    visibleLabelItems,
    layout.nodes,
    overlay?.visitedSteps,
    stepLabelBoxes,
    computedEdges.map(({ edge, geom }) => ({ key: edge.key, geom })),
  );

  const totalArrows = computedEdges.length;
  const hiddenArrows = computedEdges.filter((item) => !resolvedLabels.has(item.edge.key)).length;
  const hiddenSuffix =
    hiddenArrows > 0
      ? ` Labels of ${hiddenArrows} of ${totalArrows} arrows are hidden — hover or click a state or arrow.`
      : '';

  const reducedSuffix = reducedReadoutSuffix(reduced);
  const readout = activeEdgeItem
    ? formatEdgeReadout(
        activeEdgeItem.edge,
        byId.get(activeEdgeItem.edge.from),
        byId.get(activeEdgeItem.edge.to),
        activeEdgeItem.isLoopBack,
        reduced,
      )
    : activeNode
      ? (() => {
          const out = layout.edges.filter((e) => e.from === activeNode.id);
          const steps = overlay?.visitedSteps.get(activeNode.id);
          const stepPart = steps?.length ? ` [trace step ${steps.join(', ')}]` : '';
          const outPart = out.length
            ? ` — ${out.map((e) => `${formatEdgeActions(e.actions, 2)} → #${e.to}`).join('; ')}`
            : ' — no outgoing steps';
          return `#${activeNode.id} ${activeNode.full}${stepPart}${outPart}${reducedSuffix}`;
        })()
      : overlay?.nullExit
        ? `Trace ${overlay.job}: step ${overlay.nullExit.stepIndex} (${shortAction(overlay.nullExit.actionLabel)}) leaves the stored graph.${hiddenSuffix}`
        : allNullTrace && overlay
          ? `Trace ${overlay.job}: trace states are not stored in this graph.${hiddenSuffix}`
          : overlay && overlay.loop !== null
            ? `Trace ${overlay.job}: lasso repeats from step ${overlay.loop}.${canScrubTrace ? ' Click any highlighted state to jump to its step.' : ''}${hiddenSuffix}`
            : hiddenArrows > 0
              ? `Labels of ${hiddenArrows} of ${totalArrows} arrows are hidden — hover or click a state or arrow to inspect.${reducedSuffix}`
              : `Hover or click a state or arrow to inspect full values and steps.${reducedSuffix}`;

  useSheetReadout('state-graph', active ? readout : null);

  return (
    <g ref={bodyRef} data-sg-run={runId} transform={`translate(0, ${y})`}>
      <defs>
        <marker
          id={`${markerBase}-ok`}
          viewBox="0 0 10 8"
          refX="8"
          refY="4"
          markerWidth="6"
          markerHeight="6"
          orient="auto"
        >
          <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--ink-2)" />
        </marker>
        <marker
          id={`${markerBase}-bad`}
          viewBox="0 0 10 8"
          refX="8"
          refY="4"
          markerWidth="6.5"
          markerHeight="6.5"
          orient="auto"
        >
          <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--violation)" />
        </marker>
        <marker
          id={`${markerBase}-trace`}
          viewBox="0 0 10 8"
          refX="8"
          refY="4"
          markerWidth="6.5"
          markerHeight="6.5"
          orient="auto"
        >
          <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--mark-ink)" />
        </marker>
      </defs>

      {/* Graph edges (paths + invisible 8px hit strokes render strictly BELOW state boxes and step/edge labels;
          when an edge is active, render it last among edges so it sits cleanly above dimmed wires) */}
      {(activeEdgeKey
        ? [
            ...computedEdges.filter((item) => item.edge.key !== activeEdgeKey),
            ...computedEdges.filter((item) => item.edge.key === activeEdgeKey),
          ]
        : computedEdges
      ).map(({ edge, geom, onTrace, isLoopBack }) => {
        const edgeFocused = activeEdgeKey === edge.key;
        const lit =
          active === null
            ? true
            : activeEdgeKey !== null
              ? edgeFocused
              : edge.from === activeId || edge.to === activeId;
        const opacity = active !== null ? (lit ? 1 : 0.14) : onTrace ? 1 : overlay ? 0.35 : 0.72;
        const fromNode = byId.get(edge.from);
        const toNode = byId.get(edge.to);
        const allActions = formatEdgeActions(edge.actions, edge.actions.length);
        const ariaText = `${allActions}: ${fromNode?.full ?? `#${edge.from}`} to ${toNode?.full ?? `#${edge.to}`}${isLoopBack ? ' (loop back)' : ''}`;
        return (
          // biome-ignore lint/a11y/useSemanticElements: SVG edge path acts as interactive button; <button> cannot sit inside SVG
          <g
            key={edge.key}
            className="sg-edge"
            data-sg-edge={edge.key}
            data-lit={lit ? '1' : '0'}
            role="button"
            tabIndex={-1}
            aria-pressed={pinned?.kind === 'edge' && pinned.key === edge.key}
            aria-label={ariaText}
            style={{ cursor: 'pointer' }}
            opacity={opacity}
            onMouseEnter={(ev) => setHovered({ kind: 'edge', key: resolveNearestEdge(ev, edge.key) })}
            onMouseMove={(ev) => {
              const nearest = resolveNearestEdge(ev, edge.key);
              setHovered((prev) =>
                prev?.kind === 'edge' && prev.key === nearest ? prev : { kind: 'edge', key: nearest },
              );
            }}
            onMouseLeave={() => setHovered(null)}
            onFocus={() => setHovered({ kind: 'edge', key: edge.key })}
            onBlur={() => setHovered(null)}
            onClick={(ev) => {
              ev.stopPropagation();
              toggleEdge(resolveNearestEdge(ev, edge.key));
            }}
            onKeyDown={(ev) => {
              if (ev.key === 'Enter' || ev.key === ' ') {
                ev.preventDefault();
                ev.stopPropagation();
                toggleEdge(edge.key);
              } else if (ev.key === 'ArrowRight' || ev.key === 'ArrowDown') {
                const siblings = outEdgesByFrom.get(edge.from) ?? [];
                if (siblings.length > 0) {
                  ev.preventDefault();
                  ev.stopPropagation();
                  const idx = siblings.indexOf(edge.key);
                  focusGraphEdge(siblings[(idx + 1) % siblings.length] as string);
                }
              } else if (ev.key === 'ArrowLeft' || ev.key === 'ArrowUp') {
                const siblings = outEdgesByFrom.get(edge.from) ?? [];
                if (siblings.length > 0) {
                  ev.preventDefault();
                  ev.stopPropagation();
                  const idx = siblings.indexOf(edge.key);
                  focusGraphEdge(siblings[(idx - 1 + siblings.length) % siblings.length] as string);
                }
              } else if (ev.key === 'Home' || ev.key === 'Backspace') {
                ev.preventDefault();
                ev.stopPropagation();
                focusGraphState(edge.from);
              } else if (ev.key === 'Escape') {
                ev.preventDefault();
                ev.stopPropagation();
                setPinned(null);
                setHovered(null);
                focusGraphState(edge.from);
              }
            }}
          >
            <title>{formatEdgeReadout(edge, fromNode, toNode, isLoopBack, reduced)}</title>
            <path d={geom.d} fill="none" stroke="transparent" strokeWidth={8} />
            <path className="sg-edge-focus" d={geom.d} />
            <path
              className="sg-edge-line"
              d={geom.d}
              fill="none"
              stroke={edgeFocused && !onTrace ? 'var(--ink)' : onTrace ? traceColor : 'var(--ink-2)'}
              strokeWidth={edgeFocused ? 2.2 : onTrace ? 1.85 : activeId === edge.from ? 1.5 : 1.15}
              markerEnd={`url(#${markerBase}-${onTrace ? traceMarker : 'ok'})`}
            />
          </g>
        );
      })}

      {/* Out-of-graph null exit arrow (never draws a fake state node for null) */}
      {overlay?.nullExit &&
        (() => {
          const from = byId.get(overlay.nullExit.fromId);
          if (!from) return null;
          const x1 = from.x + from.w / 2;
          const y1 = from.y;
          const x2 = x1 + 48;
          const actionShort = shortAction(overlay.nullExit.actionLabel);
          const subText = overlay.nullExit.changesSummary
            ? `${overlay.nullExit.changesSummary} (not in graph)`
            : 'not in graph';
          return (
            <g>
              <title>{`Step ${overlay.nullExit.stepIndex}: ${overlay.nullExit.actionLabel}${overlay.nullExit.changesSummary ? ` -> ${overlay.nullExit.changesSummary}` : ''} (target state not stored in graph)`}</title>
              <path
                d={`M ${x1} ${y1} L ${x2} ${y1}`}
                fill="none"
                stroke={traceColor}
                strokeWidth="1.9"
                strokeDasharray="4 3"
                markerEnd={`url(#${markerBase}-${traceMarker})`}
              />
              <text
                x={x2 + 6}
                y={y1 - 3}
                textAnchor="start"
                fontSize="11"
                fontFamily="var(--mono)"
                fontWeight="600"
                fill={traceColor}
              >
                {actionShort}
              </text>
              <text
                x={x2 + 6}
                y={y1 + 11}
                textAnchor="start"
                fontSize="11"
                fontFamily="var(--sans)"
                fill={traceColor}
              >
                {subText}
              </text>
            </g>
          );
        })()}

      {/* Concrete state boxes (rendered ABOVE edge hit strokes so clicks on boxes or step labels never hit an edge behind them) */}
      {layout.nodes.map((node) => {
        const steps = overlay?.visitedSteps.get(node.id);
        const onTrace = Boolean(steps?.length);
        const isCurrentStep = currentStepStateId === node.id;
        const isLoopStart = overlay?.loopStartId === node.id;
        const selected = activeId === node.id;
        const onActiveEdge = Boolean(
          activeEdgeItem && (node.id === activeEdgeItem.edge.from || node.id === activeEdgeItem.edge.to),
        );
        const lit =
          active === null
            ? true
            : activeEdgeItem
              ? onActiveEdge
              : selected ||
                layout.edges.some(
                  (e) =>
                    (e.from === activeId && e.to === node.id) || (e.to === activeId && e.from === node.id),
                );
        const leftEdge = node.x - node.w / 2;
        const topEdge = node.y - node.h / 2;
        return (
          // biome-ignore lint/a11y/useSemanticElements: SVG state node acts as button; <button> cannot sit inside SVG
          <g
            key={`gn-${node.id}`}
            className="sg-state"
            data-sg-state={node.id}
            data-lit={lit ? '1' : '0'}
            role="button"
            tabIndex={0}
            aria-pressed={pinned?.kind === 'node' && pinned.id === node.id}
            aria-label={`State ${node.id}: ${node.full}${(outEdgesByFrom.get(node.id)?.length ?? 0) > 0 ? '. Press Right Arrow to inspect outgoing arrows.' : ''}`}
            style={{ cursor: 'pointer' }}
            opacity={lit ? 1 : 0.28}
            onMouseEnter={() => setHovered({ kind: 'node', id: node.id })}
            onMouseLeave={() => setHovered(null)}
            onClick={(ev) => {
              ev.stopPropagation();
              toggleNode(node.id);
              if (canScrubTrace && steps?.length) void goToStep(steps[0] as number);
            }}
            onKeyDown={(ev) => {
              if (ev.key === 'Enter' || ev.key === ' ') {
                ev.preventDefault();
                ev.stopPropagation();
                toggleNode(node.id);
                if (canScrubTrace && steps?.length) void goToStep(steps[0] as number);
              } else if (ev.key === 'ArrowRight' || ev.key === 'ArrowDown') {
                const outgoing = outEdgesByFrom.get(node.id) ?? [];
                if (outgoing.length > 0) {
                  ev.preventDefault();
                  ev.stopPropagation();
                  focusGraphEdge(outgoing[0] as string);
                }
              } else if (ev.key === 'Escape') {
                ev.preventDefault();
                ev.stopPropagation();
                setPinned(null);
                setHovered(null);
              }
            }}
          >
            <title>
              {`#${node.id} ${node.full}${node.initial ? ' (initial)' : ''}${steps?.length ? ` — trace step ${steps.join(', ')}` : ''}`}
            </title>

            {/* Initial arrow */}
            {node.initial && (
              <g>
                <circle cx={leftEdge - 18} cy={node.y} r="2.8" fill={onTrace ? traceColor : 'var(--ink)'} />
                <line
                  x1={leftEdge - 15}
                  y1={node.y}
                  x2={leftEdge - 2.5}
                  y2={node.y}
                  stroke={onTrace ? traceColor : 'var(--ink)'}
                  strokeWidth="1.2"
                  markerEnd={`url(#${markerBase}-${onTrace ? traceMarker : 'ok'})`}
                />
              </g>
            )}

            {/* State box */}
            <rect
              x={leftEdge}
              y={topEdge}
              width={node.w}
              height={node.h}
              fill={isCurrentStep ? traceSoft : 'var(--surface)'}
              stroke={onTrace ? traceColor : selected || onActiveEdge ? 'var(--ink)' : 'var(--ink-2)'}
              strokeWidth={isCurrentStep ? 2.2 : onTrace || selected || onActiveEdge ? 1.6 : 1.15}
            />

            {/* Step index annotation placed clear of all incoming/outgoing arrows */}
            {(() => {
              const stepLbl = resolvedStepLabels.get(node.id);
              if (!stepLbl) return null;
              return (
                <text
                  x={stepLbl.lx}
                  y={stepLbl.ly}
                  textAnchor={stepLbl.anchor}
                  fontSize="11"
                  fontFamily="var(--mono)"
                  fontWeight="600"
                  fill={traceColor}
                >
                  {stepLbl.text}
                </text>
              );
            })()}

            {/* State values text */}
            {node.lines.length === 1 ? (
              <text
                x={node.x}
                y={node.y + 4}
                textAnchor="middle"
                fontSize="11.5"
                fontWeight={selected || isCurrentStep ? 600 : 400}
                fontFamily="var(--mono)"
                fill={onTrace && isCurrentStep ? traceColor : 'var(--ink)'}
              >
                {node.lines[0]}
              </text>
            ) : (
              <g>
                <text
                  x={node.x}
                  y={node.y - 3}
                  textAnchor="middle"
                  fontSize="11"
                  fontWeight={selected || isCurrentStep ? 600 : 400}
                  fontFamily="var(--mono)"
                  fill="var(--ink)"
                >
                  {node.lines[0]}
                </text>
                <text
                  x={node.x}
                  y={node.y + 11}
                  textAnchor="middle"
                  fontSize="11"
                  fontFamily="var(--mono)"
                  fill="var(--muted)"
                >
                  {node.lines[1]}
                </text>
              </g>
            )}
          </g>
        );
      })}

      {/* Visible edge labels (placed clear of all state boxes and rendered on top) */}
      {computedEdges.map(({ edge, onTrace, label, showLabel }) => {
        if (!showLabel) return null;
        const placedLabel = resolvedLabels.get(edge.key);
        if (!placedLabel) return null;
        const edgeFocused = activeEdgeKey === edge.key;
        const lit =
          active === null
            ? true
            : activeEdgeKey !== null
              ? edgeFocused
              : edge.from === activeId || edge.to === activeId;
        const opacity = active !== null ? (lit ? 1 : 0.14) : onTrace ? 1 : overlay ? 0.55 : 0.88;
        return (
          <text
            key={`lbl-${edge.key}`}
            className="sg-edge-label"
            x={placedLabel.lx}
            y={placedLabel.ly}
            textAnchor={placedLabel.anchor}
            fontSize="11"
            fontWeight={edgeFocused ? 600 : 400}
            fontFamily="var(--mono)"
            fill={edgeFocused && !onTrace ? 'var(--ink)' : onTrace ? traceColor : 'var(--muted)'}
            opacity={opacity}
            style={{ pointerEvents: 'none' }}
          >
            {label}
          </text>
        );
      })}

      {/* Bottom readout & legend */}
      <g transform={`translate(0, ${layout.bodyH + 2})`}>
        <text x={0} y={14} fontSize="11.5" fontFamily="var(--sans)" fill="var(--ink-2)">
          {readout}
        </text>
        <g transform="translate(0, 30)">
          <line x1={0} y1={-3} x2={18} y2={-3} stroke="var(--ink-2)" strokeWidth="1.3" />
          <text x={24} y={0} fontSize="11" fontFamily="var(--sans)" fill="var(--muted)">
            observed step
          </text>
          {overlay && (
            <g transform="translate(118, 0)">
              <line x1={0} y1={-3} x2={18} y2={-3} stroke={traceColor} strokeWidth="1.85" />
              <text x={24} y={0} fontSize="11" fontFamily="var(--sans)" fill={traceColor}>
                {`trace (${overlay.job})`}
              </text>
            </g>
          )}
          {overlay?.nullExit && (
            <g transform="translate(284, 0)">
              <line
                x1={0}
                y1={-3}
                x2={18}
                y2={-3}
                stroke={traceColor}
                strokeWidth="1.8"
                strokeDasharray="4 3"
              />
              <text x={24} y={0} fontSize="11" fontFamily="var(--sans)" fill={traceColor}>
                step outside graph
              </text>
            </g>
          )}
        </g>
      </g>
    </g>
  );
}

function StateGraphSheet({
  id,
  entry,
  s,
  data,
  layout,
  overlay,
  traceTone,
  activeTraceStep,
  canScrubTrace,
  statusMessage,
  canRunCheck,
  propertyForSoloCheck,
  width,
}: {
  id: number;
  entry: StateGraphEntry | null;
  s: CanvasFields;
  data: StateGraphData | null;
  layout: StateGraphLayout | null;
  overlay: TraceOverlay | null;
  traceTone: 'bad' | 'info';
  activeTraceStep: number;
  canScrubTrace: boolean;
  statusMessage: string | null;
  canRunCheck: boolean;
  propertyForSoloCheck: string | null;
  width: number;
}) {
  void entry;
  const report = currentReport(s);
  const run = currentRun(s);
  const rawId = useId();
  const markerBase = `wb-sg-${rawId.replace(/[^a-zA-Z0-9_-]/g, '')}`;

  let cursorY = 26;
  const reducedLines = data?.reduced
    ? reducedBannerText(data.reduced)
        .split(/(?<=\.)\s+/)
        .filter(Boolean)
    : [];
  const reducedY = reducedLines.length ? cursorY + 12 : 0;
  if (reducedLines.length) cursorY += reducedLines.length * 16 + 4;

  const omittedTraces = data?.traces_omitted ?? [];
  const traceOmittedY = !data?.reduced && omittedTraces.length > 0 ? cursorY + 12 : 0;
  if (traceOmittedY) cursorY += 20;

  const bodyY = cursorY + 12;

  return (
    <g>
      {/* Title + state/edge counts + close button */}
      <text x={0} y={16} className="m-title">
        <tspan>State graph</tspan>
        {data?.reduced && (
          <tspan dx="10" className="m-sub">
            {data.reduced === 'symmetric' ? 'symmetry-reduced' : `${data.reduced}-reduced`}
          </tspan>
        )}
      </text>

      {data && (
        <text
          x={width - 36}
          y={16}
          textAnchor="end"
          fontSize="11"
          fontFamily="var(--sans)"
          fill="var(--muted)"
        >
          {`${count(data.state_count)} ${data.state_count === 1 ? 'state' : 'states'}, ${count(data.edges.length)} ${data.edges.length === 1 ? 'edge' : 'edges'}${layout && !layout.tooManyToDraw && layout.edges.length !== data.edges.length ? ` (${count(layout.edges.length)} arrows: actions of one pair merged)` : ''}${s.scenarios.length > 1 && run?.scope ? ` (${run.scope})` : ''}`}
        </text>
      )}

      {/* biome-ignore lint/a11y/useSemanticElements: SVG close button inside canvas sheet */}
      <g className="sg-pick" data-remove-view={id} tabIndex={0} role="button" aria-label="Remove state graph">
        <title>Remove state graph</title>
        <rect x={width - 28} y={-4} width={28} height={28} rx={5} />
        <path d={`M${width - 18.5},5.5l9,9m0,-9l-9,9`} className="sg-caret" />
      </g>

      {reducedLines.length > 0 && (
        <text x={0} y={reducedY} fontSize="11" fontFamily="var(--sans)" fill="var(--mark-ink)">
          {reducedLines.map((line, i) => (
            <tspan key={line} x={0} dy={i === 0 ? 0 : 16}>
              {line}
            </tspan>
          ))}
        </text>
      )}

      {traceOmittedY > 0 && (
        <text x={0} y={traceOmittedY} fontSize="11" fontFamily="var(--sans)" fill="var(--muted)">
          {`Trace omitted for ${omittedTraces.map((t) => `${t.job} (${traceOmittedReasonText(t.reason)})`).join(', ')}.`}
        </text>
      )}

      {layout && !layout.tooManyToDraw && data ? (
        <StateGraphBodySvg
          key={`${String(s.reportId ?? '')}:${run?.id ?? 0}:${s.gen}`}
          runId={run?.id ?? 0}
          layout={layout}
          overlay={overlay}
          traceTone={traceTone}
          activeTraceStep={activeTraceStep}
          canScrubTrace={canScrubTrace}
          reduced={data.reduced}
          y={bodyY}
          markerBase={markerBase}
        />
      ) : (
        <g transform={`translate(0, ${cursorY + 14})`}>
          <text x={0} y={14} fontSize="12" fontFamily="var(--sans)" fill="var(--ink-2)">
            {layout?.tooManyToDraw && data
              ? `This graph has ${count(data.state_count)} reachable states (canvas draws up to ${MAX_DRAWN_GRAPH_STATES}; state graph JSON is ${formatBytes(data.bytes)}). Use State grid to explore larger state spaces.`
              : statusMessage}
          </text>
          {canRunCheck &&
            (() => {
              const btnLabel = propertyForSoloCheck ? `Check ${propertyForSoloCheck} alone` : 'Run check';
              const btnW = Math.max(96, Math.round(btnLabel.length * 7 + 26));
              const soloScenario =
                propertyForSoloCheck && s.scenarios.length >= 2 && !s.scenario
                  ? (report?.jobs.find((j) => j.property === propertyForSoloCheck)?.scenario ??
                    s.scenarios[0])
                  : undefined;
              const trigger = () => {
                if (propertyForSoloCheck && soloScenario) setScenario(soloScenario);
                void runCheck(
                  propertyForSoloCheck
                    ? {
                        property: [propertyForSoloCheck],
                        ...(soloScenario ? { scenario: [soloScenario] } : {}),
                      }
                    : undefined,
                );
              };
              return (
                // biome-ignore lint/a11y/useSemanticElements: SVG action button inside canvas sheet
                <g
                  className="sg-pick"
                  role="button"
                  tabIndex={0}
                  aria-label={btnLabel}
                  style={{ cursor: 'pointer' }}
                  onClick={trigger}
                  onKeyDown={(ev) => {
                    if (ev.key === 'Enter' || ev.key === ' ') {
                      ev.preventDefault();
                      trigger();
                    }
                  }}
                >
                  <rect
                    x={0}
                    y={26}
                    width={btnW}
                    height={26}
                    rx={5}
                    style={{
                      fill: 'var(--surface)',
                      stroke: 'var(--rule-strong)',
                      strokeWidth: 1,
                    }}
                  />
                  <text
                    x={btnW / 2}
                    y={43}
                    textAnchor="middle"
                    fontSize="11.5"
                    fontFamily="var(--sans)"
                    fill="var(--ink)"
                  >
                    {btnLabel}
                  </text>
                </g>
              );
            })()}
        </g>
      )}
    </g>
  );
}

/** Observed concrete State graph canvas region (`Add view -> State graph`, auto-opened for non-enum non-refines models). */
export function stateGraphContent(s: CanvasFields): CanvasContent {
  const id = viewId(s, 'graph');
  if (!id) return { box: null };

  const report = currentReport(s);
  const run = currentRun(s);
  const staleModel = Boolean(run && run.gen !== s.gen);
  const entry = staleModel ? null : stateGraphEntryOf(s);
  let statusMessage: string | null = null;
  let canRunCheck = false;
  let propertyForSoloCheck: string | null = null;
  let data: StateGraphData | null = null;

  if (!report || s.reportId === 'preview') {
    statusMessage = 'This view needs a full check of the current model. Press Run check.';
    canRunCheck = true;
  } else if (staleModel) {
    statusMessage = 'The model changed since this check ran. Press Run check.';
    canRunCheck = true;
  } else if (report.stopped) {
    statusMessage = graphOmittedSentence('incomplete');
  } else if (entry === 'loading' || entry === null) {
    statusMessage = 'Loading state graph…';
  } else if (entry === 'evicted') {
    statusMessage = 'This run’s graph is no longer held on the server. Run a check again.';
    canRunCheck = true;
  } else if (entry === 'failed') {
    statusMessage = 'Could not load the state graph from the server.';
  } else if (isGraphOmitted(entry)) {
    statusMessage = graphOmittedSentence(entry.omitted, entry.bytes, entry.limit_bytes);
    if (entry.omitted === 'specs') {
      const pick =
        currentJob(s)?.property !== '<structural>'
          ? currentJob(s)?.property
          : report.jobs.find((j) => j.property !== '<structural>')?.property;
      if (pick) {
        canRunCheck = true;
        propertyForSoloCheck = pick;
      }
    }
  } else {
    data = entry;
  }

  // Pick the active trace overlay (never on a reduced graph).
  const job = currentJob(s);
  const traces = data && !data.reduced ? (data.traces ?? []) : [];
  const chosenTrace = (job ? traces.find((t) => t.job === job.property) : undefined) ?? traces[0] ?? null;
  const traceJob = chosenTrace ? report?.jobs.find((j) => j.property === chosenTrace.job) : null;
  const overlay = buildTraceOverlay(chosenTrace, traceJob?.trace?.steps);
  const traceTone: 'bad' | 'info' = traceJob?.matched === false ? 'bad' : 'info';
  const canScrubTrace = Boolean(!s.walk && job && overlay && overlay.job === job.property);
  const activeTraceStep = canScrubTrace ? stepIndex(s) : -1;

  const layout = data ? layoutStateGraph(data, Boolean(overlay?.nullExit)) : null;
  const reducedLineCount = data?.reduced
    ? reducedBannerText(data.reduced)
        .split(/(?<=\.)\s+/)
        .filter(Boolean).length
    : 0;
  const extraH =
    (reducedLineCount ? reducedLineCount * 16 + 4 : 0) +
    (!data?.reduced && (data?.traces_omitted?.length ?? 0) > 0 ? 20 : 0);

  const hasMergedArrows = Boolean(
    layout && !layout.tooManyToDraw && data && layout.edges.length !== data.edges.length,
  );
  const width =
    layout && !layout.tooManyToDraw ? Math.max(hasMergedArrows ? 500 : 360, layout.bodyW) : EMPTY_W;
  const height =
    layout && !layout.tooManyToDraw
      ? 38 + extraH + layout.bodyH + 40
      : Math.max(EMPTY_H, 54 + extraH + (canRunCheck ? 58 : 26));

  return {
    box: { w: width, h: height },
    body: (
      <g className="state-graph-region">
        <StateGraphSheet
          id={id}
          entry={entry}
          s={s}
          data={data}
          layout={layout}
          overlay={overlay}
          traceTone={traceTone}
          activeTraceStep={activeTraceStep}
          canScrubTrace={canScrubTrace}
          statusMessage={statusMessage}
          canRunCheck={canRunCheck}
          propertyForSoloCheck={propertyForSoloCheck}
          width={width}
        />
      </g>
    ),
  };
}
