/* Unified geometry verification suite for BOTH sheets (Refinement and State graph).
   Enforces five invariants across every recorded refinement answer (free + constrained widths),
   every recorded state graph answer (including real recorded DieHard), the dev-fixture DieHard graph,
   and three synthetic dense stress cases (dense 16, 4x5 back-edge torture graph g20, and a 5-state band):
     1. Zero edge paths pass through any non-endpoint state or group box (sampled <= 4 px per segment).
     2. No two distinct edges share a curve (>= 50% of either edge's interior samples within 2.5 px of the other).
     3. Every pair of parallel vertical segments overlapping >= 20 px (outer rails AND vertical port stems) is at least 12 px apart.
     4. Every shown label overlaps no state box, band header text, step label, or other label.
     5. Every shown label sits within 12 px of its own path, is strictly nearer to its own path than to any other path,
        and (on Refinement) lies strictly inside its own band. */

import { describe, expect, test } from 'bun:test';
import diehardCheck from '../fixtures/diehard.check.json';
import graphRecorded from '../fixtures/graph.recorded.json';
import refinementRecorded from '../fixtures/refinement.recorded.json';
import { computeGraphEdgeGeometries, resolveEdgeLabels, resolveStepLabels } from './components/StateGraph';
import {
  computeRefinementConcreteGeoms,
  computeRefinementLeftCrossings,
  isOmitted,
  layoutRefinement,
  refinementBandHeaderBoxes,
  resolveRefinementLabels,
  resolveRefinementLeftLabels,
} from './refinement';
import { boxToPathDistance, type RectBox, rectInsideBounds, rectsOverlap } from './sheetRouter';
import {
  buildTraceOverlay,
  extractVerticalSegments,
  formatEdgeActions,
  isGraphOmitted,
  layoutStateGraph,
  sampleSvgPathDense,
} from './stateGraph';
import type { RefinementAnswer, RefinementViewData, StateGraphAnswer, StateGraphData, Value } from './types';

type ColumnarFixtureGraph = {
  variables: string[];
  paths: { variable: number; steps: unknown[] }[];
  values: Value[][];
  states: (number | null)[][];
  initial: number[];
  actions: { action: string }[];
  edges: number[];
};

type LegacyFixtureGraph = {
  states: { id: number; initial: boolean; values: Record<string, Value> }[];
  edges: { from: number; to: number; action: string }[];
};

function isColumnarFixtureGraph(raw: ColumnarFixtureGraph | LegacyFixtureGraph): raw is ColumnarFixtureGraph {
  return 'variables' in raw && Array.isArray(raw.variables);
}

function decodeCheckFixtureGraph(raw: ColumnarFixtureGraph | LegacyFixtureGraph): {
  states: { id: number; initial: boolean; values: Record<string, Value> }[];
  edges: [number, number, string][];
} {
  if (isColumnarFixtureGraph(raw)) {
    const initialSet = new Set(raw.initial);
    const states = raw.states.map((row, id) => {
      const values: Record<string, Value> = {};
      row.forEach((valIdx, col) => {
        if (valIdx == null) return;
        const path = raw.paths[col];
        const varName = path ? raw.variables[path.variable] : undefined;
        if (varName !== undefined) values[varName] = raw.values[col]?.[valIdx] as Value;
      });
      return { id, initial: initialSet.has(id), values };
    });
    const edges: [number, number, string][] = [];
    for (let i = 0; i + 2 < raw.edges.length; i += 3) {
      const from = raw.edges[i] as number;
      const to = raw.edges[i + 1] as number;
      const actIdx = raw.edges[i + 2] as number;
      edges.push([from, to, raw.actions[actIdx]?.action ?? '']);
    }
    return { states, edges };
  }
  return {
    states: raw.states.map((s) => ({ id: s.id, initial: s.initial, values: s.values })),
    edges: raw.edges.map((e) => [e.from, e.to, e.action] as [number, number, string]),
  };
}

function pointStrictlyInsideBox(pt: { x: number; y: number }, box: RectBox, inset = 0.5): boolean {
  return (
    pt.x > box.x + inset &&
    pt.x < box.x + box.w - inset &&
    pt.y > box.y + inset &&
    pt.y < box.y + box.h - inset
  );
}

/** True when >= 50% of either curve's interior samples lie within 2.5 px of the other curve. */
function pathsShareCurve(ptsA: { x: number; y: number }[], ptsB: { x: number; y: number }[]): boolean {
  const trim = (pts: { x: number; y: number }[]) => (pts.length > 6 ? pts.slice(2, -2) : pts);
  const shareOf = (src: { x: number; y: number }[], dst: { x: number; y: number }[]): number => {
    if (!src.length || !dst.length) return 0;
    let close = 0;
    for (const a of src) {
      let minD = Number.POSITIVE_INFINITY;
      for (const b of dst) {
        const dist = Math.hypot(a.x - b.x, a.y - b.y);
        if (dist < minD) minD = dist;
      }
      if (minD <= 2.5) close++;
    }
    return close / src.length;
  };
  const aInt = trim(ptsA);
  const bInt = trim(ptsB);
  return shareOf(aInt, ptsB) >= 0.5 || shareOf(bInt, ptsA) >= 0.5;
}

/** Checks minimum horizontal distance between any two vertical segments (rails or port stems) of distinct edges
    whose Y spans overlap by at least 20 px. */
function minParallelVerticalGap(items: { key: string; d: string }[]): {
  minGap: number;
  pair?: [string, string];
} {
  const allSegs: { key: string; x: number; y0: number; y1: number }[] = [];
  for (const it of items) {
    for (const seg of extractVerticalSegments(it.d, 20)) {
      allSegs.push({ key: it.key, ...seg });
    }
  }
  let minGap = Number.POSITIVE_INFINITY;
  let pair: [string, string] | undefined;
  for (let i = 0; i < allSegs.length; i++) {
    const a = allSegs[i]!;
    for (let j = i + 1; j < allSegs.length; j++) {
      const b = allSegs[j]!;
      if (a.key === b.key) continue;
      const overlap = Math.min(a.y1, b.y1) - Math.max(a.y0, b.y0);
      if (overlap < 20) continue;
      const gap = Math.abs(a.x - b.x);
      if (gap < minGap) {
        minGap = gap;
        pair = [a.key, b.key];
      }
    }
  }
  return { minGap, pair };
}

function assertLabelProximity(
  tag: string,
  placed: Map<string, { box: RectBox }>,
  allPaths: Map<string, { x: number; y: number }[]>,
): void {
  for (const [key, lbl] of placed) {
    const ownPts = allPaths.get(key);
    if (!ownPts) continue;
    const ownDist = boxToPathDistance(lbl.box, ownPts);
    if (ownDist < 1.5) {
      throw new Error(
        `${tag}: label ${key} touches or is crossed by its own path (${ownDist.toFixed(1)} px < 1.5 px)`,
      );
    }
    if (ownDist > 12) {
      throw new Error(`${tag}: label ${key} sits ${ownDist.toFixed(1)} px from its own path (> 12 px)`);
    }
    let nearestOther = Number.POSITIVE_INFINITY;
    let nearestKey = '';
    for (const [otherKey, otherPts] of allPaths) {
      if (otherKey === key) continue;
      const d = boxToPathDistance(lbl.box, otherPts);
      if (d < nearestOther) {
        nearestOther = d;
        nearestKey = otherKey;
      }
    }
    if (nearestOther < 1.5) {
      throw new Error(
        `${tag}: label ${key} touches or is crossed by another path ${nearestKey} (${nearestOther.toFixed(1)} px < 1.5 px)`,
      );
    }
    if (ownDist >= nearestOther) {
      throw new Error(
        `${tag}: label ${key} is closer to ${nearestKey} (${nearestOther.toFixed(1)} px) than to its own path (${ownDist.toFixed(1)} px)`,
      );
    }
  }
}

function assertRefinementGeometry(name: string, data: RefinementViewData, maxWidth?: number): void {
  const tag = `${name} (${maxWidth !== undefined ? `constrained<=${maxWidth}` : 'free'})`;
  const layout = layoutRefinement(data, maxWidth);
  if (layout.mode !== 'detailed') return;

  // 1. Concrete right panel: edges, curves, vertical rails/stems, labels
  const routed = computeRefinementConcreteGeoms(layout);
  const stateBoxes = new Map<number, RectBox>(
    layout.states.map((st) => [st.id, { x: st.x - st.w / 2, y: st.y - st.h / 2, w: st.w, h: st.h }]),
  );
  const allPaths = new Map<string, { x: number; y: number }[]>();
  for (const { edge, geom } of routed) {
    allPaths.set(edge.key, sampleSvgPathDense(geom.d, 2));
  }

  // Rule 1: zero edge paths cross any non-endpoint state box (dense per-segment sampling)
  for (const { edge } of routed) {
    const pts = (allPaths.get(edge.key) ?? []).slice(1, -1);
    for (const [id, box] of stateBoxes) {
      if (id === edge.from || id === edge.to) continue;
      for (const pt of pts) {
        if (pointStrictlyInsideBox(pt, box)) {
          throw new Error(
            `${tag}: concrete edge ${edge.key} (${edge.from}->${edge.to}) crosses box ${id} at (${pt.x.toFixed(1)}, ${pt.y.toFixed(1)})`,
          );
        }
      }
    }
  }

  // Rule 2: no two distinct edges share a curve (>= 50% within 2.5 px)
  for (let i = 0; i < routed.length; i++) {
    for (let j = i + 1; j < routed.length; j++) {
      const a = routed[i]!;
      const b = routed[j]!;
      if (pathsShareCurve(allPaths.get(a.edge.key)!, allPaths.get(b.edge.key)!)) {
        throw new Error(`${tag}: concrete edges ${a.edge.key} and ${b.edge.key} share a curve`);
      }
    }
  }

  // Rule 3: every pair of parallel vertical segments overlapping >= 20 px is at least 12 px apart
  const { minGap, pair } = minParallelVerticalGap(
    routed.map(({ edge, geom }) => ({ key: edge.key, d: geom.d })),
  );
  if (minGap < 12) {
    throw new Error(
      `${tag}: vertical segments of ${pair?.join(' & ')} are only ${minGap.toFixed(1)} px apart (< 12 px)`,
    );
  }

  // Rules 4 & 5: internal labels clear of boxes, header texts, and each other; within 12 px of own path;
  // strictly nearer own path than any other path; strictly inside their own band.
  const labels = resolveRefinementLabels(layout, routed);
  const bandHeaders = refinementBandHeaderBoxes(layout.bands);
  const edgeByKey = new Map(routed.map(({ edge }) => [edge.key, edge]));
  const placedList = [...labels.entries()];
  for (let i = 0; i < placedList.length; i++) {
    const [keyA, lblA] = placedList[i]!;
    for (const [id, box] of stateBoxes) {
      if (rectsOverlap(lblA.box, box, 1)) {
        throw new Error(`${tag}: internal label ${keyA} overlaps state box ${id}`);
      }
    }
    for (let hi = 0; hi < bandHeaders.length; hi++) {
      if (rectsOverlap(lblA.box, bandHeaders[hi]!, 1)) {
        throw new Error(`${tag}: internal label ${keyA} overlaps band header text #${hi}`);
      }
    }
    for (let j = i + 1; j < placedList.length; j++) {
      const [keyB, lblB] = placedList[j]!;
      if (rectsOverlap(lblA.box, lblB.box, 1)) {
        throw new Error(`${tag}: internal labels ${keyA} and ${keyB} overlap`);
      }
    }
    const edge = edgeByKey.get(keyA);
    const band = edge ? layout.bands[edge.fromGroup] : undefined;
    if (band && !rectInsideBounds(lblA.box, { x: band.x, y: band.y, w: band.w, h: band.h })) {
      throw new Error(`${tag}: internal label ${keyA} extends outside its own band ${edge?.fromGroup}`);
    }
  }
  assertLabelProximity(tag, labels, allPaths);

  // 2. Left panel (Mapped states reached): group crossing arcs clear of non-endpoint group boxes, distinct curves,
  // and every crossing label placed via the shared label placer clear of all group boxes, other labels, and every arc (>= 2 px).
  const groupBoxes: RectBox[] = layout.groups.map((g) => ({
    x: g.x - g.w / 2,
    y: g.y - g.h / 2,
    w: g.w,
    h: g.h,
  }));
  const leftCrossings = computeRefinementLeftCrossings(layout);
  const leftLabels = resolveRefinementLeftLabels(layout, leftCrossings);
  const leftPathsMap = new Map<string, { x: number; y: number }[]>();
  for (const item of leftCrossings) {
    const pts = sampleSvgPathDense(item.geom.d, 2);
    leftPathsMap.set(item.key, pts);
    for (let gi = 0; gi < groupBoxes.length; gi++) {
      if (gi === item.c.from || gi === item.c.to) continue;
      for (const pt of pts.slice(1, -1)) {
        if (pointStrictlyInsideBox(pt, groupBoxes[gi]!)) {
          throw new Error(`${tag}: left crossing ${item.key} crosses group box ${gi}`);
        }
      }
    }
  }
  for (let i = 0; i < leftCrossings.length; i++) {
    const a = leftCrossings[i]!;
    const aPts = leftPathsMap.get(a.key)!;
    for (let j = i + 1; j < leftCrossings.length; j++) {
      const b = leftCrossings[j]!;
      const bPts = leftPathsMap.get(b.key)!;
      if (pathsShareCurve(aPts, bPts)) {
        throw new Error(`${tag}: left crossings ${a.key} and ${b.key} share a curve`);
      }
    }
  }
  if (leftLabels.size !== leftCrossings.length) {
    const missing = leftCrossings.filter((item) => !leftLabels.has(item.key)).map((item) => item.key);
    throw new Error(`${tag}: left crossing labels omitted: ${missing.join(', ')}`);
  }
  const leftBounds: RectBox = { x: 0, y: 0, w: layout.leftW, h: layout.bodyH };
  const leftPlacedList = [...leftLabels.entries()];
  for (let i = 0; i < leftPlacedList.length; i++) {
    const [keyA, lblA] = leftPlacedList[i]!;
    if (!rectInsideBounds(lblA.box, leftBounds)) {
      throw new Error(`${tag}: left crossing label ${keyA} extends outside left panel [0, ${layout.leftW}]`);
    }
    for (let gi = 0; gi < groupBoxes.length; gi++) {
      if (rectsOverlap(lblA.box, groupBoxes[gi]!, 1)) {
        throw new Error(`${tag}: left crossing label ${keyA} overlaps group box ${gi}`);
      }
    }
    for (let j = i + 1; j < leftPlacedList.length; j++) {
      const [keyB, lblB] = leftPlacedList[j]!;
      if (rectsOverlap(lblA.box, lblB.box, 1)) {
        throw new Error(`${tag}: left crossing labels ${keyA} and ${keyB} overlap`);
      }
    }
  }
  assertLabelProximity(`${tag} (left)`, leftLabels, leftPathsMap);
}

function assertStateGraphGeometry(name: string, data: StateGraphData): void {
  const firstTrace = data.traces?.[0];
  const overlay = buildTraceOverlay(firstTrace);
  const layout = layoutStateGraph(data, Boolean(overlay?.nullExit));
  if (layout.tooManyToDraw) return;

  const routed = computeGraphEdgeGeometries(layout);
  const nodeBoxes = new Map<number, RectBox>(
    layout.nodes.map((n) => [n.id, { x: n.x - n.w / 2, y: n.y - n.h / 2, w: n.w, h: n.h }]),
  );
  const allPaths = new Map<string, { x: number; y: number }[]>();
  for (const { edge, geom } of routed) {
    allPaths.set(edge.key, sampleSvgPathDense(geom.d, 2));
  }

  // Rule 1: zero edge paths pass through any non-endpoint state box (dense per-segment sampling)
  for (const { edge } of routed) {
    const pts = (allPaths.get(edge.key) ?? []).slice(1, -1);
    for (const [id, box] of nodeBoxes) {
      if (id === edge.from || id === edge.to) continue;
      for (const pt of pts) {
        if (pointStrictlyInsideBox(pt, box)) {
          throw new Error(
            `${name}: state graph edge ${edge.key} (${edge.actions.join(',')}) crosses box ${id} at (${pt.x.toFixed(1)}, ${pt.y.toFixed(1)})`,
          );
        }
      }
    }
  }

  // Rule 2: no two distinct edges share a curve (>= 50% within 2.5 px)
  for (let i = 0; i < routed.length; i++) {
    for (let j = i + 1; j < routed.length; j++) {
      const a = routed[i]!;
      const b = routed[j]!;
      if (pathsShareCurve(allPaths.get(a.edge.key)!, allPaths.get(b.edge.key)!)) {
        throw new Error(`${name}: state graph edges ${a.edge.key} and ${b.edge.key} share a curve`);
      }
    }
  }

  // Rule 3: every pair of parallel vertical segments overlapping >= 20 px is at least 12 px apart
  const { minGap, pair } = minParallelVerticalGap(
    routed.map(({ edge, geom }) => ({ key: edge.key, d: geom.d })),
  );
  if (minGap < 12) {
    throw new Error(
      `${name}: vertical segments of ${pair?.join(' & ')} are only ${minGap.toFixed(1)} px apart (< 12 px)`,
    );
  }

  // Rules 4 & 5: edge labels and step labels never overlap boxes or each other; every shown edge label sits
  // within 12 px of its own path and strictly nearer to its own path than to any other drawn path.
  const stepLabels =
    overlay && overlay.visitedSteps.size > 0 ? resolveStepLabels(layout, overlay, routed) : new Map();
  const stepLabelBoxes = [...stepLabels.values()].map((sl) => sl.box);
  const allEdgeRefs = routed.map(({ edge, geom }) => ({ key: edge.key, geom }));
  const toLabelItem = ({ edge, geom }: (typeof routed)[number]) => ({
    key: edge.key,
    from: edge.from,
    to: edge.to,
    geom,
    text: formatEdgeActions(edge.actions),
    priority: overlay?.traversedEdges.has(edge.key) ? 10 : 1,
  });
  const defaultItems = routed
    .filter(({ edge }) => routed.length <= 14 || Boolean(overlay?.traversedEdges.has(edge.key)))
    .map(toLabelItem);
  const placedDefault = resolveEdgeLabels(
    defaultItems,
    layout.nodes,
    overlay?.visitedSteps,
    stepLabelBoxes,
    allEdgeRefs,
  );
  const checkLabels = (placed: Map<string, { box: RectBox }>, ctx: string) => {
    const entries = [...placed.entries()];
    for (let i = 0; i < entries.length; i++) {
      const [ka, la] = entries[i]!;
      for (const [id, box] of nodeBoxes) {
        if (rectsOverlap(la.box, box, 1)) {
          throw new Error(`${name} (${ctx}): label ${ka} overlaps state box ${id}`);
        }
      }
      for (let j = i + 1; j < entries.length; j++) {
        const [kb, lb] = entries[j]!;
        if (rectsOverlap(la.box, lb.box, 1)) {
          throw new Error(`${name} (${ctx}): labels ${ka} and ${kb} overlap`);
        }
      }
    }
    assertLabelProximity(`${name} (${ctx})`, placed, allPaths);
  };
  checkLabels(placedDefault, 'default');

  for (const n of layout.nodes.slice(0, 6)) {
    const hoverItems = routed.filter(({ edge }) => edge.from === n.id || edge.to === n.id).map(toLabelItem);
    const placedHover = resolveEdgeLabels(
      hoverItems,
      layout.nodes,
      overlay?.visitedSteps,
      stepLabelBoxes,
      allEdgeRefs,
    );
    checkLabels(placedHover, `hover:${n.id}`);
  }

  for (const [id, sl] of stepLabels) {
    for (const { edge } of routed) {
      const pts = allPaths.get(edge.key) ?? [];
      for (const pt of pts) {
        if (pointStrictlyInsideBox(pt, sl.box, 0)) {
          throw new Error(
            `${name}: edge ${edge.key} (${formatEdgeActions(edge.actions)}) crosses step label on state ${id}`,
          );
        }
      }
    }
  }
}

describe('Unified sheet geometry invariants (Refinement + State graph)', () => {
  test('all recorded Refinement answers pass all 5 geometry rules at both free and constrained widths', () => {
    const cases = refinementRecorded as unknown as Record<string, { answer: RefinementAnswer }>;
    let checked = 0;
    for (const [name, entry] of Object.entries(cases)) {
      if (isOmitted(entry.answer)) continue;
      if (entry.answer.form !== 'full') continue;
      const free = layoutRefinement(entry.answer);
      assertRefinementGeometry(name, entry.answer);
      // Constrain width strictly below free width so 3-state bands wrap to 2+1.
      assertRefinementGeometry(name, entry.answer, Math.max(520, free.bodyW - 40));
      checked++;
    }
    expect(checked).toBeGreaterThanOrEqual(6);
  });

  test('all recorded State graph answers (including real recorded DieHard) pass all 5 geometry rules', () => {
    const cases = graphRecorded as unknown as Record<string, { answer: StateGraphAnswer }>;
    let checked = 0;
    expect(cases.diehard).toBeDefined();
    for (const [name, entry] of Object.entries(cases)) {
      if (isGraphOmitted(entry.answer)) continue;
      assertStateGraphGeometry(name, entry.answer);
      checked++;
    }
    expect(checked).toBeGreaterThanOrEqual(9);
  });

  test('dev-fixture DieHard graph (alternate state id order) passes all 5 geometry rules with zero shared strips', () => {
    const raw = (diehardCheck as unknown as { graph: ColumnarFixtureGraph | LegacyFixtureGraph }).graph;
    const { states, edges } = decodeCheckFixtureGraph(raw);
    expect(states).toHaveLength(16);
    expect(edges).toHaveLength(96);
    const data: StateGraphData = {
      limit_bytes: 200000,
      bytes: 4096,
      state_count: states.length,
      states,
      edges,
      traces: [{ job: 'not_solved', states: [0, 2, 5, 7, 9, 11, 13] }],
    };
    assertStateGraphGeometry('diehard_dev_fixture', data);
  });

  test('synthetic dense 16-state graph with 16 long back edges passes all 5 geometry rules', () => {
    const states = Array.from({ length: 16 }, (_, id) => ({
      id,
      initial: id === 0,
      values: { p: id % 4, q: Math.floor(id / 4) },
    }));
    const edges: [number, number, string][] = [];
    edges.push([0, 1, 'a'], [0, 2, 'b']);
    edges.push([1, 3, 'a'], [1, 4, 'b'], [2, 5, 'c']);
    edges.push([3, 6, 'a'], [4, 6, 'b'], [5, 7, 'c']);
    edges.push([6, 8, 'a'], [7, 9, 'b']);
    edges.push([8, 10, 'a'], [9, 11, 'b']);
    edges.push([10, 12, 'a'], [11, 13, 'b']);
    edges.push([12, 14, 'a'], [13, 15, 'b']);
    for (let i = 3; i < 16; i++) {
      edges.push([i, i % 3, `back_${i}`]);
    }
    edges.push([15, 1, 'jump_1'], [14, 2, 'jump_2'], [12, 1, 'jump_3']);

    const synthetic: StateGraphData = {
      limit_bytes: 200000,
      bytes: 2400,
      state_count: states.length,
      states,
      edges,
      traces: [{ job: 'reach', states: [0, 1, 4, 6, 8, 10, 12, 14] }],
    };
    assertStateGraphGeometry('synthetic_dense_16', synthetic);
  });

  test('synthetic 20-state 4x5 back-edge torture graph (g20) passes all 5 geometry rules', () => {
    const states = Array.from({ length: 20 }, (_, id) => ({
      id,
      initial: id < 5,
      values: { layer: Math.floor(id / 5), col: id % 5 },
    }));
    const edges: [number, number, string][] = [];
    // Forward edges between consecutive layers
    for (let id = 0; id < 15; id++) {
      edges.push([id, id + 5, 'next']);
    }
    // Same-row reverse pair 5 <-> 6 and cross-layer reverse pair 1 <-> 6
    edges.push([5, 6, 'ping'], [6, 5, 'pong'], [6, 1, 'up']);
    // Back edges from EVERY state of layer 3 (15..19) to EVERY state of layer 0 (0..4)
    for (let from = 15; from < 20; from++) {
      for (let to = 0; to < 5; to++) {
        edges.push([from, to, `back_${from}_${to}`]);
      }
    }
    const g20: StateGraphData = {
      limit_bytes: 200000,
      bytes: 4800,
      state_count: states.length,
      states,
      edges,
      traces: [{ job: 'cycle', states: [0, 5, 10, 15, 0] }],
    };
    assertStateGraphGeometry('synthetic_g20', g20);
  });

  test('synthetic Refinement band of 5 states with dense internal steps and crossings passes all 5 geometry rules in free and constrained widths', () => {
    const denseBand: RefinementViewData = {
      form: 'full',
      full_limit_bytes: 200000,
      full_bytes: 1600,
      instance: 'spec_dense',
      state_count: 7,
      groups: [
        { key: { phase: 'Idle' }, count: 5, initial: 1, initial_failed: 0, states: [0, 1, 2, 3, 4] },
        { key: { phase: 'Busy' }, count: 2, initial: 0, initial_failed: 0, states: [5, 6] },
      ],
      states: [
        { id: 0, group: 0, initial: true, reference_init: true, values: { slot: 0, tag: 'A' } },
        { id: 1, group: 0, initial: false, values: { slot: 1, tag: 'A' } },
        { id: 2, group: 0, initial: false, values: { slot: 2, tag: 'A' } },
        { id: 3, group: 0, initial: false, values: { slot: 3, tag: 'B' } },
        { id: 4, group: 0, initial: false, values: { slot: 4, tag: 'B' } },
        { id: 5, group: 1, initial: false, values: { slot: 1, tag: 'Run' } },
        { id: 6, group: 1, initial: false, values: { slot: 2, tag: 'Run' } },
      ],
      internal: [
        {
          group: 0,
          count: 8,
          actions: { shift: 4, swap: 2, bump: 2 },
          edges: [
            [0, 0, 'bump'],
            [0, 1, 'shift'],
            [1, 0, 'swap'],
            [0, 2, 'shift'],
            [2, 0, 'swap'],
            [1, 3, 'shift'],
            [3, 1, 'swap'],
            [2, 4, 'shift'],
          ],
        },
        {
          group: 1,
          count: 2,
          actions: { renew: 2 },
          edges: [
            [5, 5, 'renew'],
            [5, 6, 'renew'],
          ],
        },
      ],
      crossing: [
        {
          from: 0,
          to: 1,
          count: 4,
          actions: { start: 4 },
          reference_step: true,
          edges: [
            [0, 5, 'start'],
            [1, 5, 'start'],
            [2, 6, 'start'],
            [4, 6, 'start'],
          ],
        },
        {
          from: 1,
          to: 0,
          count: 3,
          actions: { stop: 3 },
          reference_step: false,
          edges: [
            [5, 0, 'stop'],
            [6, 1, 'stop'],
            [6, 4, 'stop'],
          ],
        },
      ],
      no_value: [],
      violation: null,
    };
    const free = layoutRefinement(denseBand);
    assertRefinementGeometry('synthetic_band_5', denseBand);
    assertRefinementGeometry('synthetic_band_5', denseBand, Math.max(520, free.bodyW - 60));
  });

  test('every hovered edge label on DieHard is shown and sits strictly clear of its own wire and all boxes', () => {
    const cases = graphRecorded as unknown as Record<string, { answer: StateGraphData }>;
    const data = cases.diehard!.answer;
    const layout = layoutStateGraph(data);
    const edges = computeGraphEdgeGeometries(layout);
    const trace = data.traces?.[0];
    const overlay = trace ? buildTraceOverlay(trace) : null;
    const stepLabels = resolveStepLabels(layout, overlay, edges);
    const stepLabelBoxes = [...stepLabels.values()].map((item) => item.box);
    const densePaths = new Map(edges.map(({ edge, geom }) => [edge.key, sampleSvgPathDense(geom.d, 2)]));
    const nodeBoxes: RectBox[] = layout.nodes.map((n) => ({
      x: n.x - n.w / 2,
      y: n.y - n.h / 2,
      w: n.w,
      h: n.h,
    }));

    for (const active of edges) {
      const label = formatEdgeActions(active.edge.actions, 2);
      const placed = resolveEdgeLabels(
        [
          {
            key: active.edge.key,
            from: active.edge.from,
            to: active.edge.to,
            geom: active.geom,
            text: label,
            priority: 3,
            active: true,
          },
        ],
        layout.nodes,
        overlay?.visitedSteps,
        stepLabelBoxes,
        edges.map(({ edge, geom }) => ({ key: edge.key, geom })),
      );
      const lbl = placed.get(active.edge.key);
      expect(lbl).toBeDefined();
      if (!lbl) continue;
      const ownDist = boxToPathDistance(lbl.box, densePaths.get(active.edge.key)!);
      expect(ownDist).toBeGreaterThanOrEqual(2);
      expect(ownDist).toBeLessThanOrEqual(12);
      for (const nb of nodeBoxes) expect(rectsOverlap(lbl.box, nb, 1)).toBe(false);
      for (const sb of stepLabelBoxes) expect(rectsOverlap(lbl.box, sb, 1)).toBe(false);
    }
  });
});
