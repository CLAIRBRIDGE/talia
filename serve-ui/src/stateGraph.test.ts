import { afterEach, beforeEach, describe, expect, test } from 'bun:test';
import { renderToStaticMarkup } from 'react-dom/server';
import recorded from '../fixtures/graph.recorded.json';
import {
  computeGraphEdgeGeometries,
  edgeLabelBox,
  formatEdgeReadout,
  type LabelBox,
  nearestEdgeKey,
  resolveEdgeLabels,
  resolveStepLabels,
  stateGraphContent,
} from './components/StateGraph';
import { scenarioOptions } from './components/Toolbar';
import {
  buildTraceOverlay,
  formatEdgeActions,
  graphOmittedSentence,
  isGraphOmitted,
  layoutStateGraph,
  MAX_DRAWN_GRAPH_STATES,
  type PlacedGraphNode,
  reducedBannerText,
  sampleSvgPath,
  shouldAutoOpenStateGraph,
  traceOmittedReasonText,
} from './stateGraph';
import {
  addView,
  applyModel,
  canvasFields,
  getState,
  initialState,
  removeView,
  stateGraphEntryOf,
  store,
  viewId,
} from './store';
import { fetchStateGraph } from './store/stateGraph';
import type { StateGraphAnswer, StateGraphData, TraceStep } from './types';

type RecordedGraphCase = {
  model: string;
  check?: {
    jobs: {
      property: string;
      scenario: string;
      actual: string;
      trace?: { steps: TraceStep[] } | null;
    }[];
  };
  answer: StateGraphAnswer;
};

const cases = recorded as unknown as Record<string, RecordedGraphCase>;

describe('state graph layout and trace overlay on recorded server answers', () => {
  test('holds: 7 states, 18 edges collapsed cleanly with deterministic BFS layers', () => {
    const answer = cases.holds.answer as StateGraphData;
    expect(isGraphOmitted(answer)).toBe(false);
    const layout = layoutStateGraph(answer);
    expect(layout.tooManyToDraw).toBe(false);
    expect(layout.nodes.length).toBe(7);
    expect(layout.nodes.find((n) => n.id === 0)?.layer).toBe(0);
    expect(layout.nodes.find((n) => n.id === 1)?.layer).toBe(1);
    expect(layout.edges.some((e) => e.from === 1 && e.to === 1)).toBe(true);
  });

  test('bug_with_trace: ends on graph state id 2 ([0, 1, 3, 2]) with no null exit', () => {
    const answer = cases.bug_with_trace.answer as StateGraphData;
    const jobTrace = cases.bug_with_trace.check?.jobs.find((j) => j.property === 'spec_lock.main')?.trace;
    const overlay = buildTraceOverlay(answer.traces?.[0], jobTrace?.steps);
    expect(overlay).not.toBeNull();
    expect(overlay?.states).toEqual([0, 1, 3, 2]);
    expect(overlay?.visitedSteps.get(0)).toEqual([0]);
    expect(overlay?.visitedSteps.get(1)).toEqual([1]);
    expect(overlay?.visitedSteps.get(3)).toEqual([2]);
    expect(overlay?.visitedSteps.get(2)).toEqual([3]);
    expect(overlay?.traversedEdges.get('3->2')).toEqual([3]);
    expect(overlay?.nullExit).toBeNull();
    const layout = layoutStateGraph(answer, false);
    expect(layout.nodes.length).toBe(7);
  });

  test('step_invariant: traces full edge path [0, 1, 2, 3, 4] including final jump edge 3->4', () => {
    const answer = cases.step_invariant.answer as StateGraphData;
    const jobTrace = cases.step_invariant.check?.jobs.find((j) => j.property === 'by_one')?.trace;
    const overlay = buildTraceOverlay(answer.traces?.[0], jobTrace?.steps);
    expect(overlay?.states).toEqual([0, 1, 2, 3, 4]);
    expect(overlay?.traversedEdges.get('3->4')).toEqual([4]);
    expect(overlay?.nullExit).toBeNull();
    expect(layoutStateGraph(answer).nodes.length).toBe(5);
  });

  test('step_to_a_stopped_state: traces [0, 1, 2, 3, null] with one outward exit arrow carrying changes', () => {
    const answer = cases.step_to_a_stopped_state.answer as StateGraphData;
    const jobTrace = cases.step_to_a_stopped_state.check?.jobs.find((j) => j.property === 'by_one')?.trace;
    const overlay = buildTraceOverlay(answer.traces?.[0], jobTrace?.steps);
    expect(overlay?.states).toEqual([0, 1, 2, 3, null]);
    expect(overlay?.nullExit).toEqual({
      fromId: 3,
      stepIndex: 4,
      actionLabel: 'jump',
      changesSummary: 'x=6',
    });
    expect(layoutStateGraph(answer, true).nodes.length).toBe(4);
  });

  test('lasso: captures loop start state 3 and loop back-edge 4->3', () => {
    const answer = cases.lasso.answer as StateGraphData;
    const overlay = buildTraceOverlay(answer.traces?.[0]);
    expect(overlay?.loop).toBe(3);
    expect(overlay?.loopStartId).toBe(3);
    expect(overlay?.loopBackEdgeKey).toBe('4->3');
    expect(overlay?.nullExit).toBeNull();
    const layout = layoutStateGraph(answer);
    expect(layout.nodes.length).toBe(5);
    expect(layout.nodes[0]?.lines.length).toBe(2);
  });

  test('reduced_symmetric and reduced_view: disclose reduction truthfully with no trace overlay', () => {
    const sym = cases.reduced_symmetric.answer as StateGraphData;
    expect(sym.reduced).toBe('symmetric');
    expect(sym.traces).toBeUndefined();
    expect(sym.traces_omitted?.length).toBe(2);
    expect(reducedBannerText(sym.reduced as string)).toContain('one state of each symmetric group');

    const view = cases.reduced_view.answer as StateGraphData;
    expect(view.reduced).toBe('view');
    expect(reducedBannerText(view.reduced as string)).toContain('view');
    expect(layoutStateGraph(view).nodes.length).toBe(3);
  });

  test('omitted cases (too_large, specs, not_run, and unknown future values) produce clear sentences', () => {
    for (const key of ['omitted_too_large', 'omitted_specs', 'omitted_not_run']) {
      const ans = cases[key]?.answer;
      expect(ans && isGraphOmitted(ans)).toBe(true);
      if (ans && isGraphOmitted(ans)) {
        const text = graphOmittedSentence(ans.omitted, ans.bytes, ans.limit_bytes);
        expect(text.length).toBeGreaterThan(15);
      }
    }
    const large = cases.omitted_too_large.answer;
    if (isGraphOmitted(large)) {
      const msg = graphOmittedSentence(large.omitted, large.bytes, large.limit_bytes);
      expect(msg).toContain('6.4 MB');
      expect(msg).toContain('200 KB');
    }
    const unknown = graphOmittedSentence('future_reason');
    expect(unknown.toLowerCase()).toContain('not available');
    expect(unknown).toContain('future_reason');
  });

  test('above MAX_DRAWN_GRAPH_STATES (24), layout flags tooManyToDraw instead of drawing a hairball', () => {
    const states = Array.from({ length: MAX_DRAWN_GRAPH_STATES + 1 }, (_, id) => ({
      id,
      initial: id === 0,
      values: { x: id },
    }));
    const layout = layoutStateGraph({
      limit_bytes: 200000,
      bytes: 1200,
      state_count: states.length,
      states,
      edges: [],
    });
    expect(layout.tooManyToDraw).toBe(true);
    expect(layout.nodes).toEqual([]);
  });
});

describe('state graph store integration', () => {
  const realFetch = globalThis.fetch;

  beforeEach(() => {
    store.setState(initialState, true);
  });

  afterEach(() => {
    globalThis.fetch = realFetch;
  });

  test('(4) provisional auto-open: opens after a finished drawable check when no enum machine exists, and closed stays closed', async () => {
    // Pure predicate checks
    expect(
      shouldAutoOpenStateGraph({
        machines: [],
        actions: [],
        properties: [],
        state: [],
      }),
    ).toBe(true);
    expect(
      shouldAutoOpenStateGraph({
        machines: [
          { state: 'holder', kind: 'tags', nodes: [], edges: [] },
          { state: 'flag', kind: 'bool', nodes: [], edges: [] },
        ],
        actions: [],
        properties: [],
        state: [],
      }),
    ).toBe(true);
    expect(
      shouldAutoOpenStateGraph({
        machines: [{ state: 'turn', kind: 'enum', nodes: [], edges: [] }],
        actions: [],
        properties: [],
        state: [],
      }),
    ).toBe(true);
    expect(
      shouldAutoOpenStateGraph({
        machines: [{ state: 'turn', nodes: [], edges: [] }],
        actions: [],
        properties: [],
        state: [],
      }),
    ).toBe(true);
    expect(shouldAutoOpenStateGraph(null)).toBe(false);

    // 1. Model load with fallback tags machine + refines does NOT open State graph before a check.
    await applyModel({
      sources: ['lease_lock.tal'],
      scenarios: ['main'],
      refines: [
        {
          spec: 'main',
          instance: 'spec_lock',
          reference: 'spec_lock.main',
          indexed: false,
          maps: [{ state: 'owner', text: 'holder' }],
          job: 'spec_lock.main',
        },
      ],
      model: {
        machines: [{ state: 'holder', kind: 'tags', nodes: [], edges: [] }],
        actions: [],
        properties: [],
        state: [],
      },
      diagnostics: [],
    });
    expect(getState().views).toEqual([{ kind: 'refinement', instance: 'spec_lock' }]);

    // 2. Finished check returning a drawable graph auto-opens State graph.
    globalThis.fetch = (async () =>
      new Response(JSON.stringify(cases.holds.answer), {
        status: 200,
        headers: { 'content-type': 'application/json' },
      })) as unknown as typeof fetch;

    store.setState(
      {
        ...getState(),
        reportId: 1,
        runs: [
          {
            id: 1,
            gen: getState().gen,
            scope: 'main',
            report: { jobs: [], graph_kept: true, run: 1 },
          },
        ],
      },
      true,
    );
    fetchStateGraph(getState());
    await Bun.sleep(10);
    expect(getState().views.some((v) => v.kind === 'graph')).toBe(true);

    // 3. Closing State graph sets graphDismissed; a second check does NOT re-open it.
    removeView(viewId(getState(), 'graph'));
    expect(getState().views.some((v) => v.kind === 'graph')).toBe(false);
    expect(getState().graphDismissed).toBe(true);

    store.setState(
      {
        ...getState(),
        reportId: 2,
        runs: [
          ...getState().runs,
          {
            id: 2,
            gen: getState().gen,
            scope: 'main',
            report: { jobs: [], graph_kept: true, run: 2 },
          },
        ],
      },
      true,
    );
    fetchStateGraph(getState());
    await Bun.sleep(10);
    expect(getState().views.some((v) => v.kind === 'graph')).toBe(false);

    // Explicitly re-opening via Add view clears graphDismissed.
    addView('graph');
    expect(getState().views.some((v) => v.kind === 'graph')).toBe(true);
    expect(getState().graphDismissed).toBe(false);

    // 4. An omitted graph answer does NOT auto-open State graph.
    store.setState(initialState, true);
    await applyModel({
      sources: ['near_limit.tal'],
      scenarios: ['main'],
      refines: [],
      model: { machines: [], actions: [], properties: [], state: [] },
      diagnostics: [],
    });
    globalThis.fetch = (async () =>
      new Response(JSON.stringify(cases.omitted_too_large.answer), {
        status: 200,
        headers: { 'content-type': 'application/json' },
      })) as unknown as typeof fetch;
    store.setState(
      {
        ...getState(),
        reportId: 1,
        runs: [
          {
            id: 1,
            gen: getState().gen,
            scope: 'main',
            report: { jobs: [], graph_kept: true, run: 1 },
          },
        ],
      },
      true,
    );
    fetchStateGraph(getState());
    await Bun.sleep(10);
    expect(getState().views.some((v) => v.kind === 'graph')).toBe(false);
  });

  test('a stopped run never returns a cached state graph entry', () => {
    store.setState(
      {
        ...initialState,
        gen: 1,
        reportId: 1,
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: { jobs: [], graph_kept: true, stopped: 'max_millis' },
          },
        ],
        stateGraphs: { 1: cases.holds.answer },
      },
      true,
    );
    expect(stateGraphEntryOf(getState())).toBeNull();
  });

  test('preview, stale runs, unrun_scenarios, and Rule 26 legend layout behave cleanly', async () => {
    await applyModel({
      sources: ['example.tal'],
      scenarios: ['main', 'helper'],
      unrun_scenarios: ['helper'],
      refines: [],
      model: { machines: [], actions: [], properties: [], state: [] },
      diagnostics: [],
    });
    expect(getState().unrunScenarios).toEqual(['helper']);

    const base = {
      ...initialState,
      gen: 2,
      views: [{ kind: 'graph' as const }],
      runs: [
        {
          id: 1,
          gen: 1,
          scope: 'main',
          report: { jobs: [], graph_kept: true },
        },
      ],
      stateGraphs: { 1: cases.holds.answer },
    };
    store.setState({ ...base, reportId: 'preview' }, true);
    const previewHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(previewHtml).toContain('This view needs a full check of the current model. Press Run check.');
    expect(previewHtml).not.toContain('No completed check yet');

    store.setState({ ...base, reportId: 1 }, true);
    expect(stateGraphEntryOf(getState())).toBeNull();
    const staleHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(staleHtml).toContain('The model changed since this check ran. Press Run check.');

    // Rule 26: no decorative horizontal rule above the legend when rendered; B3 exact hidden-arrow count & merged note
    store.setState({ ...base, gen: 1, reportId: 1 }, true);
    const liveHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(liveHtml).not.toContain('x1="0" y1="0" x2="');
    expect(liveHtml).not.toContain('outline:none');
    expect(liveHtml).not.toContain('outline: none');
    expect(liveHtml).not.toContain('font-size="9.5"');
    expect(liveHtml).toContain('7 states, 18 edges (16 arrows: actions of one pair merged)');
    expect(liveHtml).toContain('Labels of 16 of 16 arrows are hidden');
    expect(liveHtml).not.toContain('Edge labels hidden for');

    // B3 on bug_with_trace: 22 edges -> 18 arrows, 3 trace arrows shown -> 15 of 18 arrows hidden
    store.setState(
      {
        ...base,
        gen: 1,
        reportId: 1,
        jobIndex: 0,
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: {
              jobs: [
                {
                  property: 'spec_lock.main',
                  scenario: 'main',
                  actual: 'Counterexample',
                  matched: false,
                },
              ],
              graph_kept: true,
            },
          },
        ],
        stateGraphs: { 1: cases.bug_with_trace.answer },
      },
      true,
    );
    const bugHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(bugHtml).toContain('7 states, 22 edges (18 arrows: actions of one pair merged)');
    expect(bugHtml).toContain('Labels of 15 of 18 arrows are hidden');
  });
});

function pointInNodeBox(pt: { x: number; y: number }, node: PlacedGraphNode): boolean {
  const left = node.x - node.w / 2;
  const right = node.x + node.w / 2;
  const top = node.y - node.h / 2;
  const bottom = node.y + node.h / 2;
  return pt.x > left && pt.x < right && pt.y > top && pt.y < bottom;
}

function boxesIntersect(a: LabelBox, b: LabelBox): boolean {
  return a.x < b.x + b.w && a.x + a.w > b.x && a.y < b.y + b.h && a.y + a.h > b.y;
}

function assertZeroBoxCrossings(data: StateGraphData, label: string): void {
  const layout = layoutStateGraph(data, Boolean(data.traces?.some((t) => t.states.includes(null))));
  expect(layout.tooManyToDraw).toBe(false);
  const geometries = computeGraphEdgeGeometries(layout);
  expect(geometries.length).toBe(layout.edges.length);

  for (const { edge, geom } of geometries) {
    const pts = sampleSvgPath(geom.d, 50, 0.04, 0.96);
    expect(pts.length).toBe(50);
    for (const pt of pts) {
      for (const node of layout.nodes) {
        if (node.id === edge.from || node.id === edge.to) continue;
        if (pointInNodeBox(pt, node)) {
          throw new Error(
            `${label}: edge ${edge.key} crosses non-endpoint box #${node.id} at (${pt.x.toFixed(1)}, ${pt.y.toFixed(1)})`,
          );
        }
      }
    }
  }
}

describe('B1: no edge crosses any non-endpoint state box', () => {
  test('all 9 recorded graphed answers (including live_column and diehard) have zero edge-through-box crossings', () => {
    const graphedKeys = Object.entries(cases)
      .filter(([, entry]) => !isGraphOmitted(entry.answer))
      .map(([k]) => k);
    expect(graphedKeys.length).toBe(9);

    for (const key of graphedKeys) {
      const data = cases[key]?.answer as StateGraphData;
      assertZeroBoxCrossings(data, key);
    }
  });

  test('synthetic 4-node-row with non-adjacent same-row edges has zero box crossings', () => {
    const syntheticFourRow: StateGraphData = {
      limit_bytes: 200000,
      bytes: 512,
      state_count: 5,
      states: [
        { id: 0, initial: true, values: { s: 'init' } },
        { id: 1, initial: false, values: { s: 'a', k: 1 } },
        { id: 2, initial: false, values: { s: 'b', k: 2 } },
        { id: 3, initial: false, values: { s: 'c', k: 3 } },
        { id: 4, initial: false, values: { s: 'd', k: 4 } },
      ],
      edges: [
        [0, 1, 'go'],
        [0, 2, 'go'],
        [0, 3, 'go'],
        [0, 4, 'go'],
        [1, 3, 'skip2'],
        [3, 1, 'back2'],
        [1, 4, 'skip3'],
        [4, 1, 'back3'],
        [2, 4, 'hop'],
      ],
    };
    const layout = layoutStateGraph(syntheticFourRow);
    // All 4 states in layer 1 stay in one horizontal row (same y).
    const layer1 = layout.nodes.filter((n) => n.layer === 1);
    expect(layer1.length).toBe(4);
    expect(new Set(layer1.map((n) => n.y)).size).toBe(1);
    assertZeroBoxCrossings(syntheticFourRow, 'synthetic-4-node-row');
  });

  test('synthetic multi-layer graph with interior-to-root and downward skip edges has zero box crossings', () => {
    const syntheticMultiLayer: StateGraphData = {
      limit_bytes: 200000,
      bytes: 700,
      state_count: 8,
      states: [
        { id: 0, initial: true, values: { step: 0 } },
        { id: 1, initial: false, values: { step: 1, lane: 'L' } },
        { id: 2, initial: false, values: { step: 1, lane: 'R' } },
        { id: 3, initial: false, values: { step: 2, lane: 'L' } },
        { id: 4, initial: false, values: { step: 2, lane: 'M' } },
        { id: 5, initial: false, values: { step: 2, lane: 'R' } },
        { id: 6, initial: false, values: { step: 3, lane: 'M' } },
        { id: 7, initial: false, values: { step: 99, disconnected: true } },
      ],
      edges: [
        [0, 1, 'a'],
        [0, 2, 'b'],
        [1, 3, 'c'],
        [1, 4, 'd'],
        [2, 5, 'e'],
        [4, 6, 'f'],
        // Multi-layer upward edges from outer and interior nodes:
        [6, 0, 'reset_all'],
        [4, 0, 'abort_mid'],
        [5, 0, 'abort_right'],
        // Multi-layer downward edge (into unreachable bottom layer):
        [7, 0, 'recover'],
        [1, 6, 'fast_forward'],
      ],
    };
    assertZeroBoxCrossings(syntheticMultiLayer, 'synthetic-multi-layer');
  });

  test('(1) two long edges entering the same state on the same side (S5) stay well spaced and keep distinct arrival segments', () => {
    const s5: StateGraphData = {
      limit_bytes: 200000,
      bytes: 500,
      state_count: 6,
      states: [
        { id: 0, initial: true, values: { s: 0 } },
        { id: 1, initial: false, values: { s: 1 } },
        { id: 2, initial: false, values: { s: 2 } },
        { id: 3, initial: false, values: { s: 3 } },
        { id: 4, initial: false, values: { s: 4 } },
        { id: 5, initial: false, values: { s: 5 } },
      ],
      edges: [
        [0, 1, 'step'],
        [1, 2, 'step'],
        [2, 3, 'step'],
        [3, 4, 'step'],
        [4, 5, 'step'],
        [3, 0, 'reset_short'],
        [5, 0, 'reset_long'],
      ],
    };
    assertZeroBoxCrossings(s5, 'S5-parallel-long-edges');
    const layout = layoutStateGraph(s5);
    const geoms = computeGraphEdgeGeometries(layout);
    const g30 = geoms.find((g) => g.edge.key === '3->0')?.geom;
    const g50 = geoms.find((g) => g.edge.key === '5->0')?.geom;
    expect(g30 && g50).toBeTruthy();
    if (!g30 || !g50) return;

    const pts30 = sampleSvgPath(g30.d, 100, 0, 1);
    const pts50 = sampleSvgPath(g50.d, 100, 0, 1);
    // Arrival endpoints into state 0 must be clearly separated (not sharing one arrowhead).
    const end30 = pts30[pts30.length - 1] as { x: number; y: number };
    const end50 = pts50[pts50.length - 1] as { x: number; y: number };
    expect(Math.hypot(end30.x - end50.x, end30.y - end50.y)).toBeGreaterThanOrEqual(8);

    // Parallel rails must stay separated (no shared segment within 6px over >15% of the path).
    const closeCount = pts30.filter((p) => pts50.some((q) => Math.hypot(p.x - q.x, p.y - q.y) < 6)).length;
    expect(closeCount / pts30.length).toBeLessThan(0.15);
  });
});

describe('B2 and (2): no two visible edge labels overlap and no visible edge label overlaps any state box', () => {
  function assertZeroLabelOverlaps(
    data: StateGraphData,
    visibleFilter: (edgeKey: string, fromId: number) => boolean,
    label: string,
  ): void {
    const overlay = data.reduced ? null : buildTraceOverlay(data.traces?.[0]);
    const layout = layoutStateGraph(data, Boolean(overlay?.nullExit));
    const geoms = computeGraphEdgeGeometries(layout);

    const items: {
      key: string;
      from: number;
      to: number;
      geom: (typeof geoms)[number]['geom'];
      text: string;
      priority: number;
    }[] = [];

    for (const { edge, geom } of geoms) {
      if (!visibleFilter(edge.key, edge.from)) continue;
      const isLoopBack = overlay?.loopBackEdgeKey === edge.key;
      const text = `${isLoopBack ? '↺ ' : ''}${formatEdgeActions(edge.actions, 2)}`;
      items.push({
        key: edge.key,
        from: edge.from,
        to: edge.to,
        geom,
        text,
        priority: overlay?.traversedEdges.has(edge.key) ? 2 : 0,
      });
    }

    const stepLabels = resolveStepLabels(layout, overlay, geoms);
    const stepBoxes = [...stepLabels.values()].map((s) => s.box);
    const placed = resolveEdgeLabels(
      items,
      layout.nodes,
      overlay?.visitedSteps,
      stepBoxes,
      geoms.map(({ edge, geom }) => ({ key: edge.key, geom })),
    );
    if (items.length > 0) expect(placed.size).toBeGreaterThan(0);
    const entries = items.flatMap((item) => {
      const p = placed.get(item.key);
      if (!p) return [];
      const box = edgeLabelBox(p.lx, p.ly, p.anchor, item.text);
      return [{ key: item.key, text: item.text, box }];
    });

    for (let i = 0; i < entries.length; i++) {
      for (let j = i + 1; j < entries.length; j++) {
        const ea = entries[i];
        const eb = entries[j];
        if (!ea || !eb) continue;
        if (boxesIntersect(ea.box, eb.box)) {
          throw new Error(
            `${label}: labels for ${ea.key} (${ea.text}) and ${eb.key} (${eb.text}) overlap: ${JSON.stringify(ea.box)} vs ${JSON.stringify(eb.box)}`,
          );
        }
      }
      const ea = entries[i];
      if (!ea) continue;
      for (const node of layout.nodes) {
        const nodeBox: LabelBox = {
          x: node.x - node.w / 2,
          y: node.y - node.h / 2,
          w: node.w,
          h: node.h,
        };
        if (boxesIntersect(ea.box, nodeBox)) {
          throw new Error(
            `${label}: label for ${ea.key} (${ea.text}) overlaps state box #${node.id}: ${JSON.stringify(ea.box)} vs ${JSON.stringify(nodeBox)}`,
          );
        }
      }
      for (const [nodeId, sl] of stepLabels.entries()) {
        if (boxesIntersect(ea.box, sl.box)) {
          throw new Error(
            `${label}: label for ${ea.key} (${ea.text}) overlaps step label for #${nodeId} (${sl.text}): ${JSON.stringify(ea.box)} vs ${JSON.stringify(sl.box)}`,
          );
        }
      }
    }
  }

  test('no arrow path crosses any step label box across all recorded graphed answers (including live_column)', () => {
    const graphed = Object.entries(cases).filter(([, entry]) => !isGraphOmitted(entry.answer));
    expect(graphed.some(([k]) => k === 'live_column')).toBe(true);

    for (const [key, entry] of graphed) {
      const data = entry.answer as StateGraphData;
      const overlay = data.reduced ? null : buildTraceOverlay(data.traces?.[0]);
      if (!overlay) continue;
      const layout = layoutStateGraph(data, Boolean(overlay.nullExit));
      const geoms = computeGraphEdgeGeometries(layout);
      const stepLabels = resolveStepLabels(layout, overlay, geoms);
      expect(stepLabels.size).toBe(overlay.visitedSteps.size);

      const stepEntries = [...stepLabels.entries()];
      for (let i = 0; i < stepEntries.length; i++) {
        const [idA, slA] = stepEntries[i] as [number, (typeof stepEntries)[number][1]];
        expect(slA.box.x).toBeGreaterThanOrEqual(0);
        expect(slA.box.x + slA.box.w).toBeLessThanOrEqual(layout.bodyW);
        // Zero arrow path points through any step label box
        for (const { edge, geom } of geoms) {
          const pts = sampleSvgPath(geom.d, 100, 0, 1);
          for (const pt of pts) {
            if (
              pt.x > slA.box.x &&
              pt.x < slA.box.x + slA.box.w &&
              pt.y > slA.box.y &&
              pt.y < slA.box.y + slA.box.h
            ) {
              throw new Error(
                `${key}: edge ${edge.key} crosses step label #${idA} (${slA.text}) at (${pt.x.toFixed(1)}, ${pt.y.toFixed(1)}) vs ${JSON.stringify(slA.box)}`,
              );
            }
          }
        }
        // Zero overlap with any state box
        for (const node of layout.nodes) {
          const nodeBox: LabelBox = {
            x: node.x - node.w / 2,
            y: node.y - node.h / 2,
            w: node.w,
            h: node.h,
          };
          if (boxesIntersect(slA.box, nodeBox)) {
            throw new Error(
              `${key}: step label #${idA} (${slA.text}) overlaps state box #${node.id}: ${JSON.stringify(slA.box)} vs ${JSON.stringify(nodeBox)}`,
            );
          }
        }
        // Zero overlap with any other step label
        for (let j = i + 1; j < stepEntries.length; j++) {
          const [idB, slB] = stepEntries[j] as [number, (typeof stepEntries)[number][1]];
          if (boxesIntersect(slA.box, slB.box)) {
            throw new Error(
              `${key}: step labels #${idA} (${slA.text}) and #${idB} (${slB.text}) overlap: ${JSON.stringify(slA.box)} vs ${JSON.stringify(slB.box)}`,
            );
          }
        }
      }
    }
  });

  test('all recorded answers with <= 14 edges have zero overlapping labels', () => {
    for (const [key, entry] of Object.entries(cases)) {
      if (isGraphOmitted(entry.answer)) continue;
      const data = entry.answer;
      const layout = layoutStateGraph(data);
      if (layout.edges.length <= 14) {
        assertZeroLabelOverlaps(data, () => true, key);
      }
    }
  });

  test('holds and bug_with_trace have zero overlapping labels for (trace edges + hovered state outgoing edges) on every state', () => {
    for (const key of ['holds', 'bug_with_trace'] as const) {
      const data = cases[key].answer as StateGraphData;
      const overlay = buildTraceOverlay(data.traces?.[0]);
      for (const state of data.states) {
        assertZeroLabelOverlaps(
          data,
          (edgeKey, fromId) => Boolean(overlay?.traversedEdges.has(edgeKey)) || fromId === state.id,
          `${key} hover=#${state.id}`,
        );
      }
    }
  });
});

describe('small review fixes and edge cases (a)–(i)', () => {
  const realFetch = globalThis.fetch;

  beforeEach(() => {
    store.setState(initialState, true);
  });

  afterEach(() => {
    globalThis.fetch = realFetch;
  });

  test('(e) formatEdgeActions preserves module qualifiers when short names would collide', () => {
    expect(formatEdgeActions(['a.acquire', 'b.acquire'])).toBe('a.acquire, b.acquire');
    expect(formatEdgeActions(['lease_lock.acquire', 'tick'])).toBe('acquire, tick');
    expect(formatEdgeActions(['a.acquire', 'a.acquire'])).toBe('acquire');
    expect(formatEdgeActions(['a.acquire', 'b.acquire', 'c.release'], 2)).toBe('a.acquire, b.acquire +1');
  });

  test('(c) Toolbar labels unrun_scenarios as "(no spec runs it)"', async () => {
    await applyModel({
      sources: ['example.tal'],
      scenarios: ['main', 'helper'],
      unrun_scenarios: ['helper'],
      refines: [],
      model: { machines: [], actions: [], properties: [], state: [] },
      diagnostics: [],
    });
    const opts = scenarioOptions(getState().scenarios, getState().unrunScenarios);
    expect(opts).toEqual([
      { value: '', text: 'All scenarios' },
      { value: 'main', text: 'main' },
      { value: 'helper', text: 'helper (no spec runs it)' },
    ]);
  });

  test('(d) plain English traces_omitted, updated incomplete sentence, and >24 states cap message', () => {
    expect(traceOmittedReasonText('not_stored')).toBe('the search kept no state ids for this trace');
    expect(traceOmittedReasonText('reduced')).toBe('the graph is reduced');
    expect(traceOmittedReasonText('other_code')).toBe('other_code');

    const incomplete = graphOmittedSentence('incomplete');
    expect(incomplete).toBe('Not available: the search did not finish before completing the state graph.');
    expect(incomplete).not.toContain('larger budget');

    const states = Array.from({ length: MAX_DRAWN_GRAPH_STATES + 1 }, (_, id) => ({
      id,
      initial: id === 0,
      values: { x: id },
    }));
    store.setState(
      {
        ...initialState,
        gen: 1,
        reportId: 1,
        views: [{ kind: 'graph' }],
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: { jobs: [], graph_kept: true },
          },
        ],
        stateGraphs: {
          1: {
            limit_bytes: 200000,
            bytes: 12000,
            state_count: states.length,
            states,
            edges: [],
            traces_omitted: [{ job: 'safe', reason: 'not_stored' }],
          },
        },
      },
      true,
    );
    const html = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(html).toContain('state graph JSON is 12 KB');
    expect(html).toContain('the search kept no state ids for this trace');
  });

  test('(b) expected counterexample (matched: true, actual: Counterexample) does not use bad tone', () => {
    const lassoData = cases.lasso.answer as StateGraphData;
    store.setState(
      {
        ...initialState,
        gen: 1,
        reportId: 1,
        jobIndex: 0,
        views: [{ kind: 'graph' }],
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: {
              jobs: [
                {
                  property: 'settles',
                  scenario: 'main',
                  actual: 'Counterexample',
                  matched: true,
                },
              ],
              graph_kept: true,
            },
          },
        ],
        stateGraphs: { 1: lassoData },
      },
      true,
    );
    const expectedHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(expectedHtml).toContain('stroke="var(--mark-ink)"');
    expect(expectedHtml).not.toContain('stroke="var(--violation)"');
    expect(expectedHtml).not.toContain('-bad)');
    expect(expectedHtml).not.toContain('font-size="9.5"');

    // Unexpected counterexample (matched: false) uses violation red.
    store.setState(
      {
        ...getState(),
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: {
              jobs: [
                {
                  property: 'settles',
                  scenario: 'main',
                  actual: 'Counterexample',
                  matched: false,
                },
              ],
              graph_kept: true,
            },
          },
        ],
      },
      true,
    );
    const failedHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(failedHtml).toContain('stroke="var(--violation)"');
    expect(failedHtml).toContain('-bad)');
  });

  test('(f) active trace highlight and jump prompt only apply when !s.walk and overlay.job === job.property', () => {
    const lassoData = cases.lasso.answer as StateGraphData;
    const lassoSteps = cases.lasso.check?.jobs.find((j) => j.property === 'settles')?.trace?.steps ?? [];
    const base = {
      ...initialState,
      gen: 1,
      reportId: 1 as const,
      jobIndex: 0,
      step: 3,
      views: [{ kind: 'graph' as const }],
      runs: [
        {
          id: 1,
          gen: 1,
          scope: 'main',
          report: {
            jobs: [
              {
                property: 'settles',
                scenario: 'main',
                actual: 'Counterexample' as const,
                matched: true,
                trace: { steps: lassoSteps },
              },
              {
                property: 'other_prop',
                scenario: 'main',
                actual: 'Holds' as const,
                matched: true,
              },
            ],
            graph_kept: true,
          },
        },
      ],
      stateGraphs: { 1: lassoData },
    };

    // Matching job & no walk: active step is highlighted and jump prompt shown.
    store.setState(base, true);
    const matchingHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(matchingHtml).toContain('fill="var(--mark)"');
    expect(matchingHtml).toContain('Click any highlighted state to jump to its step.');

    // Different job selected: fallback trace is shown, but active step highlight & jump prompt are disabled.
    store.setState({ ...base, jobIndex: 1 }, true);
    const otherJobHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(otherJobHtml).not.toContain('fill="var(--mark)"');
    expect(otherJobHtml).not.toContain('Click any highlighted state to jump to its step.');

    // Active walk: active step highlight & jump prompt are disabled.
    store.setState(
      {
        ...base,
        walk: {
          scenario: 'main',
          states: new Map(),
          history: [],
          transitions: [],
          failing: null,
        },
      },
      true,
    );
    const walkHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(walkHtml).not.toContain('fill="var(--mark)"');
    expect(walkHtml).not.toContain('Click any highlighted state to jump to its step.');
  });

  test('(i) trace step with no matching edge and trace of only [null] render cleanly without inventing edges', () => {
    const missingEdgeGraph: StateGraphData = {
      limit_bytes: 200000,
      bytes: 200,
      state_count: 2,
      states: [
        { id: 0, initial: true, values: { x: 0 } },
        { id: 1, initial: false, values: { x: 1 } },
      ],
      edges: [],
      traces: [{ job: 'safe', states: [0, 1] }],
    };
    const missingOverlay = buildTraceOverlay(missingEdgeGraph.traces?.[0]);
    expect(missingOverlay?.visitedSteps.get(0)).toEqual([0]);
    expect(missingOverlay?.visitedSteps.get(1)).toEqual([1]);
    expect(missingOverlay?.traversedEdges.get('0->1')).toEqual([1]);
    store.setState(
      {
        ...initialState,
        gen: 1,
        reportId: 1,
        views: [{ kind: 'graph' }],
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: { jobs: [], graph_kept: true },
          },
        ],
        stateGraphs: { 1: missingEdgeGraph },
      },
      true,
    );
    const missingHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(missingHtml).toContain('step 0');
    expect(missingHtml).toContain('step 1');
    expect(missingHtml).not.toContain('0-&gt;1');

    const nullOnlyGraph: StateGraphData = {
      limit_bytes: 200000,
      bytes: 180,
      state_count: 1,
      states: [{ id: 0, initial: true, values: { x: 0 } }],
      edges: [],
      traces: [{ job: 'safe', states: [null] }],
    };
    const nullOverlay = buildTraceOverlay(nullOnlyGraph.traces?.[0]);
    expect(nullOverlay?.visitedSteps.size).toBe(0);
    expect(nullOverlay?.traversedEdges.size).toBe(0);
    expect(nullOverlay?.nullExit).toBeNull();
    store.setState({ ...getState(), stateGraphs: { 1: nullOnlyGraph } }, true);
    const nullHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(nullHtml).toContain('trace states are not stored in this graph');
  });

  test('(i) 409 evicted and 422 failed sentences render truthfully', () => {
    const base = {
      ...initialState,
      gen: 1,
      reportId: 1 as const,
      views: [{ kind: 'graph' as const }],
      runs: [
        {
          id: 1,
          gen: 1,
          scope: 'main',
          report: { jobs: [], graph_kept: true },
        },
      ],
    };
    store.setState({ ...base, stateGraphs: { 1: 'evicted' } }, true);
    const evictedHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(evictedHtml).toContain('no longer held on the server');
    expect(evictedHtml).toContain('Run check');

    store.setState({ ...base, stateGraphs: { 1: 'failed' } }, true);
    const failedHtml = renderToStaticMarkup(stateGraphContent(canvasFields(getState())).body);
    expect(failedHtml).toContain('Could not load the state graph from the server.');
  });

  test('(i) late /api/graph response is dropped after applyModel', async () => {
    let resolveFetch!: (res: Response) => void;
    globalThis.fetch = (() =>
      new Promise<Response>((resolve) => {
        resolveFetch = resolve;
      })) as unknown as typeof fetch;

    store.setState(
      {
        ...initialState,
        gen: 1,
        reportId: 1,
        views: [{ kind: 'graph' }],
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: { jobs: [], graph_kept: true, run: 1 },
          },
        ],
        stateGraphs: {},
      },
      true,
    );
    fetchStateGraph(getState());
    expect(getState().stateGraphs[1]).toBe('loading');

    // Model reloads before the first /api/graph request settles.
    await applyModel({
      sources: ['new_model.tal'],
      scenarios: ['main'],
      refines: [],
      model: { machines: [], actions: [], properties: [], state: [] },
      diagnostics: [],
    });
    expect(getState().stateGraphs).toEqual({});

    // Late response arrives and must be ignored.
    resolveFetch(
      new Response(JSON.stringify(cases.holds.answer), {
        status: 200,
        headers: { 'content-type': 'application/json' },
      }),
    );
    await Promise.resolve();
    await Promise.resolve();
    expect(getState().stateGraphs).toEqual({});
  });

  test('dense asymmetric multi-layer graph sizes left and right margins per side with compact railStep and zero crossings', () => {
    // 10-layer chain with many right-side multi-layer back-edges (similar to DieHard): left side has no multi-layer rails.
    const states = Array.from({ length: 10 }, (_, id) => ({
      id,
      initial: id === 0,
      values: { small: id % 4, big: id % 6 },
    }));
    const edges: [number, number, string][] = [];
    for (let i = 0; i < 9; i++) edges.push([i, i + 1, 'step']);
    for (let i = 2; i < 10; i++) edges.push([i, 0, 'empty']);
    for (let i = 4; i < 10; i++) edges.push([i, 1, 'fill']);
    const dense: StateGraphData = {
      limit_bytes: 200000,
      bytes: 1200,
      state_count: states.length,
      states,
      edges,
      traces: [],
    };
    const layout = layoutStateGraph(dense);
    expect(layout.railStep).toBeLessThanOrEqual(14);
    expect(layout.rightMargin).toBeGreaterThan(layout.leftMargin);
    expect(layout.leftMargin).toBeLessThanOrEqual(48);

    const geoms = computeGraphEdgeGeometries(layout);
    for (const { edge, geom } of geoms) {
      const pts = sampleSvgPath(geom.d, 30);
      for (const node of layout.nodes) {
        if (node.id === edge.from || node.id === edge.to) continue;
        for (const pt of pts) {
          expect(pointInNodeBox(pt, node)).toBe(false);
        }
      }
    }
  });

  test('nearestEdgeKey picks the geometrically closest edge at a crossing and formatEdgeReadout names full values and all merged actions', () => {
    const crossing = [
      {
        key: 'a->b',
        pts: [
          { x: 0, y: 0 },
          { x: 100, y: 100 },
        ],
      },
      {
        key: 'c->d',
        pts: [
          { x: 0, y: 100 },
          { x: 100, y: 0 },
        ],
      },
    ];
    // Near (20, 22) is 1.4 px from a->b and ~41 px from c->d
    expect(nearestEdgeKey({ x: 20, y: 22 }, crossing, 8)).toBe('a->b');
    // Near (20, 78) is 1.4 px from c->d and ~41 px from a->b
    expect(nearestEdgeKey({ x: 20, y: 78 }, crossing, 8)).toBe('c->d');
    // Near (52, 46) right beside the X crossing is closer to c->d (x+y=100 -> d=1.41) than a->b (x=y -> d=4.24)
    expect(nearestEdgeKey({ x: 52, y: 46 }, crossing, 8)).toBe('c->d');
    // Beyond maxDist returns null
    expect(nearestEdgeKey({ x: 50, y: 0 }, crossing, 8)).toBeNull();

    // Full state values and ALL merged actions (no +N truncation) appear in the edge readout.
    const layout = layoutStateGraph(cases.diehard.answer as StateGraphData);
    const merged = layout.edges.find((e) => e.actions.length >= 3);
    expect(merged).toBeDefined();
    if (merged) {
      const byId = new Map(layout.nodes.map((n) => [n.id, n]));
      const text = formatEdgeReadout(merged, byId.get(merged.from), byId.get(merged.to), false);
      expect(text).toContain(byId.get(merged.from)!.full);
      expect(text).toContain(byId.get(merged.to)!.full);
      expect(text).not.toContain('+');
      for (const act of new Set(merged.actions)) {
        expect(text).toContain(act);
      }
      const symText = formatEdgeReadout(
        merged,
        byId.get(merged.from),
        byId.get(merged.to),
        false,
        'symmetric',
      );
      expect(symText).toContain('each state stands for a symmetric group');
      const viewText = formatEdgeReadout(merged, byId.get(merged.from), byId.get(merged.to), false, 'view');
      expect(viewText).toContain('each state stands for a group');
    }
  });
});
