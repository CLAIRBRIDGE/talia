import { beforeEach, describe, expect, test } from 'bun:test';
import { renderToStaticMarkup } from 'react-dom/server';
import recorded from '../fixtures/refinement.recorded.json';
import { checkRowKey } from './components/Rail';
import { refinementContent } from './components/Refinement';
import {
  checkStateOf,
  computeRefinementConcreteGeoms,
  formatActionCounts,
  formatConcreteValues,
  formatMappedKey,
  isOmitted,
  layoutRefinement,
  MAX_DRAWN_BANDS,
  MAX_DRAWN_STATES,
  omittedSentence,
  resolveRefinementLabels,
} from './refinement';
import {
  addView,
  applyModel,
  canvasFields,
  getState,
  initialState,
  refinementKey,
  removeView,
  store,
} from './store';
import { checkRequest } from './store/checks';
import { refinementEntryOf } from './store/refinement';
import type { RefinementAnswer, RefinementViewData, RefinesClause } from './types';
import { boxToPathDistance } from './sheetRouter';
import { sampleSvgPathDense } from './stateGraph';
import { refinementReason } from './views';

type RecordedCase = {
  model: string;
  refines: RefinesClause[];
  answer: RefinementAnswer;
};

const cases = recorded as unknown as Record<string, RecordedCase>;

describe('refinement layout and formatting on recorded server answers', () => {
  test('holds (full form): 7 concrete states, 3 groups, all crossings reference_step true', () => {
    const answer = cases.holds.answer as RefinementViewData;
    expect(isOmitted(answer)).toBe(false);
    expect(answer.form).toBe('full');
    const layout = layoutRefinement(answer);
    expect(layout.mode).toBe('detailed');
    expect(layout.groupHeader).toBe('owner');
    expect(layout.groups.map((g) => g.label)).toEqual(['None', 'Some(1)', 'Some(2)']);
    expect(layout.groups.map((g) => g.count)).toEqual([3, 2, 2]);
    expect(layout.states.length).toBe(7);
    expect(layout.crossings.every((c) => c.reference_step)).toBe(true);
    expect(layout.concreteEdges.some((e) => e.internal && e.from === e.to)).toBe(true);
    expect(layout.bodyW).toBeGreaterThan(500);
    expect(layout.bodyH).toBeGreaterThan(200);
  });

  test('fails (full form): detects both failing crossings with reference_step false and violation', () => {
    const answer = cases.fails.answer as RefinementViewData;
    expect(answer.form).toBe('full');
    const violIdx = answer.violation?.crossing;
    expect(typeof violIdx).toBe('number');
    expect(answer.crossing[violIdx as number]?.reference_step).toBe(false);
    const layout = layoutRefinement(answer);
    expect(layout.mode).toBe('detailed');
    const badCrossings = layout.crossings.filter((c) => checkStateOf(c.reference_step) === 'forbidden');
    expect(badCrossings.length).toBe(2);
    const badConcrete = layout.concreteEdges.filter((e) => !e.internal && e.stepState === 'forbidden');
    expect(badConcrete.length).toBe(2);
  });

  test('start_fails (full form): surfaces failing initial state on both group and concrete node', () => {
    const answer = cases.start_fails.answer as RefinementViewData;
    expect(answer.form).toBe('full');
    const layout = layoutRefinement(answer);
    expect(layout.mode).toBe('detailed');
    expect(layout.groups[0]?.initial).toBe(1);
    expect(layout.groups[0]?.initialFailed).toBe(1);
    const initState = layout.states.find((s) => s.initial);
    expect(initState?.referenceInit).toBe('forbidden');
  });

  test('counts_form (counts form): reads form explicitly and uses summary layout with no concrete nodes', () => {
    const answer = cases.counts_form.answer as RefinementViewData;
    expect(answer.form).toBe('counts');
    expect(answer.full_bytes).toBeGreaterThan(answer.full_limit_bytes);
    const layout = layoutRefinement(answer);
    expect(layout.mode).toBe('summary');
    expect(layout.groupHeader).toBe('on');
    expect(layout.groups.map((g) => g.count)).toEqual([36001, 36000]);
    expect(layout.states).toEqual([]);
    expect(layout.concreteEdges).toEqual([]);
  });

  test('second_clause: isolates naive_lock from spec_lock and shows failing crossings', () => {
    expect(cases.second_clause.refines.map((r) => r.instance)).toEqual(['spec_lock', 'naive_lock']);
    const answer = cases.second_clause.answer as RefinementViewData;
    expect(answer.instance).toBe('naive_lock');
    const layout = layoutRefinement(answer);
    expect(layout.mode).toBe('detailed');
    expect(layout.crossings.filter((c) => checkStateOf(c.reference_step) === 'forbidden').length).toBe(2);
  });

  test('own_spec (full form): 6 concrete states, 3 groups, all crossings reference_step true', () => {
    const answer = cases.own_spec.answer as RefinementViewData;
    expect(answer.form).toBe('full');
    expect(answer.state_count).toBe(6);
    const layout = layoutRefinement(answer);
    expect(layout.mode).toBe('detailed');
    expect(layout.states.length).toBe(6);
    expect(layout.crossings.every((c) => checkStateOf(c.reference_step) === 'allowed')).toBe(true);
  });

  test('error_form (recorded): distinguishes reference_step true, false, and null with error message', () => {
    const answer = cases.error_form.answer as RefinementViewData;
    expect(answer.form).toBe('full');
    expect(answer.errors?.length).toBe(1);
    const layout = layoutRefinement(answer);
    expect(layout.mode).toBe('detailed');
    expect(layout.crossings.map((c) => checkStateOf(c.reference_step))).toEqual([
      'allowed',
      'forbidden',
      'error',
    ]);
    expect(layout.crossingErrorByIndex.get(2)).toBe('division requires a positive divisor');
    const errEdge = layout.concreteEdges.find((e) => !e.internal && e.stepState === 'error');
    expect(errEdge?.stepError).toBe('division requires a positive divisor');
  });

  test('every recorded omitted case maps to a clear non-empty reason sentence', () => {
    const omittedKeys = Object.keys(cases).filter((k) => k.startsWith('omitted_'));
    expect(omittedKeys.length).toBe(11);
    for (const k of omittedKeys) {
      const answer = cases[k].answer;
      expect(isOmitted(answer)).toBe(true);
      if (isOmitted(answer)) {
        const sentence = omittedSentence(answer.omitted);
        expect(sentence.length).toBeGreaterThan(15);
      }
    }
  });

  test('value formatting helpers stay concise and deterministic', () => {
    expect(formatMappedKey({ owner: { record: 'Some', fields: { value: 1 } } })).toEqual({
      header: 'owner',
      text: 'Some(1)',
    });
    expect(formatMappedKey({ a: 1, b: true })).toEqual({
      header: null,
      text: 'a=1, b=true',
    });
    expect(formatConcreteValues({ holder: { record: 'None', fields: {} }, ttl: 0 })).toBe(
      'holder=None, ttl=0',
    );
    expect(formatActionCounts({ 'lease_lock.release': 2, tick: 1 })).toBe('release ×2, tick');
  });

  test('unknown omitted values render as not available with the exact reason text shown', () => {
    const sentence = omittedSentence('merged_specs_v2');
    expect(sentence.toLowerCase()).toContain('not available');
    expect(sentence).toContain('merged_specs_v2');
  });

  test('null or missing reference_step and reference_init are treated as a third error state, never true or false', () => {
    expect(checkStateOf(true)).toBe('allowed');
    expect(checkStateOf(false)).toBe('forbidden');
    expect(checkStateOf(null)).toBe('error');
    expect(checkStateOf(undefined)).toBe('error');

    const base = cases.holds.answer as RefinementViewData;
    const withErrors: RefinementViewData = {
      ...base,
      crossing: base.crossing.map((c, i) =>
        i === 0 ? { ...c, reference_step: null } : i === 1 ? { ...c, reference_step: undefined } : c,
      ),
      states: (base.states ?? []).map((s) => (s.initial ? { ...s, reference_init: null } : s)),
      errors: [
        { check: 'init', state: 0, error: 'key out of domain in init' },
        {
          check: 'step',
          from: 0,
          to: 1,
          action: 'lease_lock.acquire',
          error: 'division requires a positive divisor',
        },
      ],
    };
    const layout = layoutRefinement(withErrors);
    expect(layout.groups[0]?.initialFailed).toBe(0);
    expect(layout.groups[0]?.initialError).toBe(1);
    const initState = layout.states.find((s) => s.initial);
    expect(initState?.referenceInit).toBe('error');
    expect(initState?.referenceInitError).toBe('key out of domain in init');
    expect(layout.crossingErrorByIndex.get(0)).toBe('division requires a positive divisor');

    const errConcrete = layout.concreteEdges.filter((e) => !e.internal && e.stepState === 'error');
    const badConcrete = layout.concreteEdges.filter((e) => !e.internal && e.stepState === 'forbidden');
    expect(errConcrete.length).toBe(6);
    expect(badConcrete.length).toBe(0);
  });

  test('handles null map text and no_value states without a group cleanly', () => {
    const withNoVal: RefinementViewData = {
      ...(cases.holds.answer as RefinementViewData),
      no_value: [{ state: 99, error: 'key out of domain' }],
      states: [
        ...((cases.holds.answer as RefinementViewData).states ?? []),
        {
          id: 99,
          initial: false,
          values: { holder: { record: 'None', fields: {} }, ttl: 0 },
        },
      ],
    };
    const layout = layoutRefinement(withNoVal);
    expect(layout.mode).toBe('detailed');
    expect(layout.states.some((s) => s.id === 99)).toBe(false);
    expect(layout.states.length).toBe(7);
  });
});

describe('refinement store and multi-clause views', () => {
  beforeEach(() => {
    store.setState(initialState, true);
  });

  test('two refines clauses auto-open on initial load as separate sheets, can be closed, and re-added independently', async () => {
    await applyModel({
      sources: ['two_clauses.tal'],
      scenarios: ['main'],
      refines: cases.second_clause.refines,
      model: { machines: [], actions: [], properties: [], state: [] },
      diagnostics: [],
    });

    expect(getState().views).toEqual([
      { kind: 'refinement', instance: 'spec_lock' },
      { kind: 'refinement', instance: 'naive_lock' },
    ]);
    expect(refinementReason(getState())).toBe('Every refines clause is on the canvas.');

    removeView(1);
    expect(getState().views).toEqual([{ kind: 'refinement', instance: 'naive_lock' }]);
    expect(refinementReason(getState(), 'spec_lock')).toBeUndefined();
    expect(refinementReason(getState(), 'naive_lock')).toBe('Already on the canvas.');

    addView('refinement', 'spec_lock');
    expect(getState().views).toEqual([
      { kind: 'refinement', instance: 'naive_lock' },
      { kind: 'refinement', instance: 'spec_lock' },
    ]);
  });

  test('a stopped run never returns a cached refinement entry', () => {
    const key = refinementKey(1, 'spec_lock');
    store.setState(
      {
        ...initialState,
        reportId: 1,
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: { jobs: [], graph_kept: true, stopped: 'max_millis' },
          },
        ],
        refinements: { [key]: cases.holds.answer },
      },
      true,
    );
    expect(refinementEntryOf(getState(), 'spec_lock')).toBeNull();
  });

  test('B1: two crossings for the same (from, to) pair (true and false) get distinct arcs/labels and forbidden renders on top', () => {
    // Built by hand from the recorded `holds` answer to cover the protocol case where one (from, to) pair
    // has both a passing crossing (reference_step: true) and a failing crossing (reference_step: false).
    const base = cases.holds.answer as RefinementViewData;
    const mixedPair: RefinementViewData = {
      ...base,
      crossing: [
        {
          from: 0,
          to: 1,
          count: 1,
          actions: { 'lease_lock.acquire_ok': 1 },
          reference_step: true,
        },
        {
          from: 0,
          to: 1,
          count: 1,
          actions: { 'lease_lock.acquire_bad': 1 },
          reference_step: false,
        },
      ],
    };
    const key = refinementKey(1, 'spec_lock');
    store.setState(
      {
        ...initialState,
        gen: 1,
        reportId: 1,
        refines: cases.holds.refines,
        views: [{ kind: 'refinement', instance: 'spec_lock' }],
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: { jobs: [], graph_kept: true },
          },
        ],
        refinements: { [key]: mixedPair },
      },
      true,
    );
    const content = refinementContent(canvasFields(getState()));
    expect(content.body).toBeTruthy();
    const html = renderToStaticMarkup(content.body);
    // Both action labels are rendered, with the failing crossing drawn AFTER the passing one (on top in SVG).
    const okIdx = html.indexOf('acquire_ok');
    const badIdx = html.indexOf('✗ acquire_bad');
    expect(okIdx).toBeGreaterThan(-1);
    expect(badIdx).toBeGreaterThan(okIdx);
    // Distinct path `d` attributes and label `y` coordinates so the arcs and labels do not cover each other.
    const paths = [...html.matchAll(/<path d="([^"]+)"[^>]*marker-end=/g)].map((m) => m[1]);
    expect(paths.length).toBeGreaterThanOrEqual(2);
    expect(new Set(paths).size).toBe(paths.length);
  });

  test('B2 and (d): preview and stale-model runs show truthful sentences and do not display old bands', () => {
    const key = refinementKey(1, 'spec_lock');
    const baseState = {
      ...initialState,
      gen: 2,
      refines: cases.holds.refines,
      views: [{ kind: 'refinement' as const, instance: 'spec_lock' }],
      runs: [
        {
          id: 1,
          gen: 1,
          scope: 'main',
          report: { jobs: [], graph_kept: true },
        },
      ],
      refinements: { [key]: cases.holds.answer },
    };

    // Preview after a save while Runs holds completed Run #1: must not say "No completed check yet".
    store.setState({ ...baseState, reportId: 'preview' }, true);
    const previewHtml = renderToStaticMarkup(refinementContent(canvasFields(getState())).body);
    expect(previewHtml).toContain('This view needs a full check of the current model. Press Run check.');
    expect(previewHtml).not.toContain('No completed check yet');

    // Viewing an older run whose gen !== s.gen: never show old bands OR old verdict mark in the header.
    const staleWithJob = {
      ...baseState,
      reportId: 1 as const,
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
                expected: 'Holds',
                actual: 'Holds',
                matched: true,
              },
            ],
            graph_kept: true,
          },
        },
      ],
    };
    store.setState(staleWithJob, true);
    expect(refinementEntryOf(getState(), 'spec_lock')).toBeNull();
    const staleHtml = renderToStaticMarkup(refinementContent(canvasFields(getState())).body);
    expect(staleHtml).toContain('The model changed since this check ran. Press Run check.');
    expect(staleHtml).not.toContain('Mapped states reached');
    expect(staleHtml).not.toContain('✓ holds');
    expect(staleHtml).not.toContain('holds');
  });

  test('skip-row crossing arcs (None <-> Some(2)) stay strictly clear of the middle Some(1) box', () => {
    const key = refinementKey(1, 'spec_lock');
    store.setState(
      {
        ...initialState,
        gen: 1,
        reportId: 1,
        refines: cases.holds.refines,
        views: [{ kind: 'refinement', instance: 'spec_lock' }],
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: { jobs: [], graph_kept: true },
          },
        ],
        refinements: { [key]: cases.holds.answer },
      },
      true,
    );
    const layout = layoutRefinement(cases.holds.answer as RefinementViewData);
    const mid = layout.groups[1] as (typeof layout.groups)[number];
    const midLeft = mid.x - mid.w / 2;
    const midRight = mid.x + mid.w / 2;

    const html = renderToStaticMarkup(refinementContent(canvasFields(getState())).body);
    const leftPaths = [...html.matchAll(/<path d="(M [^"]+)"/g)]
      .map((m) => sampleSvgPathDense(m[1] as string, 4))
      .filter((pts) => pts.length >= 2);
    // Every left-panel skip crossing path spanning vertically across mid.y must keep its mid-height clear of [midLeft, midRight].
    const skipArcs = leftPaths.filter((pts) => {
      const first = pts[0]!;
      const last = pts[pts.length - 1]!;
      return (
        Math.max(first.x, last.x) <= layout.leftW + 10 &&
        Math.min(first.y, last.y) < mid.y - 20 &&
        Math.max(first.y, last.y) > mid.y + 20
      );
    });
    expect(skipArcs.length).toBeGreaterThanOrEqual(2);
    for (const pts of skipArcs) {
      const midPts = pts.filter((p) => Math.abs(p.y - mid.y) <= mid.h / 2 + 4);
      expect(midPts.length).toBeGreaterThan(0);
      for (const p of midPts) {
        expect(p.x < midLeft - 16 || p.x > midRight + 16).toBe(true);
      }
    }
  });

  test('(b), (a), (e), (f): full answer over cap shows summary notice; no_value uses error ink; no rule above legend', () => {
    const base = cases.holds.answer as RefinementViewData;
    const states = Array.from({ length: MAX_DRAWN_STATES + 1 }, (_, id) => ({
      id,
      group: id % 3,
      initial: id === 0,
      values: { n: id },
      ...(id === 0 ? { reference_init: true } : {}),
    }));
    const bigFull: RefinementViewData = {
      ...base,
      state_count: states.length,
      groups: base.groups.map((g, gi) => ({
        ...g,
        count: states.filter((st) => st.group === gi).length,
        states: states.filter((st) => st.group === gi).map((st) => st.id),
      })),
      states,
      no_value: [{ state: 99, error: 'key out of domain' }],
    };
    const key = refinementKey(1, 'spec_lock');
    store.setState(
      {
        ...initialState,
        gen: 1,
        reportId: 1,
        refines: cases.holds.refines,
        views: [{ kind: 'refinement', instance: 'spec_lock' }],
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: { jobs: [], graph_kept: true },
          },
        ],
        refinements: { [key]: bigFull },
      },
      true,
    );
    const html = renderToStaticMarkup(refinementContent(canvasFields(getState())).body);
    expect(html).toContain(
      `Summary view: 25 states in 3 groups (individual states are drawn up to ${MAX_DRAWN_STATES} states and ${MAX_DRAWN_BANDS} groups).`,
    );
    expect(html).toContain('fill="var(--mark-ink)">1 state had no mapped value: key out of domain');
    // Rule 26: no horizontal rule drawn above the bottom readout/legend.
    expect(html).not.toContain('x1="0" y1="0" x2="');
    expect(omittedSentence('indexed')).toContain('indexed instance');
    expect(omittedSentence('symmetric')).toContain('without symmetric');
    expect(omittedSentence('unproved_view')).toContain('without that view');
  });

  test('(c): checkRequest includes graph flags when scenario is specified even under All scenarios', () => {
    store.setState(
      {
        ...initialState,
        scenarios: ['main', 'other'],
        scenario: '',
      },
      true,
    );
    expect(checkRequest({ property: ['spec_lock.main'] }).graph).toBeUndefined();
    expect(checkRequest({ property: ['spec_lock.main'], scenario: ['main'] })).toEqual({
      scenario: ['main'],
      property: ['spec_lock.main'],
      graph: true,
      graph_on_server: true,
      human: true,
    });
  });

  test('(g): checkRowKey gives distinct keys to duplicate <structural> jobs in the same scenario', () => {
    const jobs = [
      { property: '<structural>', scenario: 's' },
      { property: '<structural>', scenario: 's' },
    ];
    const keys = jobs.map((job, index) => checkRowKey(job, index));
    expect(new Set(keys).size).toBe(2);
    expect(keys).toEqual(['<structural>:s:0', '<structural>:s:1']);
  });

  test('two specs sharing one instance name pick the clause whose job is in the run on show', () => {
    const clauseA: RefinesClause = {
      spec: 'spec_a',
      instance: 'shared_lock',
      reference: 'ref_a.main',
      indexed: false,
      maps: [{ state: 'owner', text: 'first_map' }],
      job: 'ref_a.main',
    };
    const clauseB: RefinesClause = {
      spec: 'spec_b',
      instance: 'shared_lock',
      reference: 'ref_b.main',
      indexed: false,
      maps: [{ state: 'owner', text: 'second_map' }],
      job: 'ref_b.main',
    };
    const key = refinementKey(1, 'shared_lock');
    store.setState(
      {
        ...initialState,
        gen: 1,
        reportId: 1,
        scenarios: ['main', 'other'],
        scenario: '',
        refines: [clauseA, clauseB],
        views: [{ kind: 'refinement', instance: 'shared_lock' }],
        runs: [
          {
            id: 1,
            gen: 1,
            scope: 'main',
            report: {
              jobs: [
                {
                  property: 'ref_b.main',
                  scenario: 'main',
                  expected: 'Holds',
                  actual: 'Holds',
                  matched: true,
                },
              ],
              graph_kept: true,
            },
          },
        ],
        refinements: { [key]: cases.holds.answer },
      },
      true,
    );
    const html = renderToStaticMarkup(refinementContent(canvasFields(getState())).body);
    expect(html).toContain('ref_b.main');
    expect(html).toContain('second_map');
    expect(html).toContain('(main)');
    expect(html).not.toContain('ref_a.main');
    expect(html).not.toContain('first_map');

    expect(omittedSentence('not_run')).toContain('Press Run check');
    expect(omittedSentence('engine')).toContain('--engine tlc');
    expect(omittedSentence('incomplete')).toContain('larger budget');
  });

  test('layoutRefinement wraps 3-state concrete bands to 2 per row when constrained to free desktop width', () => {
    const wide = layoutRefinement(cases.holds.answer as RefinementViewData);
    const compact = layoutRefinement(cases.holds.answer as RefinementViewData, 720);
    expect(compact.bodyW).toBeLessThan(wide.bodyW);
    expect(compact.bodyW).toBeLessThanOrEqual(800);
    // Group 0 has 3 concrete states: wrapped into 2 rows with distinct y coordinates.
    const g0 = compact.states.filter((st) => st.group === 0);
    expect(g0).toHaveLength(3);
    expect(new Set(g0.map((st) => st.y)).size).toBe(2);
  });

  test('internal labels anchor toward their arrow source end and stay far from competing arrows on fails', () => {
    for (const mw of [undefined, 650]) {
      const compact = layoutRefinement(cases.fails.answer as RefinementViewData, mw);
      const routed = computeRefinementConcreteGeoms(compact);
      const labels = resolveRefinementLabels(compact, routed);
      const byId = new Map(compact.states.map((st) => [st.id, st]));
      const acq = routed.find(
        ({ edge }) =>
          edge.internal && edge.actions.includes('lease_lock_bug.acquire') && labels.has(edge.key),
      );
      expect(acq).toBeDefined();
      const lbl = acq ? labels.get(acq.edge.key) : undefined;
      expect(lbl).toBeDefined();
      if (acq && lbl) {
        const src = byId.get(acq.edge.from)!;
        const dst = byId.get(acq.edge.to)!;
        const cx = lbl.box.x + lbl.box.w / 2;
        expect(Math.abs(cx - src.x)).toBeLessThanOrEqual(Math.abs(cx - dst.x));
      }
      // (e) Self-loop renew label on 2->2 must stay well clear of crossing edges (never 0.4 px on crossing 6->2).
      const renewLbl = labels.get('int:2->2');
      expect(renewLbl).toBeDefined();
      if (renewLbl) {
        let minCrossDist = Number.POSITIVE_INFINITY;
        for (const { edge, geom } of routed) {
          if (edge.internal) continue;
          const d = boxToPathDistance(renewLbl.box, sampleSvgPathDense(geom.d, 4));
          if (d < minCrossDist) minCrossDist = d;
        }
        expect(minCrossDist).toBeGreaterThanOrEqual(5);
      }
    }
  });

  test('(f) Refinement state fullLabel keeps values > 28 chars unclamped for focus/readout while box label stays compact', () => {
    const base = cases.holds.answer as RefinementViewData;
    const baseStates = base.states ?? [];
    const longVal = 'very_long_identifier_exceeding_twenty_eight_chars';
    const withLong: RefinementViewData = {
      ...base,
      states: baseStates.map((st, idx) =>
        idx === 0 ? { ...st, values: { ...st.values, note: longVal } } : st,
      ),
    };
    const layout = layoutRefinement(withLong);
    const st0 = layout.states.find((st) => st.id === baseStates[0]!.id);
    expect(st0).toBeDefined();
    expect(st0!.label.length).toBeLessThanOrEqual(28);
    expect(st0!.fullLabel).toContain(longVal);
    expect(st0!.fullLabel).not.toContain('…');
  });
});
