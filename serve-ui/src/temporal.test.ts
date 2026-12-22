import { describe, expect, test } from 'bun:test';
import { createElement } from 'react';
import { renderToStaticMarkup } from 'react-dom/server';
import { claimsContent } from './components/Temporal';
import { initialState } from './store/state';
import { checkRowMark, classifyJob, selectClaimOutcome, temporalPartsSummary, traceTitle } from './temporal';
import type { Job, Model, Property, Report } from './types';

function renderSingleClaimSvg(job: Job, propKind = 'invariant'): string {
  const isStructural = job.property === '<structural>';
  const model: Model = {
    machines: [],
    actions: [],
    state: isStructural ? [{ name: 'x', type: '0..3' }] : [],
    properties: isStructural
      ? []
      : [{ name: job.property, kind: propKind, reads: ['x'], body: { source: 'x <= 2' } }],
  };
  const content = claimsContent({
    ...initialState,
    model,
    runs: [{ id: 1, gen: 1, scope: '', report: { jobs: [job] } }],
    reportId: 1,
    views: [{ kind: 'claims' }],
  });
  expect(content.box).not.toBeNull();
  return renderToStaticMarkup(createElement('svg', null, content.body));
}

describe('recorded server jobs — every actual value rendered through claimsContent', () => {
  // Neutral marks (`…`) match the Checks row's neutral mark (where the terminal prints `•`).
  test('renders exact mark (matching Checks row), status text, and colour fill for every recorded job in actuals.recorded.json', async () => {
    const rec = (await Bun.file(`${import.meta.dir}/../fixtures/actuals.recorded.json`).json()) as Record<
      string,
      Job
    >;

    const cases: {
      key: string;
      kind?: string;
      mark: '✓' | '×' | '…';
      statusText: string;
      fill: 'var(--holds)' | 'var(--violation)' | 'var(--muted)';
    }[] = [
      { key: 'Holds', mark: '✓', statusText: 'holds', fill: 'var(--holds)' },
      { key: 'InductiveHolds', mark: '✓', statusText: 'inductive holds', fill: 'var(--holds)' },
      {
        key: 'BoundedHolds',
        mark: '…',
        statusText: 'bounded to length 3: no violation',
        fill: 'var(--muted)',
      },
      { key: 'Counterexample', mark: '×', statusText: 'counterexample', fill: 'var(--violation)' },
      { key: 'ExpectedCounterexample', mark: '✓', statusText: 'counterexample', fill: 'var(--muted)' },
      {
        key: 'CounterexampleBeforeStop',
        mark: '×',
        statusText: 'counterexample (stopped)',
        fill: 'var(--violation)',
      },
      { key: 'Witness', kind: 'reach', mark: '✓', statusText: 'witness found', fill: 'var(--muted)' },
      { key: 'Unreachable', kind: 'reach', mark: '×', statusText: 'unreachable', fill: 'var(--violation)' },
      {
        key: 'ExpectedUnreachable',
        kind: 'reach',
        mark: '✓',
        statusText: 'unreachable',
        fill: 'var(--muted)',
      },
      {
        key: 'BoundedUnreachable',
        kind: 'reach',
        mark: '×',
        statusText: 'not reached in 3 steps',
        fill: 'var(--violation)',
      },
      {
        key: 'ExpectedBoundedUnreachable',
        kind: 'reach',
        mark: '…',
        statusText: 'not reached in 2 steps',
        fill: 'var(--muted)',
      },
      { key: 'NotInductive', mark: '×', statusText: 'not inductive', fill: 'var(--violation)' },
      {
        key: 'NotViolatedInSimulation',
        mark: '×',
        statusText: 'not violated in simulation (depth 4)',
        fill: 'var(--violation)',
      },
      { key: 'Deadlock', mark: '×', statusText: 'deadlock', fill: 'var(--violation)' },
      { key: 'StoppedNoFinding', mark: '…', statusText: 'stopped', fill: 'var(--muted)' },
      { key: 'NotRun', mark: '…', statusText: 'not run', fill: 'var(--muted)' },
      { key: 'ToolError', mark: '×', statusText: 'tool error', fill: 'var(--violation)' },
    ];

    expect(Object.keys(rec).length).toBe(cases.length);

    for (const c of cases) {
      const recordedJob = rec[c.key] as Job;
      expect(recordedJob).toBeDefined();
      const outcome = classifyJob(recordedJob, 1, false);
      const row = checkRowMark(recordedJob, 1, false);
      expect(outcome.mark).toBe(row.mark);
      expect(outcome.mark).toBe(c.mark);
      expect(outcome.statusText).toBe(c.statusText);
      const svg = renderSingleClaimSvg(recordedJob, c.kind ?? 'invariant');
      expect(svg).toContain(c.statusText);
      expect(svg).toContain(`fill="${c.fill}"`);
      expect(svg).not.toContain('s2: ¬P');
      expect(svg).not.toContain('shortest witness path');
    }

    expect(traceTitle(rec.Counterexample?.actual, rec.Counterexample?.trace as never)).toBe(
      'Counterexample (2 steps)',
    );
    expect(traceTitle(rec.ExpectedCounterexample?.actual, rec.ExpectedCounterexample?.trace as never)).toBe(
      'Counterexample (2 steps)',
    );
    expect(traceTitle(rec.Witness?.actual, rec.Witness?.trace as never)).toBe('Witness (2 steps)');
    expect(traceTitle(rec.Deadlock?.actual, rec.Deadlock?.trace as never)).toBe('Deadlock (1 step)');
  });

  test('All scenarios shows worst state and names the scenario it came from using recorded tcp.check.json', async () => {
    const modelPayload = await Bun.file(`${import.meta.dir}/../fixtures/tcp.model.json`).json();
    const checkPayload = (await Bun.file(`${import.meta.dir}/../fixtures/tcp.check.json`).json()) as Report;
    const prop = (modelPayload.model.properties as Property[]).find((p) => p.name === 'prop');
    expect(temporalPartsSummary(prop as Property)).toBe('always, eventually');

    const outcome = selectClaimOutcome(checkPayload, 1, false, '<structural>', '');
    expect(outcome.status).toBe('deadlock');
    expect(outcome.scenario).toBe('aptcp');

    const absent = selectClaimOutcome(checkPayload, 1, false, 'prop', 'aptcp');
    expect(absent.status).toBe('not-in-scenario');
    expect(absent.statusText).toBe('not in this scenario');

    const content = claimsContent({
      ...initialState,
      model: modelPayload.model as Model,
      runs: [{ id: 1, gen: 1, scope: '', report: checkPayload }],
      reportId: 1,
      views: [{ kind: 'claims' }],
    });
    const svg = renderToStaticMarkup(createElement('svg', null, content.body));
    expect(svg).toContain('deadlock (aptcp)');
  });
});
