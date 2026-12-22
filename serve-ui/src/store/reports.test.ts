import { describe, expect, test } from 'bun:test';
import type { Job, Report } from '../types';
import { goodResult, reportFailed, reportOpen, runMark, runSummary, verdictHeadline } from './reports';

const runs = (await Bun.file(`${import.meta.dir}/../../fixtures/runs.recorded.json`).json()) as Record<
  string,
  Report
>;

const job = (
  property: string,
  actual: string,
  matched: boolean | null,
  reason: string | null = null,
): Job => ({
  property,
  scenario: 'main',
  actual,
  matched,
  reason,
});

const timeoutRun: Report = {
  stopped: 'the timeout',
  jobs: [
    job('<structural>', 'Timeout', false),
    { ...job('found', 'Counterexample', true, 'search stopped'), expected: 'Counterexample' },
    job('safe', 'Timeout', false),
  ],
};

const mixedRun: Report = {
  stopped: 'the timeout',
  jobs: [
    { ...job('found', 'Counterexample', true, 'search stopped'), expected: 'Counterexample' },
    job('wrong', 'Counterexample', false, 'search stopped'),
    job('safe', 'Timeout', false),
  ],
};

const boundedStoppedRun: Report = {
  stopped: 'the timeout',
  jobs: [
    job('safe', 'BoundedHolds', null),
    { ...job('found', 'Counterexample', true, 'search stopped'), expected: 'Counterexample' },
    job('later', 'NotRun', null),
  ],
};

const partialPassRun: Report = {
  jobs: [
    job('<structural>', 'NotChecked', null, 'not selected'),
    job('spec_lock.main', 'Holds', true),
    job('other', 'NotChecked', null, 'not selected'),
  ],
};

const partialFailRun: Report = {
  jobs: [
    job('<structural>', 'NotChecked', null, 'not selected'),
    job('spec_lock.main', 'Counterexample', false),
    job('other', 'NotChecked', null, 'not selected'),
  ],
};

const noneSelectedRun: Report = {
  jobs: [
    job('<structural>', 'NotChecked', null, 'not selected'),
    job('spec_lock.main', 'NotChecked', null, 'not selected'),
  ],
};

/** The three texts of a run before this rule, as Toolbar.tsx, store/checks.ts and Rail.tsx made them. */
function before(report: Report) {
  const jobs = report.jobs;
  const failed = reportFailed(report, false);
  const open = reportOpen(report, false);
  return {
    headline: failed
      ? `${failed} of ${jobs.length} checks failed`
      : open
        ? `${open} of ${jobs.length} checks not finished`
        : jobs.length === 1
          ? `1 check ${goodResult(report)}`
          : `All ${jobs.length} checks ${goodResult(report)}`,
    tone: failed ? 'bad' : open ? '' : 'ok',
    open: failed > 0 && open > 0 ? open : null,
    summary: failed
      ? `${failed} of ${jobs.length} checks failed`
      : open
        ? `${open} of ${jobs.length} checks not finished`
        : `all checks ${goodResult(report)}`,
    mark: failed ? '×' : open ? '…' : '✓',
  };
}

describe('the summary of a stopped run says the stop, then what was decided', () => {
  const cases: [string, Report, string, string][] = [
    [
      'a kept, expected counterexample and two cut checks',
      runs.StoppedKeptExpected,
      'the search stopped at the state budget; 1 of 3 checks decided, 1 as expected',
      '…',
    ],
    [
      'a kept counterexample that the spec does not expect',
      runs.StoppedKeptUnexpected,
      'the search stopped at the state budget; 1 of 3 checks decided, 1 failed',
      '×',
    ],
    [
      'a scenario that finished before the stop',
      runs.StoppedOneScenarioFinished,
      'the search stopped at the state budget; 2 of 4 checks decided, 2 as expected',
      '…',
    ],
    [
      'nothing decided',
      runs.StoppedNothingDecided,
      'the search stopped at the state budget; 0 of 3 checks decided',
      '…',
    ],
    [
      'a timeout that cut two checks',
      timeoutRun,
      'the search stopped at the timeout; 1 of 3 checks decided, 1 as expected',
      '…',
    ],
    [
      'an expected and an unexpected result beside a cut check',
      mixedRun,
      'the search stopped at the timeout; 2 of 3 checks decided, 1 as expected, 1 failed',
      '×',
    ],
    [
      'a decided bounded result beside an expected result and an unstarted check',
      boundedStoppedRun,
      'the search stopped at the timeout; 2 of 3 checks decided, 1 as expected, 1 bounded',
      '…',
    ],
  ];
  for (const [name, report, text, mark] of cases) {
    test(name, () => {
      const pill = verdictHeadline(report, false);
      expect(pill.headline).toBe(text[0].toUpperCase() + text.slice(1));
      expect(pill.tone).toBe(mark === '×' ? 'bad' : '');
      expect(pill.open).toBeNull();
      expect(runSummary(report)).toBe(text);
      expect(runMark(report, false).mark).toBe(mark);
    });
  }
});

describe('a run without stopped keeps every text and mark', () => {
  for (const name of ['Finished', 'RunTimeErrorAlone']) {
    test(name, () => {
      const report = runs[name];
      expect(report.stopped).toBeUndefined();
      const old = before(report);
      const pill = verdictHeadline(report, false);
      expect([pill.headline, pill.tone, pill.open]).toEqual([old.headline, old.tone, old.open]);
      expect(runSummary(report)).toBe(old.summary);
      expect(runMark(report, false).mark).toBe(old.mark);
    });
  }

  test('the recorded texts', () => {
    expect(verdictHeadline(runs.Finished, false).headline).toBe('2 of 5 checks failed');
    expect(runSummary(runs.RunTimeErrorAlone)).toBe('2 of 3 checks failed');
    expect(runMark(runs.RunTimeErrorAlone, false).mark).toBe('×');
  });

  test('a preview reads no stop', () => {
    const pill = verdictHeadline(runs.StoppedKeptExpected, true);
    expect(pill.headline.startsWith('The search stopped')).toBe(false);
  });
});

describe('a partial property selection does not call unselected jobs not finished', () => {
  test('one passing selected check out of three', () => {
    expect(reportOpen(partialPassRun, false)).toBe(0);
    expect(verdictHeadline(partialPassRun, false)).toEqual({
      headline: '1 of 3 checks passed',
      tone: 'ok',
      open: null,
    });
    expect(runSummary(partialPassRun)).toBe('1 of 3 checks passed');
    expect(runMark(partialPassRun, false)).toEqual({ mark: '✓', markClass: 'mark-ok' });
  });

  test('one failing selected check out of three', () => {
    expect(reportOpen(partialFailRun, false)).toBe(0);
    expect(verdictHeadline(partialFailRun, false)).toEqual({
      headline: '1 selected check failed',
      tone: 'bad',
      open: null,
    });
    expect(runSummary(partialFailRun)).toBe('1 selected check failed');
    expect(runMark(partialFailRun, false)).toEqual({ mark: '×', markClass: 'mark-bad' });
  });

  test('no selected checks', () => {
    expect(verdictHeadline(noneSelectedRun, false)).toEqual({
      headline: '0 of 2 checks run',
      tone: '',
      open: null,
    });
    expect(runSummary(noneSelectedRun)).toBe('0 of 2 checks run');
    expect(runMark(noneSelectedRun, false)).toEqual({ mark: '…', markClass: 'mark-none' });
  });
});
