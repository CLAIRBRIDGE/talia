// What a report, a run and a job mean: which one is on show, and how its results count.
import { decisionFor } from '../decision';
import type { Job, Report } from '../types';
import type { AppState, JobFields, ReportFields, Run } from './state';

export function currentReport(s: ReportFields): Report | null {
  if (s.reportId === 'preview') return s.preview;
  return s.runs.find((run) => run.id === s.reportId)?.report || null;
}

export function currentRun(s: ReportFields): Run | null {
  return s.runs.find((run) => run.id === s.reportId) || null;
}

export function currentDecision(s: ReportFields & Pick<AppState, 'gen' | 'model'>) {
  const run = currentRun(s);
  return run && run.gen === s.gen ? decisionFor(s.model, run.report) : undefined;
}

export function currentJob(s: JobFields): Job | null {
  const report = currentReport(s);
  return report && s.jobIndex != null ? report.jobs?.[s.jobIndex] || null : null;
}

export const jobName = (job: Job): string =>
  job.property === '<structural>' ? 'types and ranges' : job.property;

/** A preview has no `matched`: its verdict decides, and a result under an unverified view needs to be accepted. */
function previewOk(job: Job, acceptViews: boolean): boolean {
  return NO_FAULT.includes(job.actual) && (acceptViews || !job.view?.conditional);
}

export function jobOk(s: Pick<AppState, 'reportId' | 'acceptViews'>, job: Job): boolean | null | undefined {
  return s.reportId === 'preview' ? previewOk(job, s.acceptViews) : job.matched;
}

export function pickJobIndex(report: Report | null): number | null {
  const jobs = report?.jobs || [];
  const tests: ((job: Job) => unknown)[] = [
    (job) => job.matched === false && job.trace,
    (job) => job.actual === 'Counterexample' && job.trace,
    (job) => job.trace,
    (job) => job.matched === false,
    (job) => job.property !== '<structural>',
  ];
  for (const test of tests) {
    const index = jobs.findIndex(test);
    if (index >= 0) return index;
  }
  return jobs.length ? 0 : null;
}

export function reportCounts(report: Report | null): { states: number; transitions: number } | null {
  const seen = new Map<string, Job>();
  for (const job of report?.jobs || []) {
    if (job.states != null && !seen.has(job.scenario)) seen.set(job.scenario, job);
  }
  if (!seen.size) return null;
  const jobs = [...seen.values()];
  return {
    states: jobs.reduce((sum, job) => sum + (job.states as number), 0),
    transitions: jobs.reduce((sum, job) => sum + (job.transitions ?? 0), 0),
  };
}

const NO_FAULT = ['Holds', 'Witness', 'Unreachable'];

const isUnselected = (job: Job): boolean => job.actual === 'NotChecked' && job.reason === 'not selected';

export function reportFailed(report: Report | null, preview: boolean, acceptViews = false): number {
  return (report?.jobs || []).filter(
    (job) => job.actual !== 'NotChecked' && (preview ? !previewOk(job, acceptViews) : job.matched === false),
  ).length;
}

/** A check that finds the fault its model expects is right, but it did not pass. */
export function goodResult(report: Report | null): string {
  return report?.jobs?.some((job) => job.matched && !NO_FAULT.includes(job.actual))
    ? 'as expected'
    : 'passed';
}

export function reportOpen(report: Report | null, preview: boolean): number {
  return (report?.jobs || []).filter(
    (job) =>
      !isUnselected(job) &&
      (job.actual === 'NotChecked' || (!preview && job.matched !== true && job.matched !== false)),
  ).length;
}

const UNDECIDED = ['NotChecked', 'NotRun', 'Timeout', 'ToolError', 'Unknown', 'Stopped'];

/** A job of a stopped run has a verdict when the search found it or finished it before the stop. */
export function jobDecided(job: Job): boolean {
  return !UNDECIDED.includes(job.actual) && !job.incomplete;
}

/** The summary of a run whose report has `stopped`: the stop, then what was decided. Null for any other run. */
export function stoppedSummary(
  report: Report | null,
  preview: boolean,
): { text: string; failed: number } | null {
  if (preview || !report?.stopped) return null;
  const jobs = report.jobs || [];
  const decided = jobs.filter(jobDecided);
  const expected = decided.filter((job) => job.matched === true).length;
  const failed = decided.filter((job) => job.matched === false).length;
  const bounded = decided.filter((job) => job.matched !== true && job.matched !== false).length;
  let text = `the search stopped at ${report.stopped}; ${decided.length} of ${jobs.length} checks decided`;
  if (expected) text += `, ${expected} as expected`;
  if (failed) text += `, ${failed} failed`;
  if (bounded) text += `, ${bounded} bounded`;
  return { text, failed };
}

/** The verdict pill: its headline, its tone, and the count of checks not finished beside a failure. */
export function verdictHeadline(
  report: Report,
  preview: boolean,
  acceptViews = false,
): { headline: string; tone: string; open: number | null } {
  const stopped = stoppedSummary(report, preview);
  if (stopped) {
    return {
      headline: stopped.text[0].toUpperCase() + stopped.text.slice(1),
      tone: stopped.failed ? 'bad' : '',
      open: null,
    };
  }
  const jobs = report.jobs || [];
  const selected = jobs.filter((job) => !isUnselected(job));
  const partial = selected.length < jobs.length;
  if (partial && selected.length === 0) {
    return { headline: `0 of ${jobs.length} checks run`, tone: '', open: null };
  }
  const failed = reportFailed(report, preview, acceptViews);
  const open = reportOpen(report, preview);
  const denom = partial ? selected.length : jobs.length;
  const noun = partial ? (denom === 1 ? 'selected check' : 'selected checks') : 'checks';
  const headline = failed
    ? partial && denom === 1
      ? '1 selected check failed'
      : `${failed} of ${denom} ${noun} failed`
    : open
      ? `${open} of ${denom} ${noun} not finished`
      : preview
        ? 'No failure in the preview'
        : partial
          ? `${selected.length} of ${jobs.length} checks ${goodResult(report)}`
          : jobs.length === 1
            ? `1 check ${goodResult(report)}`
            : `All ${jobs.length} checks ${goodResult(report)}`;
  const tone = failed ? 'bad' : open || preview ? '' : 'ok';
  return { headline, tone, open: failed > 0 && open > 0 ? open : null };
}

/** The words of a run in the status line and the run history, after "Run N: ". */
export function runSummary(report: Report): string {
  const stopped = stoppedSummary(report, false);
  if (stopped) return stopped.text;
  const jobs = report.jobs || [];
  const selected = jobs.filter((job) => !isUnselected(job));
  const partial = selected.length < jobs.length;
  if (partial && selected.length === 0) return `0 of ${jobs.length} checks run`;
  const failed = reportFailed(report, false);
  const open = reportOpen(report, false);
  const denom = partial ? selected.length : jobs.length;
  const noun = partial ? (denom === 1 ? 'selected check' : 'selected checks') : 'checks';
  return failed
    ? partial && denom === 1
      ? '1 selected check failed'
      : `${failed} of ${denom} ${noun} failed`
    : open
      ? `${open} of ${denom} ${noun} not finished`
      : partial
        ? `${selected.length} of ${jobs.length} checks ${goodResult(report)}`
        : `all checks ${goodResult(report)}`;
}

/** The mark of a run in the Runs list. A stopped run did not pass, and it is a failure only when a decided check failed. */
export function runMark(report: Report | null, preview: boolean, acceptViews = false) {
  const stopped = stoppedSummary(report, preview);
  const jobs = report?.jobs || [];
  const noneRun = !stopped && jobs.length > 0 && jobs.every(isUnselected);
  const failed = stopped ? stopped.failed : reportFailed(report, preview, acceptViews);
  const open = stopped || noneRun ? 1 : reportOpen(report, preview);
  return {
    mark: failed ? '×' : open ? '…' : '✓',
    markClass: failed ? 'mark-bad' : open ? 'mark-none' : 'mark-ok',
  };
}
