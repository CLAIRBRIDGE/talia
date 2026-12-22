/**
 * Pure claim view-model driven exclusively from server data (`Property.kind`, `Property.parts`,
 * `Job.actual`, `Job.matched`, `Job.reason`, `Job.bound`, `Job.incomplete`, `Job.trace`).
 * No regex re-parsing of Talia property syntax.
 */
import { jobOk } from './store/reports';
import type { ReportId } from './store/state';
import type { Job, Property, Report, Trace } from './types';

export type ClaimStatus =
  | 'holds'
  | 'bounded'
  | 'witness'
  | 'unreachable'
  | 'counterexample'
  | 'deadlock'
  | 'not-inductive'
  | 'stopped'
  | 'error'
  | 'unchecked'
  | 'not-in-scenario';

/** Visual tone: `ok` (green) is strictly for Holds / InductiveHolds with `matched` true; `bad` is strictly for failing `matched` false. */
export type ClaimTone = 'ok' | 'bad' | 'neutral';

export type ClaimOutcome = {
  status: ClaimStatus;
  tone: ClaimTone;
  mark: string;
  statusText: string;
  /** Set when "All scenarios" is active and multiple scenarios exist, naming which scenario the displayed status came from. */
  scenario?: string;
  jobIndex: number | null;
  trace: Trace | null;
  actual: string | null;
};

/**
 * Single source of truth for a job's mark (`✓`, `×`, `…`) shared by the Checks row and Claims view.
 * Follows `matched` (via `jobOk`) identically to the Checks row and terminal output.
 */
export function checkRowMark(
  job: Job,
  reportId: ReportId,
  acceptViews: boolean,
): { mark: '✓' | '×' | '…'; ok: boolean | null; none: boolean } {
  const ok = jobOk({ reportId, acceptViews }, job);
  const none =
    job.actual === 'NotChecked' ||
    job.actual === 'NotRun' ||
    (reportId !== 'preview' && job.matched !== true && job.matched !== false);
  return {
    mark: none ? '…' : ok ? '✓' : '×',
    ok: none ? null : (ok ?? null),
    none,
  };
}

function isStoppedJob(job: Job): boolean {
  if (job.incomplete) return true;
  if (job.actual === 'Timeout' || job.actual === 'Stopped' || job.actual === 'Unknown') return true;
  const reason = (job.reason ?? '').toLowerCase();
  return (
    reason === 'search stopped' ||
    reason.startsWith('stopped by') ||
    reason.includes('budget') ||
    reason.includes('timeout') ||
    reason.includes('time limit')
  );
}

function statusWords(
  job: Job,
  stopped: boolean,
): { status: ClaimStatus; statusText: string; keepTrace: boolean } {
  const actual = job.actual;
  switch (actual) {
    case 'Holds':
      return { status: 'holds', statusText: 'holds', keepTrace: true };
    case 'InductiveHolds':
      return { status: 'holds', statusText: 'inductive holds', keepTrace: true };
    case 'BoundedHolds':
      return {
        status: 'bounded',
        statusText:
          job.bound != null ? `bounded to length ${job.bound}: no violation` : 'bounded: no violation',
        keepTrace: true,
      };
    case 'BoundedUnreachable':
      return {
        status: 'bounded',
        statusText: job.bound != null ? `not reached in ${job.bound} steps` : 'not reached within bound',
        keepTrace: false,
      };
    case 'NotViolatedInSimulation':
      return {
        status: 'bounded',
        statusText:
          job.bound != null
            ? `not violated in simulation (depth ${job.bound})`
            : 'not violated in simulation',
        keepTrace: false,
      };
    case 'NotInductive':
      return { status: 'not-inductive', statusText: 'not inductive', keepTrace: true };
    case 'Counterexample':
      return {
        status: 'counterexample',
        statusText: stopped ? 'counterexample (stopped)' : 'counterexample',
        keepTrace: true,
      };
    case 'Deadlock':
      return {
        status: 'deadlock',
        statusText: stopped ? 'deadlock (stopped)' : 'deadlock',
        keepTrace: true,
      };
    case 'Witness':
      return {
        status: 'witness',
        statusText: stopped ? 'witness found (stopped)' : 'witness found',
        keepTrace: true,
      };
    case 'Unreachable':
      return { status: 'unreachable', statusText: 'unreachable', keepTrace: false };
    case 'ToolError':
      return { status: 'error', statusText: 'tool error', keepTrace: false };
    case 'NotRun':
      return { status: 'unchecked', statusText: 'not run', keepTrace: false };
    case 'NotChecked':
      return {
        status: stopped ? 'stopped' : 'unchecked',
        statusText: stopped ? 'stopped' : 'not checked',
        keepTrace: false,
      };
    default:
      return stopped
        ? { status: 'stopped', statusText: 'stopped', keepTrace: true }
        : { status: 'unchecked', statusText: actual, keepTrace: true };
  }
}

/**
 * Classifies a single job strictly by the shared rule:
 *  - mark and tone follow `matched` (via `checkRowMark`, identical to the Checks row);
 *  - green (`ok`) is strictly for `Holds` and `InductiveHolds` with `matched` true;
 *  - words follow `actual`, `bound`, and `reason`.
 */
export function classifyJob(
  job: Job | null,
  reportId: ReportId,
  acceptViews: boolean,
  inScenario = true,
  jobIndex: number | null = null,
): ClaimOutcome {
  if (!inScenario) {
    return {
      status: 'not-in-scenario',
      tone: 'neutral',
      mark: '',
      statusText: 'not in this scenario',
      jobIndex: null,
      trace: null,
      actual: null,
    };
  }
  if (!job) {
    return {
      status: 'unchecked',
      tone: 'neutral',
      mark: '',
      statusText: 'not run yet',
      jobIndex: null,
      trace: null,
      actual: null,
    };
  }

  const stopped = isStoppedJob(job);
  const { mark, ok, none } = checkRowMark(job, reportId, acceptViews);
  const { status, statusText, keepTrace } = statusWords(job, stopped);
  const isProvedHolds = job.actual === 'Holds' || job.actual === 'InductiveHolds';
  const tone: ClaimTone = none
    ? 'neutral'
    : ok === false
      ? 'bad'
      : isProvedHolds && ok === true
        ? 'ok'
        : 'neutral';

  return {
    status,
    tone,
    mark,
    statusText,
    jobIndex,
    trace: keepTrace && job.trace?.steps.length ? job.trace : null,
    actual: job.actual,
  };
}

/**
 * Selects the job for `(propertyName, scenario)` from a report.
 * When a specific `scenario` is selected (`scenario !== ''`), never borrows a job from another scenario.
 * Under "All scenarios" (`scenario === ''`), the worst state wins and names which scenario it came from.
 */
export function selectClaimOutcome(
  report: Report | null,
  reportId: ReportId,
  acceptViews: boolean,
  propertyName: string,
  scenario: string,
): ClaimOutcome {
  if (!report?.jobs?.length) {
    return classifyJob(null, reportId, acceptViews, true, null);
  }
  const indexed = report.jobs.map((job, index) => ({ job, index }));
  const pool = scenario
    ? indexed.filter(({ job }) => job.property === propertyName && job.scenario === scenario)
    : indexed.filter(({ job }) => job.property === propertyName);

  if (!pool.length) {
    return classifyJob(null, reportId, acceptViews, !scenario, null);
  }

  const multipleScenarios = !scenario && new Set(pool.map(({ job }) => job.scenario)).size > 1;
  const outcomes = pool.map(({ job, index }) => ({
    outcome: classifyJob(job, reportId, acceptViews, true, index),
    scenario: job.scenario,
  }));
  const priority = (o: ClaimOutcome): number => {
    if (o.tone === 'bad') return 6;
    if (o.status === 'error') return 5;
    if (o.status === 'stopped') return 4;
    if (o.status === 'unchecked') return 3;
    if (o.status !== 'holds') return 2;
    return 1;
  };
  const chosen = outcomes.reduce((best, cur) =>
    priority(cur.outcome) > priority(best.outcome) ? cur : best,
  );
  return multipleScenarios && chosen.scenario
    ? { ...chosen.outcome, scenario: chosen.scenario }
    : chosen.outcome;
}

/** Trace heading derived strictly from `job.actual` (never from `matched` or verdict colour). */
export function traceTitle(actual: string | null | undefined, trace: Trace): string {
  const n = Math.max(0, trace.steps.length - 1);
  const unit = n === 1 ? 'step' : 'steps';
  const isLasso = trace.end?.kind === 'loop' || trace.end?.kind === 'stuttering';

  if (actual === 'Counterexample') {
    return isLasso ? `Counterexample lasso (${n} ${unit})` : `Counterexample (${n} ${unit})`;
  }
  if (actual === 'Deadlock') {
    return `Deadlock (${n} ${unit})`;
  }
  if (actual === 'NotInductive') {
    return `Induction counterexample (${n} ${unit})`;
  }
  if (actual === 'Witness') {
    return isLasso ? `Witness lasso (${n} ${unit})` : `Witness (${n} ${unit})`;
  }
  return isLasso ? `Lasso trace (${n} ${unit})` : `Trace (${n} ${unit})`;
}

/** Formats the server-parsed `property.parts` AST operators without using any language operator as a separator. */
export function temporalPartsSummary(property: Property): string {
  const parts = property.parts;
  if (!parts?.length) return '';
  return parts.map((p) => p.operator).join(', ');
}
