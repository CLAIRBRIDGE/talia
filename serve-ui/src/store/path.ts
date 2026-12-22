// The path on show: the checker's trace or the steps taken by hand, and where it fails.
import { actionName, formatValue } from '../format';
import type { Flat } from '../grid';
import type { Change, Job, StepState } from '../types';
import { applyChange, flatOfValues, type StateValues } from '../walk';
import { currentJob } from './reports';
import type { AppState, PathFields, Walk } from './state';

export type PathStep = {
  label: string;
  changes: Change[];
  flat: Flat;
  action: string | null;
  args: string[];
};

const pathOfWalk = new WeakMap<Walk, PathStep[]>();
const pathOfJob = new WeakMap<Job, PathStep[]>();
const NO_PATH: PathStep[] = [];

/** What the step list shows: the checker's trace, or the steps taken by hand. */
export function currentPath(s: PathFields): PathStep[] {
  if (s.walk) {
    const walk = s.walk;
    let path = pathOfWalk.get(walk);
    if (!path) {
      path = walk.history.map((entry, index) => ({
        label: index ? entry.label : 'Initial state',
        changes: entry.changes,
        flat: flatOfValues((walk.states.get(entry.id) as StepState).values),
        action: entry.action,
        args: entry.args,
      }));
      pathOfWalk.set(walk, path);
    }
    return path;
  }
  const job = currentJob(s);
  if (!job?.trace) return NO_PATH;
  let path = pathOfJob.get(job);
  if (!path) {
    // The state after each step, built as a walk builds it, so a map key reads the same in a path and in a cell.
    const values: StateValues = [];
    path = job.trace.steps.map((step) => {
      for (const change of step.changes) {
        if (values.some((item) => item.name === change.path) || change.path.includes('[')) {
          applyChange(values, change);
        } else {
          values.push({ name: change.path, value: structuredClone(change.after) });
        }
      }
      return {
        label: step.initial ? 'Initial state' : actionName(step.action),
        changes: step.changes,
        flat: flatOfValues(values),
        action: step.initial ? null : step.action.name,
        args: step.action.arguments.map((item) => formatValue(item.value)),
      };
    });
    pathOfJob.set(job, path);
  }
  return path;
}

export function currentIndex(s: Pick<AppState, 'step'>, path: PathStep[]): number {
  if (!path.length) return -1;
  return Math.min(s.step == null ? path.length - 1 : s.step, path.length - 1);
}

export function pathFails(s: PathFields): boolean {
  if (s.walk) return false;
  const job = currentJob(s);
  return Boolean(job?.trace && !job.trace.end && ['Counterexample', 'Deadlock'].includes(job.actual));
}

/** Whether a step of the path on show is the failure. A walk knows it by state, since it can leave the trace. */
export function stepFails(s: PathFields, index: number): boolean {
  if (s.walk) return s.walk.failing !== null && s.walk.history[index]?.id === s.walk.failing;
  return pathFails(s) && index === currentPath(s).length - 1;
}
