// Walking the model by hand: taking steps, going to a step, and turning a trace into a walk.
import { formatValue, stepName } from '../format';
import { randomKey } from '../secure';
import type { BlockedAction, StepState, Transition } from '../types';
import { addSuccessor, flatKey, flatOfValues, matchStep, nextTransition } from '../walk';
import { setDiagnostics } from './model';
import { currentIndex, currentPath, type PathStep, pathFails } from './path';
import { currentDecision, currentJob, currentRun } from './reports';
import { matchingRows } from '../decision';
import { type AppState, getState, type HistoryEntry, type Walk } from './state';
import { update } from './update';

export { nextTransition };

async function post<T>(path: string, payload: unknown): Promise<T> {
  const response = await fetch(path, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify(payload),
  });
  const value = await response.json();
  if (!response.ok) throw new Error(value.diagnostics?.[0]?.message || `Request failed (${response.status})`);
  return value as T;
}

/* ---------- Walking by hand ---------- */

let walkRequest = 0;
/** Names this page's walk on the server, so that a walk in another tab does not replace it. */
const walkKey = randomKey();

/** Loads what can happen after step `at` of `walk`, by default its last, then shows the walk. A later request wins. */
async function showWalk(
  walk: Omit<Walk, 'transitions' | 'step_takes' | 'blocked'>,
  patch: Partial<AppState> = {},
  at = walk.history.length - 1,
): Promise<void> {
  const request = ++walkRequest;
  const from = walk.history[at] as HistoryEntry;
  const payload = await post<{
    transitions: Transition[];
    step_takes?: Record<string, boolean>;
    blocked?: BlockedAction[];
  }>('/api/step/successors', {
    state: from.id,
    walk: walkKey,
  });
  if (request !== walkRequest) return;
  update({
    ...patch,
    walk: {
      ...walk,
      transitions: payload.transitions,
      step_takes: payload.step_takes,
      blocked: payload.blocked ?? [],
    },
    status: `${payload.transitions.length} transitions from this state.`,
  });
}

/** A step's name with its arguments. The server sends a value for each parameter of the action. */
export function transitionName(_s: Partial<AppState>, item: Transition): string {
  return stepName(item);
}

/** Shows the messages of changes the page could not apply as the server sent them. */
function showProblems(problems: string[]): void {
  if (problems.length) setDiagnostics(problems.map((message) => ({ message, source: null })));
}

function stepEntry(item: Transition): HistoryEntry {
  return {
    id: item.successor,
    label: transitionName(getState(), item),
    changes: item.changes,
    action: item.action,
    args: item.arguments.map((argument) => formatValue(argument.value)),
  };
}

export async function takeTransition(item: Transition): Promise<void> {
  const walk = getState().walk;
  if (!walk) return;
  const at = currentIndex(getState(), currentPath(getState()));
  // Taking the step that already comes next keeps the later steps. Any other step replaces them.
  const following = walk.history[at + 1];
  if (following?.id === item.successor && following.action === item.action) {
    await goToStep(at + 1);
    return;
  }
  try {
    const states = new Map(walk.states);
    const problems = addSuccessor(states, (walk.history[at] as HistoryEntry).id, item);
    await showWalk(
      {
        scenario: walk.scenario,
        states,
        history: [...walk.history.slice(0, at + 1), stepEntry(item)],
        failing: walk.failing,
      },
      { selection: null, step: null },
    );
    showProblems(problems);
    document.getElementById('start-step')?.focus();
  } catch (error) {
    setDiagnostics([{ message: (error as Error).message, source: null }]);
  }
}

async function startWalk(): Promise<void> {
  try {
    const payload = await post<{ scenario: string; states: StepState[] }>('/api/step/start', {
      scenario: getState().scenario || getState().scenarios[0],
      walk: walkKey,
    });
    const first = payload.states[0] as StepState;
    await showWalk(
      {
        scenario: payload.scenario,
        states: new Map(payload.states.map((item) => [item.id, item])),
        history: [{ id: first.id, label: 'Initial state', changes: [], action: null, args: [] }],
        failing: null,
      },
      { step: null, selection: null },
    );
  } catch (error) {
    setDiagnostics([{ message: `Cannot start stepping: ${(error as Error).message}`, source: null }]);
  }
}

export async function goToStep(index: number, playback = false): Promise<void> {
  if (!playback && getState().playing) update({ playing: false });
  const path = currentPath(getState());
  if (index < 0 || index >= path.length) return;
  const walking = getState().walk;
  if (walking) {
    const { transitions: _, ...walk } = walking;
    try {
      await showWalk(walk, { step: index }, index);
    } catch (error) {
      setDiagnostics([{ message: (error as Error).message, source: null }]);
    }
    return;
  }
  update({ step: index, status: `Step ${index}: ${(path[index] as PathStep).label}` });
}

let stepBusy = false;

/** On a trace, the next step of the path. Otherwise a walk by hand, which starts here if it has not. Back in a walk,
    the next step already taken. */
export async function pressStep(): Promise<void> {
  if (getState().playing) update({ playing: false });
  if (stepBusy) return;
  const s = getState();
  if (
    !currentPath(s).length &&
    s.decisionPins.size &&
    s.views.some((v) => v.kind === 'decision') &&
    currentDecision(s)
  ) {
    const error = await exampleWalk();
    if (error) setDiagnostics([{ message: error }]);
    return;
  }
  stepBusy = true;
  try {
    if (!getState().walk && currentJob(getState())?.trace) {
      const path = currentPath(getState());
      const active = currentIndex(getState(), path);
      void goToStep(active >= path.length - 1 ? 0 : active + 1);
      return;
    }
    // The first press shows the initial state and what can happen, and takes no step yet.
    const walk = getState().walk;
    if (!walk) {
      await startWalk();
      return;
    }
    const path = currentPath(getState());
    const active = currentIndex(getState(), path);
    if (active < path.length - 1) await goToStep(active + 1);
    else {
      const next = nextTransition(walk, walk.transitions);
      if (next) await takeTransition(next);
    }
  } finally {
    stepBusy = false;
  }
}

/** Turns the trace on show into a walk that stands at the current step. The server knows states only by the IDs of its
    own stepping session, so this replays the trace from the start. The later steps stay, so the way to the failure is
    still there. */
export async function walkFromHere(): Promise<void> {
  const job = currentJob(getState());
  if (stepBusy || getState().walk || !job?.trace) return;
  stepBusy = true;
  try {
    const path = currentPath(getState());
    const at = currentIndex(getState(), path);
    const failed = pathFails(getState());
    const start = await post<{ scenario: string; states: StepState[] }>('/api/step/start', {
      scenario: job.scenario,
      walk: walkKey,
    });
    const initial = flatKey((path[0] as PathStep).flat);
    const first = start.states.find((item) => flatKey(flatOfValues(item.values)) === initial);
    if (!first) throw new Error('its initial state is not in the current model.');
    const states = new Map(start.states.map((item) => [item.id, item]));
    const history: HistoryEntry[] = [
      { id: first.id, label: 'Initial state', changes: [], action: null, args: [] },
    ];
    const problems: string[] = [];
    for (const step of job.trace.steps.slice(1)) {
      const from = (history[history.length - 1] as HistoryEntry).id;
      const { transitions } = await post<{ transitions: Transition[] }>('/api/step/successors', {
        state: from,
        walk: walkKey,
      });
      const taken = matchStep(transitions, step);
      if (!taken) throw new Error(`step ${step.index} cannot happen in the current model.`);
      problems.push(...addSuccessor(states, from, taken));
      history.push(stepEntry(taken));
    }
    if (currentJob(getState()) !== job || getState().walk) return;
    const failing = failed ? (history[history.length - 1] as HistoryEntry).id : null;
    await showWalk({ scenario: start.scenario, states, history, failing }, { step: at, selection: null }, at);
    showProblems(problems);
    document.getElementById('start-step')?.focus();
  } catch (error) {
    setDiagnostics([{ message: `Cannot walk from this trace: ${(error as Error).message}`, source: null }]);
  } finally {
    stepBusy = false;
  }
}

/** Resolve one filtered example against the live explorer. Each action must have
 * exactly one successor, and the initial state must be unambiguous. */
export async function exampleWalk() {
  const before = getState();
  const flow = currentDecision(before);
  const scenario = currentRun(before)?.report.jobs.find((j) => j.reason !== 'not selected')?.scenario;
  if (!flow || !scenario || !before.views.some((v) => v.kind === 'decision'))
    return 'Select a trace or open a decision flow first.';
  if (stepBusy) return 'A step is already in progress.';
  const row = matchingRows(flow, before.decisionPins)[0];
  if (row === undefined) return 'No path matches these inputs.';
  const request = ++walkRequest;
  stepBusy = true;
  update({ loadingExample: true });
  try {
    const start = await post<{ scenario: string; states: StepState[] }>('/api/step/start', {
      scenario,
      walk: walkKey,
    });
    const matches = start.states.filter((item) =>
      flow.inputs.every((f) => {
        const cell = item.values.find((v) => v.name === f.name);
        return cell && formatValue(cell.value) === f.labels[f.codes[row]];
      }),
    );
    if (matches.length !== 1) return 'The example needs a unique initial state.';
    const first = matches[0];
    const states = new Map([[first.id, first]]);
    const history: HistoryEntry[] = [
      { id: first.id, label: 'Initial state', changes: [], action: null, args: [] },
    ];
    let from = first.id;
    for (const stage of flow.stages.slice(1)) {
      const { transitions } = await post<{ transitions: Transition[] }>('/api/step/successors', {
        state: from,
        walk: walkKey,
      });
      const next = transitions[0];
      if (transitions.length !== 1 || next.action !== stage.action)
        return 'This path differs from the checked model.';
      const problems = addSuccessor(states, from, next);
      if (problems.length) return problems[0];
      history.push(stepEntry(next));
      from = next.successor;
    }
    const terminal = states.get(from);
    if (!terminal) return 'The final state is unavailable.';
    const flat = flatOfValues(terminal.values);
    for (const stage of flow.stages.slice(1)) {
      for (const field of stage.dimensions) {
        const outcome =
          field.fields.length === 1
            ? flat[field.name]
            : field.fields
                .filter((name) => flat[name] === 'true')
                .map((name) => name.slice(field.name.length + 1))
                .join(' + ') || 'None';
        if (outcome !== field.labels[field.codes[row]])
          return 'This outcome differs from the checked model. Run a fresh check.';
      }
    }
    const now = getState();
    if (
      request !== walkRequest ||
      currentDecision(now) !== flow ||
      now.decisionPins !== before.decisionPins ||
      now.jobIndex !== before.jobIndex ||
      !now.loadingExample
    )
      return 'Example cancelled.';
    await showWalk(
      { scenario: start.scenario, states, history, failing: null, example: true },
      { step: 0, selection: null, jobIndex: null },
      0,
    );
  } catch (error) {
    return (error as Error).message;
  } finally {
    stepBusy = false;
    update({ loadingExample: false });
  }
}
