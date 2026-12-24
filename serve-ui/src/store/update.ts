// Applying a change to the state, and keeping the trace axes in step with the path on show.
import { candidates } from '../grid';
import { autoOf, dataOfPath, traceKey } from './gridData';
import { currentPath } from './path';
import { fetchRefinements } from './refinement';
import { currentReport } from './reports';
import { fetchServed, servedOf } from './served';
import { type AppState, store } from './state';
import { fetchStateGraph } from './stateGraph';

/** Applies the patch, settles the trace axes, and re-renders. Then asks the server for a grid now on show that it has
    not sent. */
export function update(patch: Partial<AppState>): void {
  const before = store.getState();
  const state = { ...before, ...patch };
  if (state.reportId !== before.reportId || state.gen !== before.gen) state.decisionPins = new Map();
  if (state.walk?.example && before.decisionPins !== state.decisionPins) {
    state.walk = null;
    state.step = null;
  }
  if (
    state.gen !== before.gen ||
    state.reportId !== before.reportId ||
    state.jobIndex !== before.jobIndex ||
    state.walk?.history !== before.walk?.history
  )
    state.playing = false;
  store.setState(settle(state), true);
  const next = store.getState();
  fetchServed(next);
  fetchRefinements(next);
  fetchStateGraph(next);
}

/** The trace axes that follow from `s`. A new path takes the axes the page picks. A walk grows as it goes, so it keeps
    its axes for as long as they still fit. Returns `s` itself when nothing changes. */
export function settle(s: AppState): AppState {
  if (currentReport(s)?.graph || servedOf(s)) return s;
  const path = currentPath(s);
  if (!path.length) return s;
  const key = traceKey(s, path);
  const held = s.traceAxes?.key === key ? s.traceAxes.axes : undefined;
  if (held !== undefined && !s.walk) return s;
  const data = dataOfPath(path);
  const usable = candidates(data);
  if (held && usable.includes(held.x) && usable.includes(held.y)) return s;
  const axes = autoOf(data);
  if (held !== undefined && held?.x === axes?.x && held?.y === axes?.y) return s;
  return { ...s, traceAxes: { key, axes } };
}
