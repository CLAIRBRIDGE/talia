import { fitCamera } from './camera';
import { filtersFor } from './decision';
import { inspect, type Subject } from './inspection';
import { setPlayback } from './playback';
import {
  currentDecision,
  currentJob,
  currentPath,
  currentRun,
  getState,
  goToStep,
  pressStep,
  select,
  selectJob,
  runCheck,
  setScenario,
  stepIndex,
  takeTransition,
  viewId,
  walkFromHere,
} from './store';
import { exampleWalk } from './store/stepping';
import { update } from './store/update';

type Control = {
  action: string;
  kind?: Subject['kind'];
  name?: string;
  index?: number;
  filters?: Record<string, string>;
};

/** Use the same model actions and playhead as the page. Reject stale names before changing the selection. */
export async function controlView({ action, kind, name, index, filters }: Control) {
  const s = getState();
  const at = stepIndex(s);
  const path = currentPath(s);
  switch (action) {
    case 'run':
      if (s.busy) return 'A check is already running.';
      if (name !== undefined) {
        if (!s.scenarios.includes(name)) return 'Unknown scenario.';
        setScenario(name);
      }
      // The search can outlive an MCP page request. Report busy immediately.
      void runCheck();
      return;
    case 'fit':
      fitCamera();
      return;
    case 'filter': {
      const flow = currentDecision(s);
      if (!flow || !viewId(s, 'decision')) return 'Open a decision flow first.';
      if (!filters || typeof filters !== 'object' || Array.isArray(filters))
        return 'Expected decision filters.';
      const pins = filtersFor(flow, filters);
      if (typeof pins === 'string') return pins;
      update({ decisionPins: pins });
      return;
    }
    case 'select': {
      const items =
        kind === 'variable'
          ? s.model?.state
          : kind === 'action'
            ? s.model?.actions
            : kind === 'property'
              ? s.model?.properties
              : undefined;
      if (!kind || !name || !items?.some((item) => item.name === name)) return 'Unknown model selection.';
      if (kind === 'property' && currentJob(s)?.property === name && !s.walk) select({ kind, name });
      else if (s.selection?.kind !== kind || s.selection.name !== name) inspect({ kind, name });
      return;
    }
    case 'clear':
      if (s.walk?.example) update({ walk: null, step: null, selection: null });
      else if (!s.walk && s.jobIndex !== null) selectJob(null);
      else select(null);
      return;
    case 'pause':
      return setPlayback(false);
    case 'play':
      return setPlayback(true);
    case 'previous':
    case 'step': {
      const target = action === 'previous' ? at - 1 : index;
      if (!path.length) return 'No trace or walk is on show.';
      if (target === undefined || !Number.isInteger(target) || target < 0 || target >= path.length)
        return 'Step must be between 0 and ' + (path.length - 1) + '.';
      await goToStep(target);
      break;
    }
    case 'take': {
      const transition = index !== undefined && Number.isInteger(index) && s.walk?.transitions[index];
      if (!transition) return 'Choose an enabled transition from choices.';
      await setPlayback(false);
      await takeTransition(transition);
      break;
    }
    case 'walk':
      if (s.walk || !currentJob(s)?.trace || currentRun(s)?.gen !== s.gen)
        return 'Select a trace for this model first.';
      await setPlayback(false);
      await walkFromHere();
      break;
    case 'next':
      if (!path.length && s.decisionPins.size && currentDecision(s) && viewId(s, 'decision'))
        return exampleWalk();
      if (s.walk && at === path.length - 1 && !s.walk.transitions.length) return 'No enabled transition.';
      await pressStep();
      break;
    default:
      return 'Unknown Workbench action.';
  }
  if (s.diagnostics !== getState().diagnostics) return getState().diagnostics[0]?.message;
}
