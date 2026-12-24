// Selectors for components that read several fields at once. Each one that builds an object builds a new one on every
// call, so a component passes it through `useShallow`, which keeps the last object while every field is the same.
import { currentIndex, currentPath } from './path';
import type { AppState, FacetFields, StepFields } from './state';

/** What the canvas draws from: the path and the step on show, the grids, the model and the views. */
export type CanvasFields = FacetFields &
  StepFields &
  Pick<
    AppState,
    | 'model'
    | 'gen'
    | 'refines'
    | 'refinements'
    | 'stateGraphs'
    | 'diagnostics'
    | 'flow'
    | 'scenario'
    | 'scenarios'
    | 'selection'
    | 'allArrows'
    | 'isolate'
    | 'placed'
    | 'moved'
    | 'hiddenMachines'
  >;

const NO_DIAGNOSTICS: AppState['diagnostics'] = [];

/** The index of the step on show, or -1 when no path is on show. */
export function stepIndex(s: StepFields): number {
  return currentIndex(s, currentPath(s));
}

/** The fields that give the path on show and the step of it on show. */
export function stepFields(s: AppState): StepFields {
  return {
    reportId: s.reportId,
    preview: s.preview,
    runs: s.runs,
    jobIndex: s.jobIndex,
    walk: s.walk,
    step: s.step,
  };
}

/** The fields the canvas and its drawings read. The diagnostics count only while there is no model to draw. */
export function canvasFields(s: AppState): CanvasFields {
  return {
    ...stepFields(s),
    reportAxes: s.reportAxes,
    traceAxes: s.traceAxes,
    served: s.served,
    views: s.views,
    model: s.model,
    gen: s.gen,
    refines: s.refines,
    refinements: s.refinements,
    stateGraphs: s.stateGraphs,
    diagnostics: s.model ? NO_DIAGNOSTICS : s.diagnostics,
    flow: s.flow,
    scenario: s.scenario,
    scenarios: s.scenarios,
    selection: s.selection,
    allArrows: s.allArrows,
    isolate: s.isolate,
    placed: s.placed,
    moved: s.moved,
    hiddenMachines: s.hiddenMachines,
  };
}

/** What the views reported to an agent follow: what the canvas draws and where, and the id of the page. */
export function viewReportFields(
  s: AppState,
): CanvasFields & Pick<AppState, 'page' | 'decisionPins' | 'playing' | 'busy'> {
  return {
    ...canvasFields(s),
    page: s.page,
    busy: s.busy,
    diagnostics: s.diagnostics,
    decisionPins: s.decisionPins,
    playing: s.playing,
  };
}

/** While the popover is open, what its content reads and the width of the panel beside the canvas. Null while it is
    closed. */
export function popoverFields(
  s: AppState,
): (FacetFields & StepFields & Pick<AppState, 'model' | 'panel'>) | null {
  if (!s.selection || !s.anchor) return null;
  return {
    ...stepFields(s),
    reportAxes: s.reportAxes,
    traceAxes: s.traceAxes,
    served: s.served,
    views: s.views,
    model: s.model,
    panel: s.panel,
  };
}
