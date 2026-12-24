// The state of the page, split by subject under `store/`. This file only gathers it under one name.

export {
  addView,
  alongArrow,
  anchorAt,
  arrangeDrawings,
  hideMachine,
  machineViewId,
  placeDrawing,
  refinementViewId,
  removeView,
  select,
  selectFromKey,
  sequenceView,
  setAllArrows,
  setFacet,
  setFlow,
  setIsolate,
  setOutput,
  tidyDrawings,
  toggleOverviewMap,
  togglePanel,
  viewId,
} from './store/canvas';
export { loadKept, runCheck, selectJob, selectReport, showAgentRun } from './store/checks';
export {
  type CanvasFields,
  canvasFields,
  popoverFields,
  stepFields,
  stepIndex,
  viewReportFields,
} from './store/fields';
export { canAddFacet, currentFacets, currentGrid, type GridSource, gridSource } from './store/grids';
export { stateGraphEntryOf } from './store/stateGraph';
export {
  applyModel,
  applyPreview,
  connectEvents,
  loadModel,
  setConnection,
  setDiagnostics,
  setPage,
  setScenario,
} from './store/model';
export { currentIndex, currentPath, type PathStep, pathFails, stepFails } from './store/path';
export { refinementEntryOf, refinementKey } from './store/refinement';
export {
  currentDecision,
  currentJob,
  currentReport,
  currentRun,
  goodResult,
  jobName,
  jobOk,
  pickJobIndex,
  reportCounts,
  reportFailed,
  reportOpen,
  runMark,
  verdictHeadline,
} from './store/reports';
export { selectedCellStates } from './store/served';
export {
  type Anchor,
  type AppState,
  type FacetFields,
  type GridFields,
  getState,
  type HistoryEntry,
  initialState,
  type JobFields,
  type PathFields,
  type RefinementEntry,
  type ReportFields,
  type ReportId,
  type Run,
  type Selection,
  type StateGraphEntry,
  type StepFields,
  store,
  useApp,
  useAppState,
  type View,
  type Walk,
} from './store/state';
export {
  goToStep,
  nextTransition,
  pressStep,
  takeTransition,
  transitionName,
  walkFromHere,
} from './store/stepping';
export { settle } from './store/update';
