// The one state of the page: its types, its initial value, the store, and the hooks that read it.
import { useStore } from 'zustand';
import { createStore } from 'zustand/vanilla';
import type { Pins } from '../decision';
import type { Region } from '../camera';
import type { Axes, Flat, Grid, RankedAxes } from '../grid';
import type {
  BlockedAction,
  Change,
  Diagnostic,
  Model,
  RefinementAnswer,
  RefinesClause,
  Report,
  StateGraphAnswer,
  StepState,
  Transition,
} from '../types';

/* The one state of the page. Everything on screen derives from it. An update replaces the state and re-renders. */

export type Selection =
  /** `arrow` is the one arrow clicked, as `diagram|from>to`. Without it, every arrow of the action is selected. */
  | { kind: 'action'; name: string; arrow?: string }
  | { kind: 'variable' | 'property'; name: string }
  | { kind: 'node'; diagram: string; name: string }
  | { kind: 'cell'; facet: number; key: string; values: Record<string, string> };

/** Where the selection was clicked, on screen. */
export type Anchor = Pick<DOMRect, 'left' | 'right' | 'top' | 'bottom'>;

/** A view the person added: a grid with its own axes on the same states, a refinement sheet for one clause, an extra machine, or a single sheet. */
export type View =
  | { kind: 'grid'; axes: Axes }
  | { kind: 'refinement'; instance: string }
  | { kind: 'machine'; state: string }
  | { kind: 'overview'; full?: boolean }
  | { kind: 'decision' | 'graph' | 'sequence' | 'timeline' | 'matrix' | 'claims' };

export type Run = { id: number; gen: number; scope: string; report: Report };
export type HistoryEntry = {
  id: string;
  label: string;
  changes: Change[];
  action: string | null;
  args: string[];
};
export type Walk = {
  example?: boolean;
  scenario: string;
  states: Map<string, StepState>;
  history: HistoryEntry[];
  transitions: Transition[];
  /** Per-action map from `/api/step/successors`: true when `step` can take the action from this state. */
  step_takes?: Record<string, boolean>;
  /** Actions with `step_takes` false that failed at least one guard during the step walk. */
  blocked?: BlockedAction[];
  /** The state a trace failed in, when the walk left that trace. */
  failing: string | null;
};
export type ReportId = 'preview' | number | null;

/** The axes the server offers for a graph it keeps, as the page would choose them from the graph. */
export type ServedChoice = {
  candidates: string[];
  ranked: { pairs: RankedAxes[]; sampled: boolean };
  auto: Axes | null;
  states: number;
};
/** What the server sent for the grids of one report. `loading` while a request is out. */
export type Served = {
  choice: ServedChoice | 'loading' | 'failed';
  /** Each grid by its axes, as `JSON.stringify([x, y])`. */
  grids: Record<string, Grid | 'loading' | 'failed'>;
};
/** What the server sent for `POST /api/refinement` of one `(reportId, instance)` pair. */
export type RefinementEntry = RefinementAnswer | 'loading' | 'evicted' | 'failed';
/** What the server sent for `POST /api/graph` of one `reportId`. */
export type StateGraphEntry = StateGraphAnswer | 'loading' | 'evicted' | 'failed';

/** The states of the selected cell of a grid the server made. `key` names the report, the axes and the cell. */
export type CellStates = { key: string; states: Flat[] | 'loading' | 'failed'; total: number };

export type AppState = {
  output: boolean;
  /** How machines are drawn: chosen by the page (`auto`), left to right (`across`), or top to bottom (`down`). */
  flow: 'auto' | 'across' | 'down';
  model: Model | null;
  refines: RefinesClause[];
  sources: string;
  scenarios: string[];
  unrunScenarios: string[];
  scenario: string;
  diagnostics: Diagnostic[];
  gen: number;
  runs: Run[];
  preview: Report | null;
  reportId: ReportId;
  jobIndex: number | null;
  step: number | null;
  selection: Selection | null;
  anchor: Anchor | null;
  walk: Walk | null;
  allArrows: boolean;
  /** When true and a state or action is selected, hide unrelated machine arrows instead of dimming them. */
  isolate: boolean;
  /** Always false: the workbench never accepts a result under a view that Talia cannot prove safe. The only opt-in
      is `talia check --unverified-view`, whose result file keeps its mark. */
  acceptViews: boolean;
  /** The views added beside the machines and the main grid. A view's id is its position here plus one. */
  views: View[];
  /** Source machines tucked away on load or closed by the person; re-openable from Add view. */
  hiddenMachines: string[];
  /** The left panel is open; folded, it is a thin strip and the canvas takes its room. */
  panel: boolean;
  /** Where each drawing sits, in canvas units, once a person or an agent placed one by hand. Empty: placed for them. */
  placed: Partial<Record<Region, { x: number; y: number }>>;
  /** The drawing placed last. It keeps its place, and a drawing it covers moves out of its way. */
  moved: Region | null;
  busy: boolean;
  connection: string;
  /** The id the server gave this page, and whether an agent works on it now. */
  page: number | null;
  agent: boolean;
  status: string;
  /** The axes a person chose for the grid of a report, by `String(reportId)`. Without an entry, the page picks them. */
  reportAxes: Record<string, Axes>;
  /** The axes of the grid of the path on show. `key` names the path: `walk` during a walk, else its step labels. */
  traceAxes: { key: string; axes: Axes | null } | null;
  /** The grids the server made for each report whose graph it keeps, by `String(reportId)`. */
  served: Record<string, Served>;
  /** The refinement views fetched from `POST /api/refinement`, keyed by `JSON.stringify([reportId, instance])`. */
  refinements: Record<string, RefinementEntry>;
  /** The concrete state graphs fetched from `POST /api/graph`, keyed by `reportId`. */
  stateGraphs: Record<number, StateGraphEntry>;
  /** True after the user closes the State graph sheet so auto-open stays closed on later checks of this model. */
  graphDismissed: boolean;
  decisionDismissed: boolean;
  decisionPins: Pins;
  loadingExample: boolean;
  playing: boolean;
  cellStates: CellStates | null;
};

/* The fields each derived value reads. A component that selects only these fields can pass them to it. */

/** The report on show. */
export type ReportFields = Pick<AppState, 'reportId' | 'preview' | 'runs'>;
/** The check on show. */
export type JobFields = ReportFields & Pick<AppState, 'jobIndex'>;
/** The path on show: the trace of the check, or the walk. */
export type PathFields = JobFields & Pick<AppState, 'walk'>;
/** The path on show and the step of it on show. */
export type StepFields = PathFields & Pick<AppState, 'step'>;
/** The main grid of the path or the run on show. */
export type GridFields = PathFields & Pick<AppState, 'reportAxes' | 'traceAxes' | 'served'>;
/** Every grid on show: the main one and the added ones. */
export type FacetFields = GridFields & Pick<AppState, 'views'>;

/** Where the browser keeps the accept setting of the views, so that a reload has it. */
export const initialState: AppState = {
  model: null,
  refines: [],
  sources: 'Loading source…',
  scenarios: [],
  unrunScenarios: [],
  scenario: '',
  acceptViews: false,
  diagnostics: [],
  gen: 0,
  runs: [],
  preview: null,
  reportId: null,
  jobIndex: null,
  step: null,
  selection: null,
  anchor: null,
  walk: null,
  allArrows: false,
  isolate: false,
  output: false,
  flow: 'auto',
  views: [],
  hiddenMachines: [],
  panel: true,
  placed: {},
  moved: null,
  busy: false,
  connection: 'Connecting',
  page: null,
  agent: false,
  status: '',
  reportAxes: {},
  traceAxes: null,
  served: {},
  refinements: {},
  stateGraphs: {},
  loadingExample: false,
  playing: false,
  decisionPins: new Map(),
  decisionDismissed: false,
  graphDismissed: false,
  cellStates: null,
};

export const store = createStore<AppState>()(() => initialState);

export function getState(): AppState {
  return store.getState();
}

/** The whole state. A component reads it as it renders and checks it again as it subscribes, so an update that
    arrives in between still re-renders it. */
export function useAppState(): AppState {
  return useStore(store);
}

/** One part of the state. The component re-renders only when that part changes. */
export function useApp<T>(selector: (s: AppState) => T): T {
  return useStore(store, selector);
}
