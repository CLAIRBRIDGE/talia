// Taking the model, previews and events from the server, and the small settings the page keeps.
import { resetCamera } from '../camera';
import { pipeline } from '../decision';
import { machineGroups } from '../diagram';
import { basename } from '../format';
import { drawModel } from '../layout';
import { opensOverview } from '../overview';
import type { Diagnostic, ModelPayload, Report } from '../types';
import { pickJobIndex } from './reports';
import { type AppState, getState, type View } from './state';
import { update } from './update';

export function setDiagnostics(items: Diagnostic[] | undefined): void {
  update({ diagnostics: items || [] });
}

export function setConnection(connection: string): void {
  update({ connection });
}

/** The page event: this page's id, and whether an agent works on it now. */
export function setPage(page: number, agent: boolean): void {
  update({ page, agent });
}

export function setScenario(scenario: string): void {
  update({ scenario });
}

/* ---------- From the server ---------- */

let modelTurn = 0;

export async function applyModel(
  payload: ModelPayload,
  layout?: (input: string) => Promise<string>,
): Promise<void> {
  // A save that does not compile keeps the last good model on screen. The error box says what is wrong.
  if (!payload.model && getState().model) {
    update({ gen: getState().gen + 1, diagnostics: payload.diagnostics || [] });
    return;
  }
  // The diagrams come from the server, so a model shows when they are ready. A newer save takes over from this one.
  const turn = ++modelTurn;
  const drawError = payload.model ? await drawModel(payload.model, layout) : null;
  if (turn !== modelTurn) return;
  const s = getState();
  const scenarios = payload.scenarios || [];
  const unrunScenarios = payload.unrun_scenarios || [];
  const refines = payload.refines || [];
  const uniqueInstances = [...new Set(refines.map((c) => c.instance))];
  const autoRefinements: Extract<View, { kind: 'refinement' }>[] =
    !s.model && uniqueInstances.length > 0
      ? uniqueInstances.slice(0, 2).map((instance) => ({ kind: 'refinement' as const, instance }))
      : [];
  const views: View[] = autoRefinements.length
    ? [
        ...s.views,
        ...autoRefinements.filter(
          (v) => !s.views.some((x) => x.kind === 'refinement' && x.instance === v.instance),
        ),
      ]
    : [...s.views];
  // Let the overview have the available space on first load. Individual machines
  // remain in Add view, and a save respects the drawings the person chose.
  const overview = !s.model && payload.model && !refines.length && opensOverview(payload.model);
  if (overview) views.push({ kind: 'overview' });
  if (!s.model) resetCamera();
  update({
    model: payload.model,
    refines,
    views,
    // The verdict and the wordmark open Checks when a pipeline fills the canvas.
    panel: overview && pipeline(payload.model) ? false : s.panel,
    hiddenMachines: overview ? machineGroups(payload.model).auto.map((m) => m.state) : s.hiddenMachines,
    refinements: {},
    stateGraphs: {},
    graphDismissed: !s.model ? false : s.graphDismissed,
    gen: s.gen + 1,
    scenarios,
    unrunScenarios,
    walk: null,
    preview: null,
    reportAxes: withoutPreview(s.reportAxes),
    reportId: s.reportId === 'preview' ? null : s.reportId,
    sources: (payload.sources || []).map(basename).join(' + ') || 'Talia model',
    scenario: scenarios.includes(s.scenario) ? s.scenario : scenarios.length > 1 ? '' : scenarios[0] || '',
    diagnostics: [
      ...(payload.diagnostics || []),
      ...(drawError ? [{ message: drawError, source: null }] : []),
    ],
  });
}

/** The axes chosen for each report but the preview. A new preview starts with the axes the page picks. */
function withoutPreview(axes: AppState['reportAxes']): AppState['reportAxes'] {
  const { preview: _, ...rest } = axes;
  return rest;
}

export function applyPreview(preview: Report): void {
  const s = getState();
  // A full result of this same source stays on show: the preview says less.
  if (s.runs.some((run) => run.id === s.reportId && run.gen === s.gen)) {
    update({ preview, reportAxes: withoutPreview(s.reportAxes) });
    return;
  }
  update({
    preview,
    reportAxes: withoutPreview(s.reportAxes),
    reportId: 'preview',
    walk: null,
    jobIndex: pickJobIndex(preview),
    step: null,
    selection: null,
  });
}

export async function loadModel(): Promise<void> {
  try {
    const response = await fetch('/api/model');
    if (!response.ok) throw new Error(`the server answered ${response.status}`);
    await applyModel((await response.json()) as ModelPayload);
  } catch (error) {
    setDiagnostics([{ message: `Cannot load model: ${(error as Error).message}`, source: null }]);
  }
}

/** Picks up a save made while the page was hidden. The same model again leaves the walk and the selection alone. */
async function refreshModel(): Promise<void> {
  try {
    const response = await fetch('/api/model');
    if (!response.ok) return;
    const payload = (await response.json()) as ModelPayload;
    if (
      JSON.stringify(payload.model) !== JSON.stringify(getState().model) ||
      JSON.stringify(payload.refines || []) !== JSON.stringify(getState().refines)
    ) {
      await applyModel(payload);
    }
  } catch {
    // The stream reports a server that has gone.
  }
}

/** Listens to the server. `onView` gets each command an agent sends to the page. */
export function connectEvents(onView: (data: string) => void): void {
  // A browser allows few connections to one server, and a page's stream holds one for as long as it is open. Hidden
  // pages give theirs back, or enough open tabs leave a new page unable to load at all.
  let events: EventSource | null = null;
  const open = () => {
    events = new EventSource('/api/events');
    events.addEventListener('open', () => setConnection('Watching for saves'));
    events.addEventListener('error', () => {
      setConnection('Reconnecting');
      update({ page: null, agent: false });
    });
    events.addEventListener('model', (event) => {
      try {
        void applyModel(JSON.parse(event.data) as ModelPayload);
      } catch (error) {
        setDiagnostics([{ message: `Invalid model update: ${(error as Error).message}`, source: null }]);
      }
    });
    events.addEventListener('view', (event) => onView(event.data));
    // The agent opened another model in this session: the page starts again on it.
    events.addEventListener('opened', () => location.reload());
    events.addEventListener('page', (event) => {
      try {
        const page = JSON.parse(event.data) as { id: number; agent: boolean };
        setPage(page.id, page.agent);
      } catch (error) {
        setDiagnostics([{ message: `Invalid page event: ${(error as Error).message}`, source: null }]);
      }
    });
    events.addEventListener('preview', (event) => {
      try {
        applyPreview(JSON.parse(event.data) as Report);
      } catch (error) {
        setDiagnostics([{ message: `Invalid preview update: ${(error as Error).message}`, source: null }]);
      }
    });
  };
  const close = () => {
    events?.close();
    events = null;
    update({ page: null, agent: false });
  };
  window.addEventListener('pagehide', close);
  window.addEventListener('pageshow', (event) => {
    if (event.persisted) location.reload();
  });
  document.addEventListener('visibilitychange', () => {
    if (document.hidden) {
      close();
    } else if (!events) {
      open();
      void refreshModel();
    }
  });
  if (!document.hidden) open();
}
