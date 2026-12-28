import { flushSync } from 'react-dom';
import { type Area, currentRegions, focusRegion, type Region } from './camera';
import { sequenceOf } from './components/Sequence';
import { controlView } from './control';
import { decisionSummary } from './decision';
import { machineGroups } from './diagram';
import type { Axes } from './grid';
import {
  type AppState,
  addView,
  arrangeDrawings,
  canAddFacet,
  currentDecision,
  currentFacets,
  currentIndex,
  currentJob,
  currentPath,
  type FacetFields,
  getState,
  goToStep,
  gridSource,
  jobName,
  machineViewId,
  type PathFields,
  refinementViewId,
  removeView,
  sequenceView,
  showAgentRun,
  tidyDrawings,
  transitionName,
  viewId,
} from './store';
import type { Report } from './types';

/* The views on the canvas, as the page reports them to `talia serve` for an agent, and the commands an agent sends
   back. The page owns its views: an agent's command does what the Add view menu and a remove button do. */

/** Why a sequence chart cannot be added now, or undefined when it can. */
export function sequenceReason(s: PathFields & Pick<AppState, 'model' | 'views'>): string | undefined {
  if (sequenceView(s)) return 'Already on the canvas.';
  if (currentPath(s).length < 2) return 'Needs a trace or a walk.';
  return sequenceOf(s) ? undefined : 'Needs a machine over a map with two keys or more.';
}

/** Why a variable timeline cannot be added now, or undefined when it can. */
export function timelineReason(s: PathFields & Pick<AppState, 'views'>): string | undefined {
  if (viewId(s, 'timeline')) return 'Already on the canvas.';
  return currentPath(s).length < 2 ? 'Needs a trace or a walk.' : undefined;
}

export function decisionReason(
  s: Pick<AppState, 'model' | 'gen' | 'reportId' | 'preview' | 'runs' | 'views'>,
): string | undefined {
  if (viewId(s, 'decision')) return 'Already on the canvas.';
  return currentDecision(s) ? undefined : 'Needs a complete check graph with one action sequence.';
}

export function overviewReason(s: Pick<AppState, 'model' | 'views'>): string | undefined {
  if (viewId(s, 'overview')) return 'Already on the canvas.';
  return s.model ? undefined : 'Needs a model.';
}

/** Why a read and write matrix cannot be added now, or undefined when it can. */
export function matrixReason(s: Pick<AppState, 'model' | 'views'>): string | undefined {
  if (viewId(s, 'matrix')) return 'Already on the canvas.';
  return s.model ? undefined : 'Needs a model.';
}

/** Why the claims sheet cannot be added now, or undefined when it can. */
export function claimsReason(s: Pick<AppState, 'model' | 'views'>): string | undefined {
  if (viewId(s, 'claims')) return 'Already on the canvas.';
  if (!s.model) return 'Needs a model.';
  return s.model.properties.length || s.model.state?.length ? undefined : 'The model has no claims.';
}

/** Why the observed state graph cannot be added now, or undefined when it can. */
export function graphReason(s: Pick<AppState, 'model' | 'views'>): string | undefined {
  if (viewId(s, 'graph')) return 'Already on the canvas.';
  return s.model ? undefined : 'Needs a model.';
}

/** Why a refinement sheet (for `instance`, or any remaining clause) cannot be added now, or undefined when it can. */
export function refinementReason(
  s: Pick<AppState, 'model' | 'refines' | 'views'>,
  instance?: string,
): string | undefined {
  if (!s.model) return 'Needs a model.';
  if (!s.refines.length) return 'The model has no refines clause.';
  if (instance) {
    if (!s.refines.some((c) => c.instance === instance))
      return `Unknown refines instance ${JSON.stringify(instance)}.`;
    return refinementViewId(s, instance) ? 'Already on the canvas.' : undefined;
  }
  return s.refines.some((c) => !refinementViewId(s, c.instance))
    ? undefined
    : 'Every refines clause is on the canvas.';
}

/** Why a machine (for `state`, or any remaining) cannot be added now. */
export function machineReason(
  s: Pick<AppState, 'model' | 'views' | 'hiddenMachines'>,
  state?: string,
): string | undefined {
  if (!s.model) return 'Needs a model.';
  const { menu } = machineGroups(s.model, s.hiddenMachines);
  if (!menu.length) return 'All machines are already on the canvas.';
  if (state) {
    if (!menu.some((m) => m.state === state)) return `Machine ${JSON.stringify(state)} is not in Add view.`;
    return machineViewId(s, state) ? 'Already on the canvas.' : undefined;
  }
  return menu.some((m) => !machineViewId(s, m.state)) ? undefined : 'Every machine is on the canvas.';
}

/** Why a grid cannot be added now, or undefined when it can. */
export function gridReason(s: FacetFields): string | undefined {
  const source = gridSource(s);
  if (!source) return 'Needs a check, a trace or a walk.';
  if (source.loading && !source.axes) return 'The grid is still loading.';
  if (!source.axes)
    return 'Needs two state values with 2 to 8 distinct values each: a variable, or one key or field of it.';
  return canAddFacet(s) ? undefined : 'Every pair of axes is on the canvas.';
}

/** The most axis pairs a report lists. The agent can still name any axis in the list. */
const LISTED_PAIRS = 8;

function report(s: AppState): Record<string, unknown> {
  const grids = new Map(currentFacets(s).map(({ facet, grid }) => [facet, grid]));
  const main = grids.get(0);
  const sequence = sequenceOf(s);
  const shown: Record<string, unknown>[] = main ? [{ id: 0, kind: 'grid', x: main.x, y: main.y }] : [];
  s.views.forEach((view, i) => {
    const id = i + 1;
    if (view.kind === 'grid') {
      shown.push({
        id,
        kind: 'grid',
        x: view.axes.x,
        y: view.axes.y,
        ...(grids.has(id) ? {} : { drawn: false }),
      });
    } else if (view.kind === 'sequence') {
      shown.push({
        id,
        kind: 'sequence',
        ...(sequence ? { lanes: sequence.lanes.map((lane) => lane.id) } : { drawn: false }),
      });
    } else if (view.kind === 'refinement') {
      const drawn = s.refines.some((c) => c.instance === view.instance);
      shown.push({
        id,
        kind: 'refinement',
        instance: view.instance,
        ...(drawn ? {} : { drawn: false }),
      });
    } else if (view.kind === 'machine') {
      const drawn = machineGroups(s.model).extra.some((m) => m.state === view.state);
      shown.push({
        id,
        kind: 'machine',
        state: view.state,
        ...(drawn ? {} : { drawn: false }),
      });
    } else {
      const drawn =
        view.kind === 'decision'
          ? Boolean(currentDecision(s))
          : view.kind === 'timeline'
            ? currentPath(s).length >= 2
            : Boolean(s.model);
      shown.push({ id, kind: view.kind, ...(drawn ? {} : { drawn: false }) });
    }
  });
  const source = gridSource(s);
  const ranked = source?.axes ? source.ranked() : null;
  const grid: Record<string, unknown> = { kind: 'grid' };
  const gridWhy = gridReason(s);
  if (gridWhy) grid.reason = gridWhy;
  if (source?.axes && ranked) {
    grid.axes = source.candidates;
    grid.pairs = ranked.pairs.slice(0, LISTED_PAIRS);
    if (ranked.sampled) grid.sampled = true;
  }
  const chart: Record<string, unknown> = { kind: 'sequence' };
  const chartWhy = sequenceReason(s);
  if (chartWhy) chart.reason = chartWhy;
  const path = currentPath(s);
  const job = currentJob(s);
  const step = path.length ? currentIndex(s, path) : null;
  const onShow = s.walk
    ? { kind: 'walk', scenario: s.walk.scenario, steps: path.length - 1, step }
    : job?.trace
      ? {
          kind: 'trace',
          check: jobName(job),
          scenario: job.scenario,
          result: job.actual,
          steps: path.length - 1,
          step,
        }
      : null;
  const refWhy = refinementReason(s);
  const refinement: Record<string, unknown> = { kind: 'refinement' };
  if (refWhy) refinement.reason = refWhy;
  if (s.refines.length) refinement.instances = s.refines.map((c) => c.instance);
  const menuMachines = machineGroups(s.model, s.hiddenMachines).menu;
  const extraMachines: Record<string, unknown>[] = menuMachines.length
    ? [
        {
          kind: 'machine',
          states: menuMachines.map((m) => m.state),
          ...(machineReason(s) ? { reason: machineReason(s) } : {}),
        },
      ]
    : [];
  const others = (
    [
      ['graph', graphReason(s)],
      ['timeline', timelineReason(s)],
      ['overview', overviewReason(s)],
      ['decision', decisionReason(s)],
      ['matrix', matrixReason(s)],
      ['claims', claimsReason(s)],
    ] as const
  ).map(([kind, reason]) => (reason ? { kind, reason } : { kind }));
  // Where each drawing is, so an agent knows what is beside what. `states` holds the main grid and every added grid.
  const drawings = Object.entries(currentRegions()).map(([name, area]) => ({
    drawing: name,
    x: Math.round(area.x),
    y: Math.round(area.y),
    w: Math.round(area.w),
    h: Math.round(area.h),
  }));
  const layout = { placed: Object.keys(s.placed).length ? 'by hand' : 'automatic', drawings };
  const data = currentDecision(s);
  return {
    shown,
    available: [grid, chart, refinement, ...extraMachines, ...others],
    path: onShow,
    layout,
    selection: s.selection,
    playing: s.playing,
    busy: s.busy,
    scenario: s.scenario,
    ...(s.diagnostics.length ? { diagnostic: s.diagnostics[0]?.message } : {}),
    ...(s.walk?.example ? { example: true } : {}),
    ...(step !== null
      ? { currentStep: path[step].label, changes: path[step].changes.slice(0, 40).map((c) => c.path) }
      : {}),
    ...(data ? { decision: decisionSummary(data, s.decisionPins) } : {}),
    ...(s.walk
      ? { choices: s.walk.transitions.map((item, index) => ({ index, label: transitionName(s, item) })) }
      : {}),
  };
}

/** Does one agent command, and gives the page's reason when it cannot. */
function apply(command: unknown): string | undefined | Promise<string | undefined> {
  const s = getState();
  const item = command as {
    action?: string;
    control?: Parameters<typeof controlView>[0];
    id?: number;
    view?: { kind?: string; x?: string; y?: string; instance?: string; state?: string };
  };
  if (item.action === 'control' && item.control) return controlView(item.control);
  if (item.action === 'hide') {
    const id = Number(item.id);
    if (!Number.isInteger(id) || id < 1 || id > s.views.length) return `There is no view ${item.id}.`;
    removeView(id);
    return undefined;
  }
  if (item.action === 'tidy') {
    tidyDrawings();
    return undefined;
  }
  if (item.action === 'arrange') return arrangeRows((command as { rows?: unknown }).rows);
  if (item.action === 'focus') {
    const drawing = (command as { drawing?: string }).drawing as Region;
    const regions = currentRegions();
    if (!regions[drawing]) return notShown(drawing, regions);
    focusRegion(drawing);
    return undefined;
  }
  if (item.action === 'select') {
    const { report, job } = command as { report?: Report; job?: number };
    const chosen =
      Array.isArray(report?.jobs) && Number.isInteger(job) ? report.jobs[job as number] : undefined;
    if (!report || !chosen?.trace) return 'select needs a report and the index of a job with a trace.';
    showAgentRun(report, job as number);
    return undefined;
  }
  if (item.action === 'step') {
    const index = Number((command as { index?: unknown }).index);
    const last = currentPath(s).length - 1;
    if (last < 0) return 'No trace or walk is on show.';
    if (!Number.isInteger(index) || index < 0 || index > last) return `step must be 0 through ${last}.`;
    return goToStep(index).then(() => undefined);
  }
  if (item.action !== 'show') return `Unknown view command ${JSON.stringify(item.action)}.`;
  const single = {
    graph: graphReason,
    sequence: sequenceReason,
    timeline: timelineReason,
    overview: overviewReason,
    decision: decisionReason,
    matrix: matrixReason,
    claims: claimsReason,
  } as const;
  const kind = item.view?.kind as keyof typeof single;
  if (kind in single) {
    const why = single[kind](s);
    if (why) return why;
    addView(kind);
    return undefined;
  }
  if (item.view?.kind === 'refinement') {
    const inst = item.view.instance;
    const why = refinementReason(s, inst);
    if (why) return why;
    addView('refinement', inst);
    return undefined;
  }
  if (item.view?.kind === 'machine') {
    const st = item.view.state;
    const why = machineReason(s, st);
    if (why) return why;
    addView('machine', st);
    return undefined;
  }
  if (item.view?.kind !== 'grid') return `Unknown kind of view ${JSON.stringify(item.view?.kind)}.`;
  const source = gridSource(s);
  if (!source?.axes) return gridReason(s);
  const axes = source.candidates;
  const { x, y } = item.view as Axes;
  for (const axis of [x, y]) {
    if (!axes.includes(axis))
      return `${JSON.stringify(axis)} is not an axis. The axes are ${axes.join(', ')}.`;
  }
  const same = currentFacets(s).find(
    ({ grid }) => (grid.x === x && grid.y === y) || (grid.x === y && grid.y === x),
  );
  if (same) return `That grid is already on the canvas as view ${same.facet}.`;
  addView('grid', { x, y });
  return undefined;
}

/** Gap between two drawings an agent puts side by side, as the automatic layout leaves. */
const GAP = 64;

function notShown(drawing: unknown, regions: Partial<Record<Region, Area>>): string {
  return `${JSON.stringify(drawing)} is not on the canvas. The drawings are ${Object.keys(regions).join(', ')}.`;
}

/** Puts the drawings in the rows an agent gives: each row left to right with its tops in line, the rows top to bottom.
    A drawing on the canvas that the rows leave out goes in one more row at the end. */
function arrangeRows(rows: unknown): string | undefined {
  const regions = currentRegions();
  if (!Array.isArray(rows) || !rows.length || !rows.every((row) => Array.isArray(row) && row.length)) {
    return 'rows must be a list of rows, each a list of drawing names.';
  }
  const named = rows.flat() as Region[];
  const missing = named.find((name) => !regions[name]);
  if (missing) return notShown(missing, regions);
  const twice = named.find((name, i) => named.indexOf(name) !== i);
  if (twice) return `${JSON.stringify(twice)} is named twice.`;
  const rest = (Object.keys(regions) as Region[]).filter((name) => !named.includes(name));
  const placed: Partial<Record<Region, { x: number; y: number }>> = {};
  let y = 0;
  for (const row of (rest.length ? [...rows, rest] : rows) as Region[][]) {
    let x = 0;
    let tall = 0;
    for (const name of row) {
      const area = regions[name] as Area;
      placed[name] = { x, y };
      x += area.w + GAP;
      tall = Math.max(tall, area.h);
    }
    y += tall + GAP;
  }
  // The camera then fits the new arrangement, so the person sees where the agent put each drawing.
  arrangeDrawings(placed);
  return undefined;
}

let sent = '';
// The server treats the next page report as the reply. Suppress intermediate
// React commits while a command is updating the selection and layout.
let applying = 0;

/** Posts to the server as this page, once the event stream gave it an id. */
function postAs(body: Record<string, unknown>): Promise<Response> | null {
  const page = getState().page;
  if (page === null) return null;
  const payload = JSON.stringify({ page, ...body });
  return fetch('/api/views', {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: payload,
    keepalive: payload.length < 60_000,
  });
}

/** Posts the views when they changed, or always when an agent command just ran. */
function post(body: Record<string, unknown>, always = false): void {
  const text = `${getState().page} ${JSON.stringify(body)}`;
  if (text === sent && !always) return;
  const posted = postAs(body);
  if (!posted) return;
  sent = text;
  void posted.catch(() => {
    sent = '';
  });
}

/** Reports the views of the page as it is now. The page calls it after each change, and after it gets a new id. */
export function reportViews(s: AppState): void {
  if (!applying) post(report(s));
}

let lastUse = 0;

/** Tells the server that the person used this page, so an agent's commands come here. At most once a second. */
export function reportUse(): void {
  const now = performance.now();
  if (now - lastUse < 1000) return;
  lastUse = now;
  void postAs({ used: true })?.catch(() => {
    lastUse = 0;
  });
}

/** Runs a command from the event stream, then reports the views with the page's reason if it refused. */
export async function onViewCommand(data: string): Promise<void> {
  applying++;
  let refused: string | undefined;
  try {
    refused = await apply(JSON.parse(data));
  } catch (error) {
    refused = `Invalid view command: ${(error as Error).message}`;
  }
  // The canvas places a new drawing when it renders, so render now: the report then has the place of each drawing.
  try {
    flushSync(() => {});
  } finally {
    applying--;
  }
  const body = report(getState());
  if (refused) body.refused = refused;
  post(body, true);
}
