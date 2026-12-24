// The views and drawings on the canvas, and what a click on the canvas selects.
import type { Region } from '../camera';
import { machineGroups, machineKind, machineNodeFromValue } from '../diagram';
import { formatValue } from '../format';
import { type Axes, base } from '../grid';
import type { Transition, Value } from '../types';
import { nextTransition } from '../walk';
import { currentFacets, freshAxes } from './grids';
import { type Anchor, type AppState, getState, type Selection, type View } from './state';
import { takeTransition } from './stepping';
import { update } from './update';

export function setFlow(flow: AppState['flow']): void {
  update({ flow });
}

export function setOutput(output: boolean): void {
  update({ output });
}

export function setIsolate(isolate: boolean): void {
  update({ isolate });
}

/** The id of the one view of this kind, or 0 when it is not on the canvas. Grids, refinements, and machines can be added individually. */
export function viewId(
  s: Pick<AppState, 'views'>,
  kind: Exclude<View['kind'], 'grid' | 'refinement' | 'machine'>,
): number {
  return s.views.findIndex((view) => view.kind === kind) + 1;
}

/** The id of the refinement sheet for `instance`, or 0 when it is not on the canvas. */
export function refinementViewId(s: Pick<AppState, 'views'>, instance: string): number {
  return s.views.findIndex((view) => view.kind === 'refinement' && view.instance === instance) + 1;
}

/** The id of an added overflow machine view for `state`, or 0 when it is not added. */
export function machineViewId(s: Pick<AppState, 'views'>, state: string): number {
  return s.views.findIndex((view) => view.kind === 'machine' && view.state === state) + 1;
}

/** The id of the sequence chart, or 0 when it is not on the canvas. */
export function sequenceView(s: Pick<AppState, 'views'>): number {
  return viewId(s, 'sequence');
}

/** Adds a view. A grid takes `axes` (or the first unused pair); a refinement takes its `instance`; a machine takes its `state`. */
export function addView(kind: View['kind'], option?: Axes | string): void {
  const s = getState();
  if (kind === 'refinement') {
    const instance =
      typeof option === 'string' ? option : s.refines.find((c) => !refinementViewId(s, c.instance))?.instance;
    if (instance && !refinementViewId(s, instance)) {
      update({ views: [...s.views, { kind: 'refinement', instance }] });
    }
    return;
  }
  if (kind === 'machine') {
    const { menu, closed } = machineGroups(s.model, s.hiddenMachines);
    const state = typeof option === 'string' ? option : menu.find((m) => !machineViewId(s, m.state))?.state;
    if (!state || !menu.some((m) => m.state === state) || machineViewId(s, state)) return;
    if (closed.some((m) => m.state === state)) {
      update({ hiddenMachines: s.hiddenMachines.filter((item) => item !== state) });
    } else {
      update({ views: [...s.views, { kind: 'machine', state }] });
    }
    return;
  }
  if (kind !== 'grid') {
    if (!viewId(s, kind)) {
      update({
        views: [...s.views, { kind }],
        ...(kind === 'decision' ? { decisionDismissed: false } : {}),
        ...(kind === 'graph' ? { graphDismissed: false } : {}),
      });
    }
    return;
  }
  const chosen = (typeof option === 'object' ? option : undefined) ?? freshAxes(s);
  if (chosen) update({ views: [...s.views, { kind, axes: chosen }] });
}

export function hideMachine(state: string): void {
  const s = getState();
  if (s.hiddenMachines.includes(state)) return;
  update({ hiddenMachines: [...s.hiddenMachines, state], selection: null });
}

export function removeView(id: number): void {
  const s = getState();
  const kind = s.views[id - 1]?.kind;
  const remaining = s.views.filter((_, i) => i !== id - 1);
  const placed = { ...s.placed };
  if (kind && kind !== 'grid' && kind !== 'machine') {
    if (kind !== 'refinement' || !remaining.some((v) => v.kind === 'refinement')) {
      delete placed[kind];
    }
  }
  update({
    views: remaining,
    ...((kind === 'overview' || kind === 'decision') &&
    !remaining.some((v) => v.kind === 'overview' || v.kind === 'decision') &&
    machineGroups(s.model).auto.every((m) => s.hiddenMachines.includes(m.state))
      ? { hiddenMachines: [] }
      : {}),
    placed,
    selection: null,
    ...(kind === 'decision' ? { decisionDismissed: true } : {}),
    ...(kind === 'graph' ? { graphDismissed: true } : {}),
  });
}

/** Keeps every drawing where it is now, with `moved` at its new place. The canvas then stops arranging by itself. */
export function placeDrawing(
  now: Partial<Record<Region, { x: number; y: number }>>,
  region: Region,
  at: { x: number; y: number },
): void {
  const placed: AppState['placed'] = {};
  for (const [name, area] of Object.entries(now) as [Region, { x: number; y: number }][]) {
    placed[name] = { x: area.x, y: area.y };
  }
  placed[region] = { x: Math.round(at.x), y: Math.round(at.y) };
  update({ placed, moved: region });
}

/** Places every drawing where an agent's rows put them. No drawing was moved last, so none pushes another. */
export function arrangeDrawings(placed: AppState['placed']): void {
  update({ placed, moved: null });
}

export function togglePanel(): void {
  update({ panel: !getState().panel });
}

export function toggleOverviewMap(): void {
  update({
    views: getState().views.map((v) => (v.kind === 'overview' ? { ...v, full: !v.full } : v)),
  });
}

/** Lets the canvas arrange every drawing again. */
export function tidyDrawings(): void {
  update({ placed: {}, moved: null });
}

export function setFacet(facet: number, axes: Axes): void {
  update({
    views: getState().views.map((view, i) =>
      i === facet - 1 && view.kind === 'grid' ? { kind: 'grid', axes } : view,
    ),
    selection: null,
  });
}

export function setAllArrows(allArrows: boolean): void {
  update({ allArrows });
}

export function select(selection: Selection | null, at?: Element): void {
  update({ selection, anchor: at ? at.getBoundingClientRect() : null });
}

export function anchorAt(anchor: Anchor): void {
  update({ anchor });
}

/** Opens map values by key while keeping structured leaf `Value` objects intact (records, booleans, strings). */
function flattenValues(value: Value, path: string, out: Record<string, Value>): void {
  if (value && typeof value === 'object' && 'map' in value) {
    for (const item of value.map) flattenValues(item.value, `${path}[${formatValue(item.key)}]`, out);
  } else {
    out[path] = value;
  }
}

/** The transitions that move the arrow's diagram along the arrow, given as `diagram|from>to`. An end that is not a
    named state of the diagram, such as `any` or a computed value, matches any value. A loop changes nothing there, so
    every transition of the action fits it. */
export function alongArrow(options: Transition[], arrow: string): Transition[] {
  const cut = arrow.indexOf('|');
  const diagram = arrow.slice(0, cut);
  const [from, to] = arrow.slice(cut + 1).split('>');
  if (from === to) return options;
  const machine = getState().model?.machines.find((item) => item.state === diagram);
  const kind = machine ? machineKind(machine) : 'enum';
  const nodes = new Set(machine?.nodes.filter((node) => node.kind !== 'any').map((node) => node.name));
  const fits = (end: string | undefined, value: Value | undefined) =>
    !end || !nodes.has(end) || (value !== undefined && machineNodeFromValue(value, kind, nodes) === end);
  return options.filter((item) =>
    item.changes.some((change) => {
      const after: Record<string, Value> = {};
      const before: Record<string, Value> = {};
      flattenValues(change.after, change.path, after);
      if (change.before !== undefined) flattenValues(change.before, change.path, before);
      return Object.entries(after).some(
        ([path, value]) =>
          base(path) === diagram &&
          (before[path] === undefined || formatValue(before[path]) !== formatValue(value)) &&
          fits(to, value) &&
          (change.before === undefined || fits(from, before[path])),
      );
    }),
  );
}

/** A click on the canvas: `kind:rest`. An action that can happen now is taken while walking by hand. A click on one
    arrow takes only a transition along that arrow. */
export function selectFromKey(key: string, at?: Element): void {
  const [kind, ...rest] = key.split(':');
  if (kind === 'action') {
    const name = rest.join(':');
    const arrow = at?.getAttribute('data-arrow');
    const walk = getState().walk;
    if (walk) {
      const named = walk.transitions.filter((item) => item.action === name);
      const options = arrow ? alongArrow(named, arrow) : named;
      if (options.length) {
        void takeTransition(nextTransition(walk, options) ?? (options[0] as Transition));
        return;
      }
    }
    select(arrow ? { kind: 'action', name, arrow } : { kind: 'action', name }, at);
    return;
  }
  if (kind === 'node') {
    select({ kind: 'node', diagram: rest[0] as string, name: rest.slice(1).join(':') }, at);
    return;
  }
  if (kind === 'cell') {
    const facet = Number(rest[0]);
    const grid = currentFacets(getState()).find((item) => item.facet === facet)?.grid;
    const cell = grid?.cells.find((item) => item.key === rest.slice(1).join(':'));
    if (!grid || !cell) return;
    select(
      {
        kind: 'cell',
        facet,
        key: cell.key,
        values: { [grid.y]: grid.rows[cell.row] as string, [grid.x]: grid.cols[cell.col] as string },
      },
      at,
    );
  }
}
