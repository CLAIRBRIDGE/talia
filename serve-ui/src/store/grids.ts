// The grids of the state graph on show, and which pair of axes each one has.
import {
  type Axes,
  candidates,
  enumOrdersOf,
  fromGraph,
  type Grid,
  type GridData,
  type RankedAxes,
  rankAxes,
} from '../grid';
import type { Report } from '../types';
import { autoOf, dataOfPath, gridOf, traceKey } from './gridData';
import { currentPath } from './path';
import { currentReport } from './reports';
import { gridKey, servedOf } from './served';
import { type FacetFields, type GridFields, getState, type Served } from './state';
import { update } from './update';

export type GridSource = {
  /** The states, when the page holds them. Null for a graph that the server keeps: it sends the grids. */
  data: GridData | null;
  /** The values that can be an axis. */
  candidates: string[];
  axes: Axes | null;
  traceOnly: boolean;
  /** The server has not sent the axes or the main grid yet. */
  loading: boolean;
  /** The server could not send the main grid. */
  failed: boolean;
  setAxes: (axes: Axes) => void;
  /** The grid of a pair of axes, or null while the server has not sent it. */
  grid: (axes: Axes) => Grid | null;
  ranked: () => { pairs: RankedAxes[]; sampled: boolean };
};

const graphData = new WeakMap<Report, GridData>();
const NO_CANDIDATES: string[] = [];
const NO_RANKING = { pairs: [], sampled: false };

/** The source of a graph the page holds: a run's graph, or a small graph of the path on show. */
function pageSource(
  data: GridData,
  axes: Axes | null,
  traceOnly: boolean,
  setAxes: (axes: Axes) => void,
  enumOrders: Record<string, string[]>,
): GridSource {
  return {
    data,
    candidates: candidates(data),
    axes,
    traceOnly,
    loading: false,
    failed: false,
    setAxes,
    grid: (at) => gridOf(data, at, enumOrders),
    ranked: () => rankAxes(data),
  };
}

/** The source of a graph the server keeps: what it sent so far. */
function servedSource(s: GridFields, id: string, served: Served | undefined): GridSource {
  const sent = served?.choice;
  const choice = typeof sent === 'object' ? sent : null;
  const axes = choice ? (s.reportAxes[id] ?? choice.auto) : null;
  const main = axes ? served?.grids[gridKey(axes)] : undefined;
  return {
    data: null,
    candidates: choice?.candidates ?? NO_CANDIDATES,
    axes,
    traceOnly: false,
    loading: !choice || (axes !== null && (main === undefined || main === 'loading')),
    failed: main === 'failed',
    setAxes: (next) => update({ reportAxes: { ...getState().reportAxes, [id]: next } }),
    grid: (at) => {
      const grid = served?.grids[gridKey(at)];
      return typeof grid === 'object' ? grid : null;
    },
    ranked: () => choice?.ranked ?? NO_RANKING,
  };
}

/** A run's graph if the page or the server has one, and otherwise a small graph of the path on show. */
export function gridSource(s: GridFields): GridSource | null {
  const enumOrders = enumOrdersOf(getState().model);
  const report = currentReport(s);
  if (report?.graph) {
    let data = graphData.get(report);
    if (!data) {
      data = fromGraph(report.graph);
      graphData.set(report, data);
    }
    const id = String(s.reportId);
    return pageSource(
      data,
      s.reportAxes[id] ?? autoOf(data),
      false,
      (axes) => {
        // A preview replaced since then has axes of its own.
        if (id === 'preview' && getState().preview !== report) return;
        update({ reportAxes: { ...getState().reportAxes, [id]: axes } });
      },
      enumOrders,
    );
  }
  const on = servedOf(s);
  if (on) return servedSource(s, on.id, on.served);
  const path = currentPath(s);
  if (!path.length) return null;
  const data = dataOfPath(path);
  const key = traceKey(s, path);
  return pageSource(
    data,
    s.traceAxes?.key === key ? s.traceAxes.axes : autoOf(data),
    true,
    (axes) => update({ traceAxes: { key, axes } }),
    enumOrders,
  );
}

export function currentGrid(s: GridFields): Grid | null {
  const source = gridSource(s);
  return source?.axes ? source.grid(source.axes) : null;
}

/** The axes of each added grid that this data has, by its facet. */
function addedAxes(s: FacetFields, source: GridSource): { facet: number; axes: Axes }[] {
  const usable = source.candidates;
  return s.views.flatMap((view, i) =>
    view.kind === 'grid' && usable.includes(view.axes.x) && usable.includes(view.axes.y)
      ? [{ facet: i + 1, axes: view.axes }]
      : [],
  );
}

/** Every grid on show: 0 is the main one. An added one whose axes this data does not have is left out, and so is one
    the server has not sent yet. */
export function currentFacets(s: FacetFields): { facet: number; grid: Grid }[] {
  const source = gridSource(s);
  const main = source?.axes ? source.grid(source.axes) : null;
  if (!source || !main) return [];
  const added = addedAxes(s, source).flatMap(({ facet, axes }) => {
    const grid = source.grid(axes);
    return grid ? [{ facet, grid }] : [];
  });
  return [{ facet: 0, grid: main }, ...added];
}

/** The first pair of axes not on show, in source order. */
export function freshAxes(s: FacetFields): Axes | null {
  const source = gridSource(s);
  if (!source?.axes) return null;
  const shown = [source.axes, ...addedAxes(s, source).map(({ axes }) => axes)];
  const same = (a: string, b: string) =>
    shown.some((axes) => (axes.x === a && axes.y === b) || (axes.x === b && axes.y === a));
  const paths = source.candidates;
  const pairs = paths.flatMap((y, i) => paths.slice(i + 1).map((x) => ({ x, y })));
  return pairs.find((pair) => !same(pair.x, pair.y)) ?? null;
}

export function canAddFacet(s: FacetFields): boolean {
  return freshAxes(s) !== null;
}
