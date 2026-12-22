// The grids that the server makes for a report whose graph it keeps. The page asks `POST /api/grid` for what is on show
// and keeps each answer in the state, so the selectors that draw a grid stay synchronous.
import type { Axes, Cell, Flat, Grid, Link } from '../grid';
import type { Report } from '../types';
import { currentReport } from './reports';
import {
  type AppState,
  type CellStates,
  type GridFields,
  getState,
  type Served,
  type ServedChoice,
} from './state';
import { update } from './update';

/** A grid as the server sends it: a cell has no state ids, and a link names its cells by their index. */
export type SentGrid = Omit<Grid, 'cells' | 'links' | 'cellOf'> & {
  cells: Omit<Cell, 'ids'>[];
  links: (Omit<Link, 'key' | 'from' | 'to'> & { from: number; to: number })[];
};

type Answer = Partial<ServedChoice> & { grid?: SentGrid; cell_states?: Flat[]; cell_total?: number };

/** A cell to ask for: by the text of its value on each axis, null where its states have none. */
type WantedCell = { key: string; axes: Axes; at: { x: string | null; y: string | null } };

const NO_RANKING: ServedChoice['ranked'] = { pairs: [], sampled: false };

export const gridKey = ({ x, y }: Axes): string => JSON.stringify([x, y]);

/** The page's grid from what the server sent. A cell lists no state ids: the server sends the states of a cell when it
    is selected. */
export function fromSent(sent: SentGrid): Grid {
  const cells: Cell[] = sent.cells.map((cell) => ({ ...cell, ids: [] }));
  const links = sent.links.map((link) => {
    const from = cells[link.from] as Cell;
    const to = cells[link.to] as Cell;
    return { ...link, key: `${from.key}>${to.key}`, from, to };
  });
  const { x, y } = sent;
  return { ...sent, cells, links, cellOf: (flat: Flat) => `${flat[y]}|${flat[x]}` };
}

/** The report on show when the server keeps its graph, and what the server sent for it so far. Null for any other
    report, and once the server could not send its axes: the page then draws the path on show. */
export function servedOf(s: GridFields): { id: string; report: Report; served: Served | undefined } | null {
  const report = currentReport(s);
  if (typeof s.reportId !== 'number' || !report?.graph_kept || report.graph) return null;
  const id = String(s.reportId);
  const served = s.served[id];
  return served?.choice === 'failed' ? null : { id, report, served };
}

/** The axes of every grid on show: the main one, then each added one whose axes the graph has. */
function wantedAxes(s: AppState, id: string, choice: ServedChoice): Axes[] {
  const main = s.reportAxes[id] ?? choice.auto;
  if (!main) return [];
  const usable = ({ x, y }: Axes) => choice.candidates.includes(x) && choice.candidates.includes(y);
  const added = s.views.flatMap((view) => (view.kind === 'grid' && usable(view.axes) ? [view.axes] : []));
  return [...new Map([main, ...added].map((axes) => [gridKey(axes), axes])).values()];
}

/** The selected cell, once its grid is here. */
function wantedCell(s: AppState, id: string, served: Served): WantedCell | null {
  const sel = s.selection;
  const choice = served.choice;
  if (sel?.kind !== 'cell' || typeof choice !== 'object') return null;
  const view = s.views[sel.facet - 1];
  const axes = sel.facet === 0 ? (s.reportAxes[id] ?? choice.auto) : view?.kind === 'grid' ? view.axes : null;
  const grid = axes ? served.grids[gridKey(axes)] : undefined;
  if (!axes || typeof grid !== 'object') return null;
  const cell = grid.cells.find((item) => item.key === sel.key);
  if (!cell) return null;
  return {
    key: JSON.stringify([id, axes.x, axes.y, cell.key]),
    axes,
    at: { x: grid.cols[cell.col] ?? null, y: grid.rows[cell.row] ?? null },
  };
}

/** The states of the selected cell as the server sent them. Null when the page holds the states of the grid, or while
    the server has not been asked. */
export function selectedCellStates(s: AppState): CellStates['states'] | null {
  const on = servedOf(s);
  const cell = on?.served ? wantedCell(s, on.id, on.served) : null;
  return cell && s.cellStates?.key === cell.key ? s.cellStates.states : null;
}

/** Asks the server for what the report on show needs and does not have: its axes, the grid of each pair of axes on
    show, and the states of the selected cell. Each request is marked in the state, so it is asked once. */
export function fetchServed(s: AppState): void {
  const on = servedOf(s);
  if (on && !on.served) {
    const asked: Served = { choice: 'loading', grids: {} };
    update({ served: { ...s.served, [on.id]: asked } });
    void loadChoice(on.id, on.report);
    return;
  }
  const served = on?.served;
  if (!on || !served) {
    if (s.cellStates) update({ cellStates: null });
    return;
  }
  const choice = served.choice;
  const missing =
    typeof choice === 'object'
      ? wantedAxes(s, on.id, choice).filter((axes) => served.grids[gridKey(axes)] === undefined)
      : [];
  if (missing.length) {
    const grids = { ...served.grids };
    for (const axes of missing) grids[gridKey(axes)] = 'loading';
    update({ served: { ...s.served, [on.id]: { ...served, grids } } });
    for (const axes of missing) void loadGrid(on.id, on.report, axes);
    return;
  }
  const cell = wantedCell(s, on.id, served);
  if (cell && s.cellStates?.key !== cell.key) {
    update({ cellStates: { key: cell.key, states: 'loading', total: 0 } });
    void loadCell(cell, on.report);
  } else if (!cell && s.cellStates) {
    update({ cellStates: null });
  }
}

/** One request to `POST /api/grid` for the result of `report`. Null when the server has no answer. */
async function askGrid(
  report: Report,
  more: { axes?: Axes; cell?: WantedCell['at'] },
): Promise<Answer | null> {
  try {
    const response = await fetch('/api/grid', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({
        scenario: report.selection?.scenario ?? [],
        property: report.selection?.property ?? [],
        file: Boolean(report.report_file),
        // The run whose graph the server keeps: a grid of an older run is refused, never taken from a newer one.
        ...(report.run != null ? { run: report.run } : {}),
        ...more,
      }),
    });
    return response.ok ? ((await response.json()) as Answer) : null;
  } catch {
    // The caller marks what failed.
    return null;
  }
}

/** Takes the axes of a report. An answer for a report no longer on show is dropped, and asked again once it is. */
async function loadChoice(id: string, report: Report): Promise<void> {
  const answer = await askGrid(report, {});
  const s = getState();
  const served = s.served[id];
  if (served?.choice !== 'loading') return;
  if (String(s.reportId) !== id) {
    const { [id]: _, ...rest } = s.served;
    update({ served: rest });
    return;
  }
  const choice: ServedChoice | 'failed' =
    answer && Array.isArray(answer.candidates)
      ? {
          candidates: answer.candidates,
          ranked: answer.ranked ?? NO_RANKING,
          auto: answer.auto ?? null,
          states: answer.states ?? 0,
        }
      : 'failed';
  update({ served: { ...s.served, [id]: { ...served, choice } } });
}

/** Takes the grid of a pair of axes. An answer for a report or axes no longer on show is dropped. */
async function loadGrid(id: string, report: Report, axes: Axes): Promise<void> {
  const answer = await askGrid(report, { axes });
  const s = getState();
  const served = s.served[id];
  const key = gridKey(axes);
  if (!served || served.grids[key] !== 'loading') return;
  const choice = served.choice;
  const shown =
    String(s.reportId) === id &&
    typeof choice === 'object' &&
    wantedAxes(s, id, choice).some((item) => gridKey(item) === key);
  const { [key]: _, ...rest } = served.grids;
  const grids: Served['grids'] = shown
    ? { ...rest, [key]: answer?.grid ? fromSent(answer.grid) : 'failed' }
    : rest;
  update({ served: { ...s.served, [id]: { ...served, grids } } });
}

/** Takes the states of a cell. An answer for a cell no longer selected is dropped. */
async function loadCell(cell: WantedCell, report: Report): Promise<void> {
  const answer = await askGrid(report, { axes: cell.axes, cell: cell.at });
  const s = getState();
  if (s.cellStates?.key !== cell.key || s.cellStates.states !== 'loading') return;
  const states = answer?.cell_states;
  update({
    cellStates: Array.isArray(states)
      ? { key: cell.key, states, total: answer?.cell_total ?? states.length }
      : { key: cell.key, states: 'failed', total: 0 },
  });
}
