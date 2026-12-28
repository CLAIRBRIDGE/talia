// The data behind the state grid, kept per path and per set of axes so that the same input gives the same object.
import { type Axes, autoAxes, buildGrid, type Grid, type GridData } from '../grid';
import type { PathStep } from './path';
import type { AppState } from './state';

const autoOfData = new WeakMap<GridData, Axes | null>();
const pathData = new WeakMap<PathStep[], GridData>();
const keyOfPath = new WeakMap<PathStep[], string>();
const gridCache = new WeakMap<GridData, Map<string, Grid>>();

export function dataOfPath(path: PathStep[]): GridData {
  let data = pathData.get(path);
  if (!data) {
    const states = path.map((item, index) => ({ id: String(index), flat: item.flat, initial: index === 0 }));
    data = {
      states,
      edges: path.slice(1).map((item, index) => ({
        from: String(index),
        to: String(index + 1),
        action: item.action,
      })),
      byId: new Map(states.map((item) => [item.id, item])),
    };
    pathData.set(path, data);
  }
  return data;
}

/** The axes the page picks for this data, the same object each time. */
export function autoOf(data: GridData): Axes | null {
  if (!autoOfData.has(data)) autoOfData.set(data, autoAxes(data));
  return autoOfData.get(data) ?? null;
}

/** Names the path on show: `walk` during a walk, else its step labels. */
export function traceKey(s: Pick<AppState, 'walk'>, path: PathStep[]): string {
  if (s.walk) return 'walk';
  let key = keyOfPath.get(path);
  if (key === undefined) {
    key = path.map((item) => item.label).join('>');
    keyOfPath.set(path, key);
  }
  return key;
}

export function gridOf(data: GridData, { x, y }: Axes, enumOrders?: Record<string, string[]>): Grid {
  let grids = gridCache.get(data);
  if (!grids) {
    grids = new Map();
    gridCache.set(data, grids);
  }
  const key = JSON.stringify([
    x,
    y,
    enumOrders?.[x.split('[')[0] as string] ?? null,
    enumOrders?.[y.split('[')[0] as string] ?? null,
  ]);
  let grid = grids.get(key);
  if (!grid) {
    grid = buildGrid(data, x, y, enumOrders);
    grids.set(key, grid);
  }
  return grid;
}
