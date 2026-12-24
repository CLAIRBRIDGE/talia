import type { Area, Box, Region } from './camera';

export const GAP = 64;

export type Regions = Partial<Record<Region, Area>>;
export type Point = { x: number; y: number };

/** Rows of drawings from left to right, each at the top left of its place. A row ends before it passes `limit`. */
export function shelves(items: [Region, Box][], limit: number, at: Point): { box: Area; regions: Regions } {
  const regions: Regions = {};
  let x = 0;
  let y = 0;
  let row = 0;
  let w = 0;
  for (const [name, box] of items) {
    if (x > 0 && x + box.w > limit) {
      y += row + GAP;
      x = 0;
      row = 0;
    }
    regions[name] = { x: at.x + x, y: at.y + y, ...box };
    w = Math.max(w, x + box.w);
    x += box.w + GAP;
    row = Math.max(row, box.h);
  }
  return { box: { x: at.x, y: at.y, w, h: y + row }, regions };
}

export const union = (a: Area | null, b: Area): Area => {
  if (!a) return b;
  const x = Math.min(a.x, b.x);
  const y = Math.min(a.y, b.y);
  return {
    x,
    y,
    w: Math.max(a.x + a.w, b.x + b.w) - x,
    h: Math.max(a.y + a.h, b.y + b.h) - y,
  };
};

export const covers = (a: Area, b: Area) =>
  a.x < b.x + b.w && b.x < a.x + a.w && a.y < b.y + b.h && b.y < a.y + a.h;

/** Moves each drawing that covers another out of the way, to the right or down, whichever is the shorter move. The
    drawing placed last keeps its place; after it, the drawings nearer the top left keep theirs. */
export function settle(regions: Regions, first: Region | null): Regions {
  const names = (Object.keys(regions) as Region[]).filter((name) => name !== first);
  names.sort((a, b) => {
    const p = regions[a] as Area;
    const q = regions[b] as Area;
    return p.y - q.y || p.x - q.x;
  });
  if (first && regions[first]) names.unshift(first);
  const out: Regions = {};
  const kept: Area[] = [];
  for (const name of names) {
    const area = { ...(regions[name] as Area) };
    // Each move goes right or down only, so this ends; the bound only guards against a mistake.
    for (let tries = 0; tries < 100; tries++) {
      const hit = kept.find((other) => covers(other, area));
      if (!hit) break;
      const right = hit.x + hit.w + GAP - area.x;
      const down = hit.y + hit.h + GAP - area.y;
      if (right <= down) area.x += right;
      else area.y += down;
    }
    out[name] = area;
    kept.push(area);
  }
  return out;
}

export type ArrangeOptions = {
  /** Stack every free drawing in a single vertical column (used at phone width so dragging down reaches every view). */
  singleColumn?: boolean;
  /** Maximum row width in canvas units before wrapping the next drawing onto a new row (keeps wide views out from under side panes). */
  maxRowW?: number;
};

/** Places the drawings. One placed by hand stays where it was put. The others go in rows, in the order they were
    added, beside or below the placed ones: whichever row width and side draws everything largest in the room. */
export function arrange(
  drawings: [Region, Box | null][],
  room: Box,
  placed: Partial<Record<Region, Point>>,
  moved: Region | null,
  options?: ArrangeOptions,
): { box: Area | null; regions: Regions } {
  // A trace can introduce a state grid. Keep the pair it explains in place.
  const active = drawings.filter((entry): entry is [Region, Box] => Boolean(entry[1]));
  if (
    !Object.keys(placed).length &&
    active.length === 3 &&
    active[0][0] === 'decision' &&
    active[1][0] === 'overview' &&
    active[2][0] === 'states'
  ) {
    const pair = rowsAround(active.slice(0, 2), room, placed, options);
    if (pair.box) {
      const grid = { ...active[2][1], x: 0, y: pair.box.h + GAP };
      return { box: union(pair.box, grid), regions: { ...pair.regions, states: grid } };
    }
  }
  const rows = rowsAround(drawings, room, placed, options);
  if (!Object.keys(placed).length) return rows;
  // Placed by hand: nothing is arranged again, but a drawing that covers another pushes it away.
  const regions = settle(rows.regions, moved);
  const box = Object.values(regions).reduce<Area | null>((all, area) => union(all, area as Area), null);
  return { box, regions };
}

export function rowsAround(
  drawings: [Region, Box | null][],
  room: Box,
  placed: Partial<Record<Region, Point>>,
  options?: ArrangeOptions,
): { box: Area | null; regions: Regions } {
  const scale = (box: Box) => Math.min(1.3, room.w / box.w, room.h / box.h);
  const fixed: Regions = {};
  let held: Area | null = null;
  const free: [Region, Box][] = [];
  for (const [name, box] of drawings) {
    if (!box) continue;
    const at = placed[name];
    if (at) {
      fixed[name] = { ...at, ...box };
      held = union(held, fixed[name] as Area);
    } else free.push([name, box]);
  }
  if (!free.length) return { box: held, regions: fixed };
  if (options?.singleColumn) {
    const start: Point = held ? { x: held.x, y: held.y + held.h + GAP } : { x: 0, y: 0 };
    const col = shelves(free, 0, start);
    return { box: union(held, col.box), regions: { ...fixed, ...col.regions } };
  }
  // Each row width worth trying ends right after one of the drawings (capped at maxRowW when provided so a second view
  // never overflows the free canvas width under open side panes).
  const rawLimits = free.map(
    (_, i) => free.slice(0, i + 1).reduce((sum, [, box]) => sum + box.w, 0) + i * GAP,
  );
  const maxRowW = options?.maxRowW;
  const limits =
    maxRowW != null ? [...new Set([0, maxRowW, ...rawLimits.filter((l) => l <= maxRowW)])] : rawLimits;
  const starts: Point[] = held
    ? [
        { x: held.x + held.w + GAP, y: held.y },
        { x: held.x, y: held.y + held.h + GAP },
      ]
    : [{ x: 0, y: 0 }];
  let best: { box: Area; regions: Regions } | null = null;
  for (const start of starts) {
    for (const limit of limits) {
      const rows = shelves(free, limit, start);
      const box = union(held, rows.box);
      if (!best || scale(box) > scale(best.box)) best = { box, regions: { ...fixed, ...rows.regions } };
    }
  }
  return best ?? { box: held, regions: fixed };
}

/** Machine titles and diagrams share a cell. Keep the original flow for pairs, then use
    compact rows with independent widths so one wide diagram doesn't widen every column. */
export function machineGrid(cells: Box[], down: boolean) {
  const columns = cells.length < 3 ? (down ? 2 : 1) : Math.ceil(Math.sqrt(cells.length));
  const positions: Point[] = [];
  let w = 0;
  let h = 0;
  for (let i = 0; i < cells.length; i += columns) {
    const row = cells.slice(i, i + columns);
    let x = 0;
    if (i) h += 36;
    for (const cell of row) {
      positions.push({ x, y: h });
      w = Math.max(w, x + cell.w);
      x += cell.w + GAP;
    }
    h += Math.max(...row.map((cell) => cell.h));
  }
  return { positions, w, h };
}
