import { describe, expect, test } from 'bun:test';
import { arrange, covers, GAP, machineGrid, type Regions, rowsAround, settle, shelves } from './arrange';
import type { Area, Box, Region } from './camera';

const room: Box = { w: 1000, h: 800 };
const names: Region[] = ['machines', 'states', 'sequence', 'timeline', 'matrix'];

function overlapping(regions: Regions): [string, string][] {
  const keys = Object.keys(regions) as Region[];
  const found: [string, string][] = [];
  keys.forEach((a, i) => {
    for (const b of keys.slice(i + 1)) {
      if (covers(regions[a] as Area, regions[b] as Area)) found.push([a, b]);
    }
  });
  return found;
}

describe('shelves', () => {
  test('one drawing sits at the start point', () => {
    const out = shelves([['states', { w: 200, h: 100 }]], 1000, {
      x: 10,
      y: 20,
    });
    expect(out.regions.states).toEqual({ x: 10, y: 20, w: 200, h: 100 });
    expect(out.box).toEqual({ x: 10, y: 20, w: 200, h: 100 });
  });

  test('drawings go left to right with a gap while they fit', () => {
    const out = shelves(
      [
        ['states', { w: 200, h: 100 }],
        ['machines', { w: 300, h: 150 }],
      ],
      1000,
      { x: 0, y: 0 },
    );
    expect(out.regions.machines).toEqual({
      x: 200 + GAP,
      y: 0,
      w: 300,
      h: 150,
    });
    expect(out.box).toEqual({ x: 0, y: 0, w: 200 + GAP + 300, h: 150 });
  });

  test('a drawing that passes the limit starts a new row below the tallest of the row', () => {
    const out = shelves(
      [
        ['states', { w: 200, h: 100 }],
        ['machines', { w: 200, h: 150 }],
        ['sequence', { w: 200, h: 50 }],
      ],
      500,
      { x: 5, y: 7 },
    );
    expect(out.regions.states).toEqual({ x: 5, y: 7, w: 200, h: 100 });
    expect(out.regions.machines).toEqual({
      x: 5 + 200 + GAP,
      y: 7,
      w: 200,
      h: 150,
    });
    expect(out.regions.sequence).toEqual({
      x: 5,
      y: 7 + 150 + GAP,
      w: 200,
      h: 50,
    });
    expect(out.box).toEqual({
      x: 5,
      y: 7,
      w: 200 + GAP + 200,
      h: 150 + GAP + 50,
    });
  });

  test('the first drawing stays on the first row even when it is wider than the limit', () => {
    const out = shelves([['states', { w: 900, h: 100 }]], 100, { x: 0, y: 0 });
    expect(out.regions.states).toEqual({ x: 0, y: 0, w: 900, h: 100 });
  });

  test('no drawings give an empty box', () => {
    const out = shelves([], 100, { x: 3, y: 4 });
    expect(out.regions).toEqual({});
    expect(out.box).toEqual({ x: 3, y: 4, w: 0, h: 0 });
  });
});

describe('covers', () => {
  const a: Area = { x: 0, y: 0, w: 100, h: 100 };
  test('areas that share an inside overlap', () => {
    expect(covers(a, { x: 50, y: 50, w: 100, h: 100 })).toBe(true);
  });
  test('areas that only touch do not overlap', () => {
    expect(covers(a, { x: 100, y: 0, w: 50, h: 50 })).toBe(false);
    expect(covers(a, { x: 0, y: 100, w: 50, h: 50 })).toBe(false);
  });
});

describe('rowsAround', () => {
  test('one drawing is placed at the origin', () => {
    const out = rowsAround([['states', { w: 300, h: 200 }]], room, {});
    expect(out.regions).toEqual({ states: { x: 0, y: 0, w: 300, h: 200 } });
    expect(out.box).toEqual({ x: 0, y: 0, w: 300, h: 200 });
  });

  test('several drawings wrap into rows when one row would not fit the room', () => {
    const box: Box = { w: 400, h: 300 };
    const out = rowsAround(
      [
        ['machines', box],
        ['states', box],
        ['sequence', box],
        ['timeline', box],
      ],
      room,
      {},
    );
    expect(Object.keys(out.regions)).toHaveLength(4);
    expect(overlapping(out.regions)).toEqual([]);
    const rowsUsed = new Set(Object.values(out.regions).map((area) => (area as Area).y));
    expect(rowsUsed.size).toBeGreaterThan(1);
    const box0 = out.box as Area;
    // Two rows of two draw larger in this room than one row of four or a column of four.
    expect(box0.w).toBe(400 + GAP + 400);
    expect(box0.h).toBe(300 + GAP + 300);
  });

  test('the drawings keep the order they were added in', () => {
    const box: Box = { w: 100, h: 100 };
    const out = rowsAround(
      [
        ['matrix', box],
        ['states', box],
        ['machines', box],
      ],
      { w: 1000, h: 100 },
      {},
    );
    const matrix = out.regions.matrix as Area;
    const states = out.regions.states as Area;
    const machines = out.regions.machines as Area;
    expect(matrix.x).toBeLessThan(states.x);
    expect(states.x).toBeLessThan(machines.x);
  });

  test('a null box is left out', () => {
    const out = rowsAround(
      [
        ['states', { w: 100, h: 100 }],
        ['machines', null],
      ],
      room,
      {},
    );
    expect(Object.keys(out.regions)).toEqual(['states']);
  });

  test('all null boxes give no box', () => {
    const out = rowsAround([['states', null]], room, {});
    expect(out.box).toBeNull();
    expect(out.regions).toEqual({});
  });

  test('a drawing placed by hand stays, and a free one goes beside it in a wide room', () => {
    const out = rowsAround(
      [
        ['states', { w: 200, h: 200 }],
        ['machines', { w: 200, h: 200 }],
      ],
      { w: 2000, h: 300 },
      { states: { x: 50, y: 60 } },
    );
    expect(out.regions.states).toEqual({ x: 50, y: 60, w: 200, h: 200 });
    expect(out.regions.machines).toEqual({
      x: 50 + 200 + GAP,
      y: 60,
      w: 200,
      h: 200,
    });
  });

  test('a free drawing goes below the one placed by hand in a tall room', () => {
    const out = rowsAround(
      [
        ['states', { w: 200, h: 200 }],
        ['machines', { w: 200, h: 200 }],
      ],
      { w: 300, h: 2000 },
      { states: { x: 50, y: 60 } },
    );
    expect(out.regions.states).toEqual({ x: 50, y: 60, w: 200, h: 200 });
    expect(out.regions.machines).toEqual({
      x: 50,
      y: 60 + 200 + GAP,
      w: 200,
      h: 200,
    });
  });

  test('only drawings placed by hand give their own box', () => {
    const out = rowsAround([['states', { w: 200, h: 100 }]], room, {
      states: { x: 5, y: 6 },
    });
    expect(out.box).toEqual({ x: 5, y: 6, w: 200, h: 100 });
  });

  test('a place for a drawing that has no box is ignored', () => {
    const out = rowsAround([['states', null]], room, {
      states: { x: 5, y: 6 },
    });
    expect(out.regions).toEqual({});
  });
});

describe('settle', () => {
  test('drawings that do not overlap stay where they are', () => {
    const regions: Regions = {
      states: { x: 0, y: 0, w: 100, h: 100 },
      machines: { x: 200, y: 0, w: 100, h: 100 },
    };
    expect(settle(regions, null)).toEqual(regions);
  });

  test('the drawing moved last keeps its place and the covered one moves right when that is shorter', () => {
    const out = settle(
      {
        states: { x: 0, y: 0, w: 100, h: 100 },
        machines: { x: 10, y: 80, w: 100, h: 100 },
      },
      'machines',
    );
    expect(out.machines).toEqual({ x: 10, y: 80, w: 100, h: 100 });
    // Right: 10 + 100 + GAP - 0. Down: 80 + 100 + GAP - 0. Right is shorter.
    expect(out.states).toEqual({ x: 10 + 100 + GAP, y: 0, w: 100, h: 100 });
  });

  test('the covered drawing moves down when that is the shorter move', () => {
    const out = settle(
      {
        states: { x: 0, y: 0, w: 100, h: 100 },
        machines: { x: 80, y: 10, w: 100, h: 100 },
      },
      'machines',
    );
    expect(out.machines).toEqual({ x: 80, y: 10, w: 100, h: 100 });
    expect(out.states).toEqual({ x: 0, y: 10 + 100 + GAP, w: 100, h: 100 });
  });

  test('a tie goes to the right', () => {
    const out = settle(
      {
        states: { x: 0, y: 0, w: 100, h: 100 },
        machines: { x: 50, y: 50, w: 100, h: 100 },
      },
      'machines',
    );
    expect(out.states).toEqual({ x: 50 + 100 + GAP, y: 0, w: 100, h: 100 });
  });

  test('without a drawing moved last, the one nearer the top left keeps its place', () => {
    const out = settle(
      {
        states: { x: 0, y: 0, w: 100, h: 100 },
        machines: { x: 80, y: 10, w: 100, h: 100 },
      },
      null,
    );
    expect(out.states).toEqual({ x: 0, y: 0, w: 100, h: 100 });
    expect(out.machines).toEqual({ x: 0 + 100 + GAP, y: 10, w: 100, h: 100 });
  });

  test('the moved name is ignored when it is not in the regions', () => {
    const regions: Regions = { states: { x: 0, y: 0, w: 10, h: 10 } };
    expect(settle(regions, 'matrix')).toEqual(regions);
  });

  test('a chain of three overlapping drawings ends with no overlap', () => {
    const out = settle(
      {
        states: { x: 0, y: 0, w: 100, h: 100 },
        machines: { x: 50, y: 0, w: 100, h: 100 },
        sequence: { x: 100, y: 0, w: 100, h: 100 },
      },
      null,
    );
    expect(overlapping(out)).toEqual([]);
    expect(out.states).toEqual({ x: 0, y: 0, w: 100, h: 100 });
  });

  test('a chain stays apart when the last moved is in the middle', () => {
    const out = settle(
      {
        states: { x: 0, y: 0, w: 100, h: 100 },
        machines: { x: 60, y: 20, w: 100, h: 100 },
        sequence: { x: 120, y: 40, w: 100, h: 100 },
      },
      'machines',
    );
    expect(out.machines).toEqual({ x: 60, y: 20, w: 100, h: 100 });
    expect(overlapping(out)).toEqual([]);
  });

  test('every drawing keeps its size', () => {
    const out = settle(
      {
        states: { x: 0, y: 0, w: 120, h: 90 },
        machines: { x: 10, y: 10, w: 70, h: 300 },
      },
      null,
    );
    expect(out.states).toMatchObject({ w: 120, h: 90 });
    expect(out.machines).toMatchObject({ w: 70, h: 300 });
  });

  test('no two drawings overlap after settle, for many arrangements', () => {
    let seed = 7;
    const next = (n: number) => {
      seed = (seed * 1103515245 + 12345) % 2147483648;
      return seed % n;
    };
    for (let round = 0; round < 200; round++) {
      const regions: Regions = {};
      const count = 2 + next(4);
      for (const name of names.slice(0, count)) {
        regions[name] = {
          x: next(300),
          y: next(300),
          w: 40 + next(200),
          h: 40 + next(200),
        };
      }
      const first = round % 3 === 0 ? null : (names[next(count)] as Region);
      const out = settle(regions, first);
      expect(Object.keys(out).sort()).toEqual(Object.keys(regions).sort());
      expect(overlapping(out)).toEqual([]);
      if (first) expect(out[first]).toEqual(regions[first as Region] as Area);
    }
  });
});

describe('arrange', () => {
  test('one drawing', () => {
    const out = arrange([['states', { w: 300, h: 200 }]], room, {}, null);
    expect(out.regions).toEqual({ states: { x: 0, y: 0, w: 300, h: 200 } });
    expect(out.box).toEqual({ x: 0, y: 0, w: 300, h: 200 });
  });

  test('a null box is left out', () => {
    const out = arrange(
      [
        ['states', { w: 300, h: 200 }],
        ['machines', null],
      ],
      room,
      {},
      null,
    );
    expect(Object.keys(out.regions)).toEqual(['states']);
  });

  test('no drawings give no box', () => {
    const out = arrange([], room, {}, null);
    expect(out.box).toBeNull();
    expect(out.regions).toEqual({});
  });

  test('a drawing placed by hand over another pushes it away, and the box covers both', () => {
    const out = arrange(
      [
        ['states', { w: 200, h: 200 }],
        ['machines', { w: 200, h: 200 }],
      ],
      room,
      { states: { x: 0, y: 0 }, machines: { x: 100, y: 20 } },
      'machines',
    );
    expect(out.regions.machines).toEqual({ x: 100, y: 20, w: 200, h: 200 });
    expect(overlapping(out.regions)).toEqual([]);
    const box = out.box as Area;
    for (const area of Object.values(out.regions) as Area[]) {
      expect(area.x).toBeGreaterThanOrEqual(box.x);
      expect(area.y).toBeGreaterThanOrEqual(box.y);
      expect(area.x + area.w).toBeLessThanOrEqual(box.x + box.w);
      expect(area.y + area.h).toBeLessThanOrEqual(box.y + box.h);
    }
  });

  test('singleColumn stacks every free view in one vertical column in view order', () => {
    const out = arrange(
      [
        ['machines', { w: 320, h: 160 }],
        ['refinement', { w: 540, h: 300 }],
        ['graph', { w: 480, h: 360 }],
        ['states', { w: 360, h: 240 }],
      ],
      { w: 390, h: 520 },
      {},
      null,
      { singleColumn: true },
    );
    expect(overlapping(out.regions)).toEqual([]);
    const m = out.regions.machines as Area;
    const r = out.regions.refinement as Area;
    const g = out.regions.graph as Area;
    const s = out.regions.states as Area;
    expect([m.x, r.x, g.x, s.x]).toEqual([0, 0, 0, 0]);
    expect(m.y).toBe(0);
    expect(r.y).toBe(m.h + GAP);
    expect(g.y).toBe(r.y + r.h + GAP);
    expect(s.y).toBe(g.y + g.h + GAP);
  });

  test('maxRowW wraps a second view onto a new row instead of overflowing free desktop width', () => {
    const wrapped = arrange(
      [
        ['machines', { w: 380, h: 160 }],
        ['refinement', { w: 680, h: 320 }],
        ['graph', { w: 560, h: 380 }],
      ],
      { w: 800, h: 760 },
      {},
      null,
      { maxRowW: 800 },
    );
    expect(overlapping(wrapped.regions)).toEqual([]);
    const m = wrapped.regions.machines as Area;
    const r = wrapped.regions.refinement as Area;
    const g = wrapped.regions.graph as Area;
    expect(m.x).toBe(0);
    expect(r.x).toBe(0);
    expect(r.y).toBeGreaterThan(m.y);
    expect(g.x).toBe(0);
    expect(g.y).toBeGreaterThan(r.y);

    // Two smaller views that fit within maxRowW can still sit side by side.
    const paired = arrange(
      [
        ['machines', { w: 260, h: 220 }],
        ['refinement', { w: 400, h: 220 }],
      ],
      { w: 800, h: 320 },
      {},
      null,
      { maxRowW: 800 },
    );
    expect((paired.regions.refinement as Area).y).toBe(0);
    expect((paired.regions.refinement as Area).x).toBe(260 + GAP);
  });
});

test('three or more machines always share rows and columns without overlapping', () => {
  for (const count of [3, 4, 5, 7, 12]) {
    const cells = Array.from({ length: count }, (_, i) => ({ w: 160 + (i % 3) * 60, h: 80 + (i % 4) * 50 }));
    for (const down of [true, false]) {
      const grid = machineGrid(cells, down);
      expect(new Set(grid.positions.map((p) => p.x)).size).toBeGreaterThan(1);
      expect(new Set(grid.positions.map((p) => p.y)).size).toBeGreaterThan(1);
      const placed = cells.map((box, i) => ({ ...box, ...grid.positions[i] }));
      for (const cell of placed) {
        expect(cell.x + cell.w).toBeLessThanOrEqual(grid.w);
        expect(cell.y + cell.h).toBeLessThanOrEqual(grid.h);
        expect(placed.some((other) => other !== cell && covers(cell, other))).toBe(false);
      }
    }
  }
});

test('adding the trace grid preserves the decision and overview positions', () => {
  const pair: [Region, Box][] = [
    ['decision', { w: 740, h: 650 }],
    ['overview', { w: 580, h: 540 }],
  ];
  const before = arrange(pair, room, {}, null);
  const after = arrange([...pair, ['states', { w: 190, h: 180 }]], room, {}, null);
  expect(after.regions.decision).toEqual(before.regions.decision);
  expect(after.regions.overview).toEqual(before.regions.overview);
  expect(after.regions.states?.y).toBe((before.box?.h ?? 0) + GAP);
  expect(overlapping(after.regions)).toEqual([]);
});
