import { describe, expect, test } from 'bun:test';
import { autoAxes, buildGrid, candidates, fromGraph, rankAxes } from './grid';
import type { Graph } from './types';

/* src/serve/grid.rs reads the same file and must give the same JSON for every case. */

type Case = {
  name: string;
  graph: Graph;
  candidates: string[];
  ranked: unknown;
  auto: unknown;
  grids: { x: string; y: string; grid: unknown }[];
};

const cases = (await Bun.file(`${import.meta.dir}/fixtures/grid-cases.json`).json()) as Case[];

/** The value as JSON sends it: no function, and each cell in a link written out again. */
const sent = (value: unknown) => JSON.parse(JSON.stringify(value));

describe('the grid of a report graph, as the server must make it', () => {
  test('there are cases', () => {
    expect(cases.length).toBeGreaterThan(10);
  });

  for (const item of cases) {
    test(item.name, () => {
      const data = fromGraph(item.graph);
      expect(candidates(data)).toEqual(item.candidates);
      expect(sent(rankAxes(data))).toEqual(item.ranked);
      expect(sent(autoAxes(data))).toEqual(item.auto);
      for (const { x, y, grid } of item.grids) expect(sent(buildGrid(data, x, y))).toEqual(grid);
    });
  }
});
