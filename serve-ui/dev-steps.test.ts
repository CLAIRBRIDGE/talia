import { describe, expect, test } from 'bun:test';
import { diffValues, transitionsFrom } from './dev-steps';
import type { Change, Value } from './src/types';

describe('diffValues', () => {
  const map = (...entries: [Value, Value][]): Value => ({
    map: entries.map(([key, value]) => ({ key, value })),
  });

  test('a map opens into the entries that changed', () => {
    const out: Change[] = [];
    diffValues(map([1, 'A'], ['B', 'x']), map([1, 'A'], ['B', 'y']), 's', out);
    expect(out).toEqual([{ path: 's[B]', before: 'x', after: 'y' }]);
  });

  test('a key that was not there has no before', () => {
    const out: Change[] = [];
    diffValues(map([1, 'A']), map([1, 'A'], [2, 'B']), 's', out);
    expect(out).toEqual([{ path: 's[2]', after: 'B' }]);
    expect('before' in (out[0] as Change)).toBe(false);
  });

  test('a map in a map opens at both levels, and anything else changes whole', () => {
    const out: Change[] = [];
    diffValues(map([1, map([true, 0])]), map([1, map([true, 5])]), 'm', out);
    diffValues({ set: [] }, { set: [1] }, 'q', out);
    expect(out.map((change) => change.path)).toEqual(['m[1][True]', 'q']);
  });

  test('keys are written in source form', () => {
    const out: Change[] = [];
    const before = map(['a b', 0], [{ set: [1, 2] }, 0], [{ tuple: ['A', 2, true] }, 0], ['q"', 0]);
    const after = map(['a b', 1], [{ set: [1, 2] }, 1], [{ tuple: ['A', 2, true] }, 1], ['q"', 1]);
    diffValues(before, after, 's', out);
    expect(out.map((change) => change.path)).toEqual([
      's["a b"]',
      's[{1, 2}]',
      's[(A, 2, True)]',
      's["q\\""]',
    ]);
  });

  test('a map that loses a key changes whole at its own path', () => {
    const out: Change[] = [];
    diffValues(map([1, 'A'], [2, 'B']), map([2, 'C'], [3, 'D']), 's', out);
    diffValues(map([1, map([1, 0], [2, 0])]), map([1, map([2, 1])]), 'm', out);
    expect(out).toEqual([
      { path: 's', before: map([1, 'A'], [2, 'B']), after: map([2, 'C'], [3, 'D']) },
      { path: 'm[1]', before: map([1, 0], [2, 0]), after: map([2, 1]) },
    ]);
  });
});

describe('transitionsFrom', () => {
  const graph = {
    states: [
      { id: 0, values: { n: 0 } },
      { id: 1, values: { n: 1 } },
      { id: 2, values: { n: 2 } },
    ],
    edges: [
      { from: 0, to: 1, action: 'inc', line: 1 },
      { from: 0, to: 2, action: 'add', line: 2 },
    ],
  };
  const model = {
    model: {
      actions: [
        { name: 'inc', parameters: [] },
        { name: 'add', parameters: [{ name: 'by' }] },
      ],
    },
  };
  const step = (arguments_: { name: string; value: number }[], after: number) => ({
    action: { name: 'add', arguments: arguments_ },
    changes: [{ path: 'n', before: 0, after }],
  });

  test('an action with no parameters has no arguments, and one with parameters takes them from a trace step', () => {
    const unknown = new Set<string>();
    const out = transitionsFrom(graph, model, [step([{ name: 'by', value: 2 }], 2)], '0', unknown);
    expect(out.map((item) => item.arguments)).toEqual([[], [{ name: 'by', value: 2 }]]);
    expect(unknown.size).toBe(0);
  });

  test('arguments the recording does not hold go out empty and are listed', () => {
    const unknown = new Set<string>();
    const out = transitionsFrom(graph, model, [], '0', unknown);
    expect(out[1]?.arguments).toEqual([]);
    expect([...unknown]).toEqual(['add']);
  });

  test('two trace steps with different arguments for one change leave it unknown', () => {
    const unknown = new Set<string>();
    transitionsFrom(
      graph,
      model,
      [step([{ name: 'by', value: 2 }], 2), step([{ name: 'by', value: 9 }], 2)],
      '0',
      unknown,
    );
    expect([...unknown]).toEqual(['add']);
  });
});
