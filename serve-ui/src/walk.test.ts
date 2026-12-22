import { describe, expect, test } from 'bun:test';
import type { Change, StepState, TraceStep, Transition, Value } from './types';
import {
  addSuccessor,
  applyChange,
  changesKey,
  keyText,
  matchStep,
  nextTransition,
  parseKey,
  type StateValues,
  splitPath,
} from './walk';

const map = (...entries: [Value, Value][]): Value => ({
  map: entries.map(([key, value]) => ({ key, value })),
});

const record = (name: string, fields: Record<string, Value> = {}): Value => ({ record: name, fields });

/** Applies one change to a state of one variable `x`, and returns the new value and the message. */
function apply(value: Value, change: Change): { value: Value; problem: string | undefined } {
  const values: StateValues = [{ name: 'x', value: structuredClone(value) }];
  const problem = applyChange(values, change);
  return { value: (values[0] as { value: Value }).value, problem };
}

/** The rows of `key_table()` in src/trace/tests/key_text.rs: a key as the server sends it in JSON, and its text. */
const KEY_TABLE: [Value, string][] = [
  [3, '3'],
  [-2, '-2'],
  [true, 'True'],
  [false, 'False'],
  ['plain', '"plain"'],
  ['q"x', '"q\\"x"'],
  ['back\\slash', '"back\\\\slash"'],
  ['line\nnext', '"line\\nnext"'],
  ['tab\tcr\r', '"tab\\tcr\\r"'],
  ['a]b', '"a]b"'],
  ['[x', '"[x"'],
  ['', '""'],
  ['Waiting', 'Waiting'],
  ['lib.Waiting', 'lib.Waiting'],
  [record('Ack'), 'Ack'],
  [record('Msg', { to: 1, body: 'x]' }), 'Msg(to: 1, body: "x]")'],
  [record('Some', { value: 1 }), 'Some(1)'],
  [record('Some', { value: record('Put', { v: 2 }) }), 'Some(Put(v: 2))'],
  [record('None'), 'None'],
  [{ tuple: ['Waiting', -1] }, '(Waiting, -1)'],
  [{ set: [1, 2] }, '{1, 2}'],
  [{ set: [] }, '{}'],
  [{ list: [1, 2] }, '[1, 2]'],
  [{ list: [] }, '[]'],
  [map([1, true]), '{1: True}'],
  [map(), '{:}'],
  [map([{ set: ['}'] }, { list: [{ tuple: [0, ']'] }] }]), '{{"}"}: [(0, "]")]}'],
];

/** The rows of `PATH_SPLITS` in src/trace/tests/key_text.rs: a path, its state name and the text of each key. */
const PATH_SPLITS: [string, string, string[]][] = [
  ['pc', 'pc', []],
  ['lib.seen', 'lib.seen', []],
  ['ints[-1]', 'ints', ['-1']],
  ['nested[1][2]', 'nested', ['1', '2']],
  ['strs["a]b"]', 'strs', ['"a]b"']],
  ['strs["[x"]', 'strs', ['"[x"']],
  ['strs["q\\"]x"]', 'strs', ['"q\\"]x"']],
  ['strs["back\\\\"]', 'strs', ['"back\\\\"']],
  ['strs["line\\nnext"]', 'strs', ['"line\\nnext"']],
  ['recs[Msg(to: 1, body: "x]")]', 'recs', ['Msg(to: 1, body: "x]")']],
  ['sets[{1, 2}]', 'sets', ['{1, 2}']],
  ['lists[[1, 2]][[]]', 'lists', ['[1, 2]', '[]']],
  ['maps[{:}]', 'maps', ['{:}']],
  ['maps[{1: True}]', 'maps', ['{1: True}']],
  ['tups[(Waiting, -1)]', 'tups', ['(Waiting, -1)']],
  ['opts[Some(1)][None]', 'opts', ['Some(1)', 'None']],
  ['a.seen[lib.Waiting]', 'a.seen', ['lib.Waiting']],
];

describe('key text', () => {
  test('each key is written as the server writes it', () => {
    for (const [value, text] of KEY_TABLE)
      if (value !== 'plain') expect([value, keyText(value)]).toEqual([value, text]);
  });

  test('a string that is a name is written as a name, since JSON gives an enum name the same way', () => {
    expect(keyText('plain')).toBe('plain');
    expect(keyText('True')).toBe('"True"');
    expect(keyText('1a')).toBe('"1a"');
  });

  test('each key text reads back as its value, and a record without fields as its name', () => {
    for (const [value, text] of KEY_TABLE) {
      const fieldless =
        typeof value === 'object' && value !== null && 'record' in value && text === value.record;
      expect([text, parseKey(text)]).toEqual([text, fieldless ? text : value]);
      expect([text, keyText(parseKey(text) as Value)]).toEqual([text, keyText(value)]);
    }
  });

  test('a text that is not a key reads as nothing', () => {
    for (const text of ['', '(1)', '1 2', '"a', '"\\q"', 'Msg(to 1)', '{1: }', '[1', '-', 'Some()'])
      expect([text, parseKey(text)]).toEqual([text, undefined]);
  });

  test('integers, booleans, names and tuples inside other keys', () => {
    expect(keyText({ tuple: ['A', 2, true] })).toBe('(A, 2, True)');
    expect(keyText({ tuple: [{ tuple: ['A', 'B'] }, 1] })).toBe('((A, B), 1)');
    expect(keyText({ sequence: [1] })).toBe('[1]');
  });

  test('a path splits into its state name and the text of each key', () => {
    for (const [path, name, keys] of PATH_SPLITS)
      expect([path, splitPath(path)]).toEqual([path, { name, keys }]);
    for (const broken of ['', '[1]', 'm[1', 'm[1]x', 'm[(1]', 'm["a]', 'm[1)]'])
      expect([broken, splitPath(broken)]).toEqual([broken, null]);
  });
});

describe('applyChange', () => {
  test('a whole variable', () => {
    expect(apply(1, { path: 'x', before: 1, after: 2 })).toEqual({ value: 2, problem: undefined });
  });

  test('an integer key', () => {
    const result = apply(map([1, 'a'], [2, 'b']), { path: 'x[2]', before: 'b', after: 'c' });
    expect(result).toEqual({ value: map([1, 'a'], [2, 'c']), problem: undefined });
  });

  test('an enum key, a negative key and a Bool key', () => {
    expect(apply(map(['idle', 0]), { path: 'x[idle]', before: 0, after: 1 }).value).toEqual(map(['idle', 1]));
    expect(apply(map([-1, 0]), { path: 'x[-1]', before: 0, after: 1 }).value).toEqual(map([-1, 1]));
    expect(apply(map([true, 0]), { path: 'x[True]', before: 0, after: 1 }).value).toEqual(map([true, 1]));
  });

  test('nested map keys', () => {
    const value = map([1, map([2, 'a'], [3, 'b'])]);
    const result = apply(value, { path: 'x[1][3]', before: 'b', after: 'c' });
    expect(result).toEqual({ value: map([1, map([2, 'a'], [3, 'c'])]), problem: undefined });
  });

  test('a record value changes as a whole', () => {
    const before: Value = { record: 'Msg', fields: { to: 1, ok: false } };
    const after: Value = { record: 'Msg', fields: { to: 1, ok: true } };
    expect(apply(map([1, before]), { path: 'x[1]', before, after }).value).toEqual(map([1, after]));
  });

  test('a string key with brackets in it', () => {
    const value = map(['a]', 1], ['a', 2], ['[b', 3]);
    expect(apply(value, { path: 'x["a]"]', before: 1, after: 9 }).value).toEqual(
      map(['a]', 9], ['a', 2], ['[b', 3]),
    );
    expect(apply(value, { path: 'x["[b"]', before: 3, after: 9 }).value).toEqual(
      map(['a]', 1], ['a', 2], ['[b', 9]),
    );
  });

  test('a string key with a quote, a backslash or a line break in it', () => {
    const value = map(['a"', 1], ['a', 2], ['b\\', 3], ['c\n]', 4]);
    expect(apply(value, { path: 'x["a\\""]', before: 1, after: 9 }).value).toEqual(
      map(['a"', 9], ['a', 2], ['b\\', 3], ['c\n]', 4]),
    );
    expect(apply(value, { path: 'x["b\\\\"]', before: 3, after: 9 }).value).toEqual(
      map(['a"', 1], ['a', 2], ['b\\', 9], ['c\n]', 4]),
    );
    expect(apply(value, { path: 'x["c\\n]"]', before: 4, after: 9 }).value).toEqual(
      map(['a"', 1], ['a', 2], ['b\\', 3], ['c\n]', 9]),
    );
  });

  test('a string key that is a name, quoted or not', () => {
    expect(apply(map(['idle', 0]), { path: 'x["idle"]', before: 0, after: 1 }).value).toEqual(
      map(['idle', 1]),
    );
    expect(apply(map(['lib.idle', 0]), { path: 'x[lib.idle]', before: 0, after: 1 }).value).toEqual(
      map(['lib.idle', 1]),
    );
  });

  test('a tuple key', () => {
    const value = map([{ tuple: [1, 'b'] }, 0], [{ tuple: [2, 'b'] }, 0]);
    const result = apply(value, { path: 'x[(2, b)]', before: 0, after: 1 });
    expect(result.value).toEqual(map([{ tuple: [1, 'b'] }, 0], [{ tuple: [2, 'b'] }, 1]));
    const strings = map([{ tuple: ['a, b', 'c'] }, 0], [{ tuple: ['a', 'b, c'] }, 0]);
    expect(apply(strings, { path: 'x[("a", "b, c")]', before: 0, after: 1 }).value).toEqual(
      map([{ tuple: ['a, b', 'c'] }, 0], [{ tuple: ['a', 'b, c'] }, 1]),
    );
  });

  test('a record key, a record without fields and an option', () => {
    const key = record('Msg', { to: 1, body: 'x"]' });
    const path = 'x[Msg(to: 1, body: "x\\"]")]';
    expect(apply(map([key, false]), { path, before: false, after: true }).value).toEqual(map([key, true]));
    const options = map([record('None'), 0], [record('Some', { value: 1 }), 0], [record('Ack'), 0]);
    expect(apply(options, { path: 'x[Some(1)]', before: 0, after: 1 }).value).toEqual(
      map([record('None'), 0], [record('Some', { value: 1 }), 1], [record('Ack'), 0]),
    );
    expect(apply(options, { path: 'x[None]', before: 0, after: 1 }).value).toEqual(
      map([record('None'), 1], [record('Some', { value: 1 }), 0], [record('Ack'), 0]),
    );
    expect(apply(options, { path: 'x[Ack]', before: 0, after: 1 }).problem).toBeUndefined();
  });

  test('a set, a list and a map as a key', () => {
    const value = map(
      [{ set: [1, 'idle'] }, 0],
      [{ set: [] }, 0],
      [{ list: [1, 2] }, 0],
      [{ list: [] }, 0],
      [map([1, true]), 0],
      [map(), 0],
    );
    for (const [path, index] of [
      ['x[{1, idle}]', 0],
      ['x[{}]', 1],
      ['x[[1, 2]]', 2],
      ['x[[]]', 3],
      ['x[{1: True}]', 4],
      ['x[{:}]', 5],
    ] as const) {
      const result = apply(value, { path, before: 0, after: 1 });
      const after = structuredClone(value) as { map: { key: Value; value: Value }[] };
      (after.map[index] as { value: Value }).value = 1;
      expect([path, result]).toEqual([path, { value: after, problem: undefined }]);
    }
  });

  test('a new key goes in, an integer key in order', () => {
    const result = apply(map([1, 'a'], [3, 'c']), { path: 'x[2]', before: null, after: 'b' });
    expect(result).toEqual({ value: map([1, 'a'], [2, 'b'], [3, 'c']), problem: undefined });
    expect(apply(map(), { path: 'x["k"]', after: 1 }).value).toEqual(map(['k', 1]));
    expect(apply(map(), { path: 'x["a\\"]"]', after: 1 }).value).toEqual(map(['a"]', 1]));
    expect(apply(map(), { path: 'x[idle]', after: 1 }).value).toEqual(map(['idle', 1]));
    expect(apply(map(), { path: 'x[False]', after: 1 }).value).toEqual(map([false, 1]));
    expect(apply(map(), { path: 'x[(1, True)]', after: 1 }).value).toEqual(map([{ tuple: [1, true] }, 1]));
    expect(apply(map(), { path: 'x[Msg(to: 1, body: "]")]', after: 1 }).value).toEqual(
      map([record('Msg', { to: 1, body: ']' }), 1]),
    );
    expect(apply(map(), { path: 'x[Some(2)]', after: 1 }).value).toEqual(
      map([record('Some', { value: 2 }), 1]),
    );
    expect(apply(map(), { path: 'x[{1, 2}]', after: 1 }).value).toEqual(map([{ set: [1, 2] }, 1]));
    expect(apply(map(), { path: 'x[[1]]', after: 1 }).value).toEqual(map([{ list: [1] }, 1]));
    expect(apply(map(), { path: 'x[{1: True}]', after: 1 }).value).toEqual(map([map([1, true]), 1]));
    expect(apply(map(), { path: 'x[{:}]', after: 1 }).value).toEqual(map([map(), 1]));
  });

  test('a new key takes the shape of the keys the map has', () => {
    const options = map([record('Some', { value: record('Put', { v: 1 }) }), 0]);
    expect(apply(options, { path: 'x[None]', after: 1 }).value).toEqual(
      map([record('Some', { value: record('Put', { v: 1 }) }), 0], [record('None'), 1]),
    );
    expect(apply(options, { path: 'x[Some(Ack)]', after: 1 }).value).toEqual(
      map(
        [record('Some', { value: record('Put', { v: 1 }) }), 0],
        [record('Some', { value: record('Ack') }), 1],
      ),
    );
    const tuples = map([{ tuple: [record('Ack'), 'idle'] }, 0]);
    expect(apply(tuples, { path: 'x[(Put, busy)]', after: 1 }).value).toEqual(
      map([{ tuple: [record('Ack'), 'idle'] }, 0], [{ tuple: [record('Put'), 'busy'] }, 1]),
    );
    const sequences = map([{ sequence: [1] }, 0]);
    expect(apply(sequences, { path: 'x[[2, 3]]', after: 1 }).value).toEqual(
      map([{ sequence: [1] }, 0], [{ sequence: [2, 3] }, 1]),
    );
  });

  test('a new key inside a nested map', () => {
    const result = apply(map([1, map()]), { path: 'x[1][(2, "b")]', before: null, after: 'b' });
    expect(result).toEqual({ value: map([1, map([{ tuple: [2, 'b'] }, 'b'])]), problem: undefined });
  });

  test('a map that loses a key comes whole at its own path', () => {
    const before = map([1, 'a'], [2, 'b']);
    expect(apply(before, { path: 'x', before, after: map([2, 'b']) })).toEqual({
      value: map([2, 'b']),
      problem: undefined,
    });
    const nested = map([1, before], [3, map()]);
    const result = apply(nested, { path: 'x[1]', before, after: map([1, 'a']) });
    expect(result).toEqual({ value: map([1, map([1, 'a'])], [3, map()]), problem: undefined });
  });

  test('a broken path or a key that does not read names the path', () => {
    for (const path of ['x[1', 'x[1]y', 'x[1 2]', 'x[(1]', '[1]']) {
      const result = apply(map([1, 'a']), { path, before: 'a', after: 'b' });
      expect([path, result.value]).toEqual([path, map([1, 'a'])]);
      expect(result.problem).toContain(path);
    }
  });

  test('two entries whose keys write the same text: the value before decides, else the path is named', () => {
    const value = map(['Ack', 0], [record('Ack'), 1]);
    expect(apply(value, { path: 'x[Ack]', before: 1, after: 5 })).toEqual({
      value: map(['Ack', 0], [record('Ack'), 5]),
      problem: undefined,
    });
    const result = apply(value, { path: 'x[Ack]', before: 7, after: 5 });
    expect(result.value).toEqual(value);
    expect(result.problem).toContain('x[Ack]');
  });

  test('a path with no entry names the path', () => {
    const result = apply(map([1, 'a']), { path: 'x[5][6]', before: 'a', after: 'b' });
    expect(result.value).toEqual(map([1, 'a']));
    expect(result.problem).toContain('x[5][6]');
    const values: StateValues = [{ name: 'x', value: 1 }];
    expect(applyChange(values, { path: 'y', before: 1, after: 2 })).toContain('y');
  });

  test('a value that differs from the server before the step names the path', () => {
    const result = apply(map([1, 'a']), { path: 'x[1]', before: 'z', after: 'b' });
    expect(result.value).toEqual(map([1, 'b']));
    expect(result.problem).toContain('x[1]');
    const known = apply(map([1, 'a']), { path: 'x[1]', before: null, after: 'b' });
    expect(known.problem).toContain('x[1]');
  });

  test('a variable whose name starts another variable name', () => {
    const values: StateValues = [
      { name: 'x', value: 0 },
      { name: 'x.y', value: map([1, 0]) },
    ];
    expect(applyChange(values, { path: 'x.y[1]', before: 0, after: 1 })).toBeUndefined();
    expect(values).toEqual([
      { name: 'x', value: 0 },
      { name: 'x.y', value: map([1, 1]) },
    ]);
  });
});

const transition = (
  action: string,
  changes: Change[],
  successor: string,
  args: Transition['arguments'] = [],
) => ({ action, arguments: args, changes, successor }) as Transition;

describe('addSuccessor', () => {
  test('builds the next state and keeps the state before', () => {
    const states = new Map<string, StepState>([
      ['0', { id: '0', values: [{ name: 'x', value: map([1, 0]) }] }],
    ]);
    expect(
      addSuccessor(states, '0', transition('inc', [{ path: 'x[1]', before: 0, after: 1 }], '1')),
    ).toEqual([]);
    expect(states.get('1')?.values).toEqual([{ name: 'x', value: map([1, 1]) }]);
    expect(states.get('0')?.values).toEqual([{ name: 'x', value: map([1, 0]) }]);
  });

  test('returns a message for a change it cannot apply', () => {
    const states = new Map<string, StepState>([['0', { id: '0', values: [{ name: 'x', value: 0 }] }]]);
    const problems = addSuccessor(states, '0', transition('a', [{ path: 'x[1]', before: 0, after: 1 }], '1'));
    expect(problems).toHaveLength(1);
    expect(problems[0]).toContain('x[1]');
  });

  test('a step to another state with no changes is reported', () => {
    const states = new Map<string, StepState>([['0', { id: '0', values: [{ name: 'x', value: 0 }] }]]);
    expect(addSuccessor(states, '0', transition('drop', [], '1'))).toHaveLength(1);
  });
});

describe('nextTransition', () => {
  test('prefers an unseen state and never a step that changes nothing', () => {
    const change = { path: 'x', before: 0, after: 1 };
    const options = [
      transition('stay', [], '0'),
      transition('back', [change], '0'),
      transition('on', [change], '2'),
    ];
    expect(nextTransition({ history: [{ id: '0' }] }, options)?.action).toBe('on');
    expect(nextTransition({ history: [{ id: '0' }, { id: '2' }] }, options)?.action).toBe('back');
  });
});

describe('matchStep', () => {
  const step = (name: string, args: TraceStep['action']['arguments'], changes: Change[]): TraceStep => ({
    action: { name, arguments: args },
    changes,
    index: 1,
    initial: false,
  });
  const change: Change = { path: 'stage[1]', before: 'idle', after: 'buy' };

  test('takes the transition with the same action, arguments and changes', () => {
    const options = [
      transition('buy', [change], '1', [{ name: 'buyer', value: 2 }]),
      transition('buy', [change], '2', [{ name: 'buyer', value: 1 }]),
    ];
    expect(matchStep(options, step('buy', [{ name: 'buyer', value: 1 }], [change]))?.successor).toBe('2');
  });

  test('takes nothing when only the changes match', () => {
    const options = [transition('sell', [change], '1', [{ name: 'buyer', value: 1 }])];
    expect(matchStep(options, step('buy', [{ name: 'buyer', value: 1 }], [change]))).toBeUndefined();
  });

  test('takes nothing when the arguments differ', () => {
    const options = [transition('buy', [change], '1', [{ name: 'buyer', value: 2 }])];
    expect(matchStep(options, step('buy', [{ name: 'buyer', value: 1 }], [change]))).toBeUndefined();
  });

  test('takes nothing when the changes differ', () => {
    const options = [transition('buy', [{ ...change, after: 'sell' }], '1')];
    expect(matchStep(options, step('buy', [], [change]))).toBeUndefined();
  });

  test('ignores the order of changes and `via`, which only a trace has', () => {
    const other: Change = { path: 'paid', before: false, after: true };
    const options = [transition('buy', [other, change], '1')];
    const traced = [{ ...change, via: 'stage' } as Change, other];
    expect(matchStep(options, step('buy', [], traced))?.successor).toBe('1');
  });

  test('takes nothing when equal transitions lead to different states', () => {
    const options = [transition('buy', [change], '1'), transition('buy', [change], '2')];
    expect(matchStep(options, step('buy', [], [change]))).toBeUndefined();
  });

  test('changesKey treats a missing before as null', () => {
    expect(changesKey([{ path: 'x[1]', after: 1 }])).toBe(
      changesKey([{ path: 'x[1]', before: null, after: 1 }]),
    );
  });
});
