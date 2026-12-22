import { expect, test } from 'bun:test';
import type { Job, Report, TraceStep, Value } from '../types';
import { currentPath } from './path';
import { type AppState, initialState } from './state';

const map = (...entries: [Value, Value][]): Value => ({
  map: entries.map(([key, value]) => ({ key, value })),
});

const step = (index: number, changes: TraceStep['changes']): TraceStep => ({
  index,
  initial: index === 0,
  action: { name: index ? 'tick' : 'Init', arguments: [] },
  changes,
});

function stateOf(steps: TraceStep[]): AppState {
  const job: Job = {
    property: 'p',
    scenario: 'main',
    actual: 'Counterexample',
    matched: true,
    trace: { steps },
  };
  const report = { jobs: [job] } as Report;
  return { ...initialState, runs: [{ id: 1, gen: 0, scope: '', report }], reportId: 1, jobIndex: 0 };
}

test('a trace change at a string or Bool key lands in the cell of that key', () => {
  const path = currentPath(
    stateOf([
      step(0, [
        { path: 'names', after: map(['a', 0], ['b', 0]) },
        { path: 'flags', after: map([true, 0], [false, 0]) },
      ]),
      step(1, [
        { path: 'names["a"]', before: 0, after: 1 },
        { path: 'flags[True]', before: 0, after: 1 },
      ]),
    ]),
  );
  expect(path[0].flat).toEqual({ 'names[a]': '0', 'names[b]': '0', 'flags[true]': '0', 'flags[false]': '0' });
  expect(path[1].flat).toEqual({ 'names[a]': '1', 'names[b]': '0', 'flags[true]': '1', 'flags[false]': '0' });
});

test('a map that comes whole without a key loses the cell of that key', () => {
  const path = currentPath(
    stateOf([
      step(0, [{ path: 'm', after: map([1, 0], [2, 0]) }]),
      step(1, [{ path: 'm', before: map([1, 0], [2, 0]), after: map([1, 0]) }]),
    ]),
  );
  expect(path[1].flat).toEqual({ 'm[1]': '0' });
});

test('a new key in a trace step adds its cell', () => {
  const path = currentPath(
    stateOf([step(0, [{ path: 'm', after: map([1, 0]) }]), step(1, [{ path: 'm[2]', after: 5 }])]),
  );
  expect(path[1].flat).toEqual({ 'm[1]': '0', 'm[2]': '5' });
});

test('a trace change at an escaped string key or a record key lands in the cell of that key', () => {
  const msg: Value = { record: 'Msg', fields: { to: 1 } };
  const path = currentPath(
    stateOf([
      step(0, [{ path: 'm', after: map(['a"]', 0], [msg, 0]) }]),
      step(1, [
        { path: 'm["a\\"]"]', before: 0, after: 1 },
        { path: 'm[Msg(to: 1)]', before: 0, after: 2 },
      ]),
    ]),
  );
  expect(path[1].flat).toEqual({ 'm[a"]]': '1', 'm[Msg(to: 1)]': '2' });
});
