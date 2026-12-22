import { describe, expect, test } from 'bun:test';
import { type Flat, flatten } from './grid';
import { computeStepDiff } from './step-diff';

function flatOf(values: Record<string, unknown>): Flat {
  const out: Flat = {};
  for (const [k, v] of Object.entries(values)) flatten(v as never, k, out);
  return out;
}

describe('computeStepDiff (B6)', () => {
  test('handles scalar change, added map key, removed map key, and unchanged map entries accurately', () => {
    const prev = {
      'm[1]': 'A',
      'm[2]': 'B',
      'm[3]': 'C',
      tickets: '1',
    };
    const curr = {
      'm[1]': 'A',
      'm[2]': 'B2',
      'm[4]': 'D',
      tickets: '1',
    };
    const { rows, changedCount } = computeStepDiff(prev, curr);
    expect(changedCount).toBe(3);

    const byKey = new Map(rows.map((r) => [r.key, r]));
    expect(byKey.get('m[1]')?.kind).toBe('same');
    expect(byKey.get('tickets')?.kind).toBe('same');
    expect(byKey.get('m[2]')).toEqual({ key: 'm[2]', kind: 'changed', before: 'B', after: 'B2' });
    expect(byKey.get('m[4]')).toEqual({ key: 'm[4]', kind: 'added', after: 'D' });
    expect(byKey.get('m[3]')).toEqual({ key: 'm[3]', kind: 'removed', before: 'C' });
  });

  test('handles a set losing an element, a list changing length, and a record field change', () => {
    const prev = flatOf({
      members: { set: ['A', 'B'] },
      queue: { list: [1, 2, 3] },
      req: { record: 'Req', fields: { from: 'A', seq: 1 } },
    });
    const curr = flatOf({
      members: { set: ['A'] },
      queue: { list: [1, 2] },
      req: { record: 'Req', fields: { from: 'A', seq: 2 } },
    });
    const { rows, changedCount } = computeStepDiff(prev, curr);
    expect(changedCount).toBe(3);
    const byKey = new Map(rows.map((r) => [r.key, r]));
    expect(byKey.get('members')).toEqual({
      key: 'members',
      kind: 'changed',
      before: '{A, B}',
      after: '{A}',
    });
    expect(byKey.get('queue')).toEqual({
      key: 'queue',
      kind: 'changed',
      before: '[1, 2, 3]',
      after: '[1, 2]',
    });
    expect(byKey.get('req')).toEqual({
      key: 'req',
      kind: 'changed',
      before: 'Req(from: A, seq: 1)',
      after: 'Req(from: A, seq: 2)',
    });
  });

  test('at step 0 (no prevFlat), nothing is marked changed and count is 0', () => {
    const { rows, changedCount } = computeStepDiff(undefined, { a: '1', b: '2' });
    expect(changedCount).toBe(0);
    expect(rows.every((r) => r.kind === 'same')).toBe(true);
  });
});
