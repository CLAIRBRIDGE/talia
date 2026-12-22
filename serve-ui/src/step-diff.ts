import type { Flat } from './grid';

export type StepDiffRow = {
  key: string;
  kind: 'same' | 'changed' | 'added' | 'removed';
  before?: string;
  after?: string;
};

/**
 * Computes exact row-by-row diffs between two flattened states (`prevFlat` and `currFlat`).
 * Unlike flattening `change.after` on a whole-map replacement, this:
 *  - emits removed map keys (`kind: 'removed'`),
 *  - never marks unchanged entries as changed, and
 *  - produces an exact count of keys that actually changed, were added, or were removed.
 */
export function computeStepDiff(
  prevFlat: Flat | undefined,
  currFlat: Flat,
): { rows: StepDiffRow[]; changedCount: number } {
  const rows: StepDiffRow[] = [];
  let changedCount = 0;

  for (const [key, value] of Object.entries(currFlat)) {
    if (!prevFlat) {
      rows.push({ key, kind: 'same', after: value });
    } else if (!(key in prevFlat)) {
      rows.push({ key, kind: 'added', after: value });
      changedCount += 1;
    } else if (prevFlat[key] !== value) {
      rows.push({ key, kind: 'changed', before: prevFlat[key], after: value });
      changedCount += 1;
    } else {
      rows.push({ key, kind: 'same', before: value, after: value });
    }
  }

  if (prevFlat) {
    for (const [key, before] of Object.entries(prevFlat)) {
      if (!(key in currFlat)) {
        rows.push({ key, kind: 'removed', before });
        changedCount += 1;
      }
    }
  }

  return { rows, changedCount };
}
