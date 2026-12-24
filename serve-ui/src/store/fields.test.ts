import { describe, expect, test } from 'bun:test';
import { shallow } from 'zustand/vanilla/shallow';
import type { Job, TraceStep } from '../types';
import { canvasFields, popoverFields, stepFields, stepIndex, viewReportFields } from './fields';
import { currentGrid } from './grids';
import { currentPath } from './path';
import { currentJob, currentReport, currentRun } from './reports';
import { type AppState, initialState } from './state';

const step = (index: number, changes: TraceStep['changes']): TraceStep => ({
  index,
  initial: index === 0,
  action: { name: index ? 'tick' : 'Init', arguments: [] },
  changes,
});

/** A state that shows a trace of three steps over `a`, `b` and `c`. */
function traced(): AppState {
  const job: Job = {
    property: 'p',
    scenario: 'main',
    actual: 'Counterexample',
    matched: true,
    trace: {
      steps: [
        step(0, [
          { path: 'a', after: 0 },
          { path: 'b', after: 0 },
          { path: 'c', after: 0 },
        ]),
        step(1, [
          { path: 'a', before: 0, after: 1 },
          { path: 'b', before: 0, after: 1 },
        ]),
        step(2, [{ path: 'c', before: 0, after: 1 }]),
      ],
    },
  };
  return {
    ...initialState,
    runs: [{ id: 1, gen: 0, scope: '', report: { jobs: [job] } }],
    reportId: 1,
    jobIndex: 0,
  };
}

/** The same state with fields the canvas never reads changed. */
const elsewhere = (s: AppState): AppState => ({
  ...s,
  status: 'Step 1',
  busy: true,
  connection: 'Reconnecting',
  page: 7,
  agent: true,
  output: true,
  panel: false,
  gen: s.gen + 1,
  sources: 'other.talia',
  anchor: { left: 0, right: 1, top: 0, bottom: 1 },
});

describe('derived values used directly as selectors', () => {
  test('give the same object for the same state and for a change elsewhere', () => {
    const s = traced();
    const other = elsewhere(s);
    for (const derive of [currentReport, currentRun, currentJob, currentPath, currentGrid]) {
      const first = derive(s);
      expect(first).toBeTruthy();
      expect(derive(s)).toBe(first);
      expect(derive(other)).toBe(first);
    }
  });

  test('change when the report on show changes', () => {
    const s = traced();
    const none = { ...s, reportId: null };
    expect(currentReport(none)).toBeNull();
    expect(currentRun(none)).toBeNull();
    expect(currentJob(none)).toBeNull();
    expect(currentPath(none)).not.toBe(currentPath(s));
    expect(currentGrid(none)).toBeNull();
  });
});

describe('stepIndex', () => {
  test('is the last step without a step chosen, the chosen step with one, and -1 without a path', () => {
    const s = traced();
    expect(stepIndex(s)).toBe(2);
    expect(stepIndex(s)).toBe(stepIndex(s));
    expect(stepIndex({ ...s, step: 1 })).toBe(1);
    expect(stepIndex(initialState)).toBe(-1);
  });
});

describe('selectors for useShallow', () => {
  test('stepFields keeps its fields for a change elsewhere, and not for a new step', () => {
    const s = traced();
    expect(shallow(stepFields(s), stepFields(s))).toBe(true);
    expect(shallow(stepFields(s), stepFields(elsewhere(s)))).toBe(true);
    expect(shallow(stepFields(s), stepFields({ ...s, allArrows: true }))).toBe(true);
    expect(shallow(stepFields(s), stepFields({ ...s, step: 1 }))).toBe(false);
    expect(shallow(stepFields(s), stepFields({ ...s, jobIndex: null }))).toBe(false);
  });

  test('canvasFields ignores what the canvas does not draw', () => {
    const s = {
      ...traced(),
      model: { machines: [], actions: [], properties: [] } as unknown as AppState['model'],
    };
    expect(shallow(canvasFields(s), canvasFields(s))).toBe(true);
    expect(shallow(canvasFields(s), canvasFields({ ...elsewhere(s), gen: s.gen }))).toBe(true);
    // With a model on show, the diagnostics are in the error box, not on the canvas.
    const diagnostics = [{ message: 'bad', source: null }];
    expect(shallow(canvasFields(s), canvasFields({ ...s, diagnostics }))).toBe(true);
    for (const patch of [
      { gen: s.gen + 1 },
      { step: 1 },
      { selection: { kind: 'action', name: 'tick' } },
      { placed: { states: { x: 1, y: 2 } } },
      { moved: 'states' },
      { flow: 'down' },
      { allArrows: true },
      { views: [{ kind: 'timeline' }] },
      { hiddenMachines: ['busy'] },
      { scenario: 'other' },
      { model: null },
    ] as Partial<AppState>[]) {
      expect(shallow(canvasFields(s), canvasFields({ ...s, ...patch }))).toBe(false);
    }
  });

  test('canvasFields follows the diagnostics while there is no model', () => {
    const s = traced();
    const diagnostics = [{ message: 'bad', source: null }];
    expect(shallow(canvasFields(s), canvasFields({ ...s, diagnostics }))).toBe(false);
  });

  test('viewReportFields follows what the canvas draws and the page id', () => {
    const s = traced();
    expect(shallow(viewReportFields(s), viewReportFields({ ...s, status: 'Step 1' }))).toBe(true);
    expect(shallow(viewReportFields(s), viewReportFields({ ...s, busy: true }))).toBe(false);
    expect(shallow(viewReportFields(s), viewReportFields({ ...s, page: 3 }))).toBe(false);
    expect(shallow(viewReportFields(s), viewReportFields({ ...s, placed: { states: { x: 0, y: 0 } } }))).toBe(
      false,
    );
  });

  test('popoverFields is null while closed, and follows its content while open', () => {
    const s = traced();
    expect(popoverFields(s)).toBeNull();
    expect(popoverFields({ ...s, step: 1 })).toBeNull();
    const selection: AppState['selection'] = { kind: 'node', diagram: 'a', name: '1' };
    expect(popoverFields({ ...s, selection })).toBeNull();
    const open = { ...s, selection, anchor: { left: 0, right: 1, top: 0, bottom: 1 } };
    expect(shallow(popoverFields(open), popoverFields(open))).toBe(true);
    expect(shallow(popoverFields(open), popoverFields({ ...open, status: 'Step 1', busy: true }))).toBe(true);
    expect(shallow(popoverFields(open), popoverFields({ ...open, step: 1 }))).toBe(false);
    expect(shallow(popoverFields(open), popoverFields({ ...open, panel: false }))).toBe(false);
  });
});
