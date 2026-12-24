import { expect, test } from 'bun:test';
import { pipelineGraph as graph, pipelineModel as model } from '../fixtures/pipeline';
import { decisionFor, decisionSummary, filtersFor, projectGraph } from './decision';

test('only complete deterministic paths can be projected', () => {
  expect(projectGraph(graph)?.actions).toEqual(['start', 'finish']);
  for (const edges of [
    [...graph.edges, 0, 2, 0],
    [...graph.edges, 2, 0, 1],
    graph.edges.slice(3),
    graph.edges.slice(0, -3),
  ]) {
    expect(projectGraph({ ...graph, edges })).toBeUndefined();
  }
  expect(projectGraph({ ...graph, initial: [...graph.initial, 0] })).toBeUndefined();
  expect(decisionFor(model, { graph, jobs: [], stopped: 'timeout' })).toBeUndefined();
});

test('filters use complete paths, including correlations across a shared intermediate state', () => {
  const flow = decisionFor(model, { graph, jobs: [] });
  if (!flow) throw new Error('Expected decision data');
  const pins = filtersFor(flow, { origin: 'Remote', queue: 'Priority' });
  if (typeof pins === 'string') throw new Error(pins);
  const summary = decisionSummary(flow, pins);
  expect(summary.matching).toBe(1);
  expect(summary.fields.find((f) => f.name === 'accepted')?.labels).toEqual({ true: 0, false: 1 });
  expect(filtersFor(flow, { origin: 'Missing' })).toContain('Unknown value');
  expect(filtersFor(flow, { unknown: 'Missing' })).toContain('Unknown or ambiguous');
  const none = filtersFor(flow, { origin: 'Remote', accepted: 'true' });
  if (typeof none === 'string') throw new Error(none);
  expect(decisionSummary(flow, none).matching).toBe(0);
  expect(decisionFor(model, { decision_flow: projectGraph(graph), jobs: [] })).toEqual(flow);
});
