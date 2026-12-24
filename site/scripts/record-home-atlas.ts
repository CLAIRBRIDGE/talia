// Regenerate the model downloads and the static, checked data for the report.
// Run with TALIA_BIN=/path/to/talia bun scripts/record-home-atlas.ts from site/.
import { existsSync } from 'node:fs';
import { resolve } from 'node:path';
import type { Model, Job as WorkbenchJob } from '../../serve-ui/src/types';
import { GOAL_NAME, handshakeText } from '../lib/home-handshake-goal';

const site = resolve(import.meta.dir, '..');
const here = resolve(site, 'public/models');
const bin =
  process.env.TALIA_BIN ??
  ['release', 'debug'].map((kind) => resolve(site, '../target', kind, 'talia')).find(existsSync);
if (!bin) throw Error('Build the Talia binary before recording the home page.');
const tcp = resolve(site, 'lib/docs-models/tcp.tal');
const handshakeSource = handshakeText(await Bun.file(tcp).text());
const models = new Map([
  ['tcp', tcp],
  ['search', resolve(here, 'search.tal')],
  ['search-fixed', resolve(here, 'search-fixed.tal')],
  ['reserve', resolve(site, '../skills/talia-audit/models/reserve.tal')],
  ['reserve-fixed', resolve(site, '../skills/talia-audit/models/reserve-fixed.tal')],
  ['review', resolve(here, 'review.tal')],
  ['review-fixed', resolve(here, 'review-fixed.tal')],
  ['photos', resolve(here, 'photos.tal')],
  ['photos-fixed', resolve(here, 'photos-fixed.tal')],
]);
const reading = [];
for (const [folder, slug, title] of [
  ['GameOfLife', 'game-of-life', 'Conway’s Game of Life'],
  ['KeyValueStore', 'key-value-store', 'A key-value store'],
  ['MultiCarElevator', 'multi-car-elevator', 'A bank of elevators'],
] as const) {
  const path = resolve(site, '../examples/public/ports', folder, 'model.tal');
  models.set(slug, path);
  const source = await Bun.file(path).text();
  reading.push({ slug, title, lines: source.trimEnd().split('\n').length });
}
type State = { values: { name: string; value: string }[]; marks: string[] };
type Edge = { from: number; to: number; action: string };
function graph(model: string) {
  const file = models.get(model);
  if (!bin || !file) throw Error('Missing Talia binary or study: ' + model);
  const result = Bun.spawnSync([bin, 'view', file, '--graph', '--json', '--max-states', '5000']);
  if (result.exitCode) throw Error(result.stderr.toString());
  const {
    graph: { states, edges },
    properties,
  }: {
    graph: { states: State[]; edges: Edge[] };
    properties: { kind: string; name: string }[];
  } = JSON.parse(result.stdout.toString());
  // A reached goal also marks a state. Only a broken invariant is a failure.
  const invariants = new Set(properties.filter((p) => p.kind === 'invariant').map((p) => p.name));
  return {
    states: states.map((s) => ({
      ...Object.fromEntries(s.values.map((v) => [v.name, v.value])),
      failed: s.marks.some((name) => invariants.has(name)),
    })),
    edges: edges.map(({ from, to, action }) => [from, to, action] as const),
  };
}
// Each listing, graph and verdict comes from the same file.
async function photoModel(model: 'photos' | 'photos-fixed') {
  const file = models.get(model);
  if (!bin || !file) throw Error('Missing photo model');
  const result = Bun.spawnSync([bin, 'check', file, '--exact', '--json']);
  if (result.exitCode) throw Error(result.stderr.toString());
  type Job = {
    property: string;
    actual: string;
    states: number;
    transitions: number;
    trace: { steps: { action: { name: string } }[] } | null;
  };
  const { jobs }: { jobs: Job[] } = JSON.parse(result.stdout.toString());
  const job = jobs.find((j) => j.property === 'stays_deleted');
  if (!job) throw Error('Missing stays_deleted check in ' + model);
  return {
    ...graph(model),
    filename: model + '.tal',
    source: await Bun.file(file).text(),
    check: {
      verdict: job.actual,
      states: job.states,
      transitions: job.transitions,
      trace: job.trace?.steps.slice(1).map((step) => step.action.name),
    },
  };
}
// Give the Workbench renderer the checked trace for this exact revision of tcp.tal.
async function handshake() {
  const records: { text: string; view: Model; report: { jobs: WorkbenchJob[] } | null }[] = await Bun.file(
    resolve(site, 'lib/recorded/home-handshake.json'),
  ).json();
  const record = records.find((entry) => entry.text === handshakeSource);
  const job = record?.report?.jobs.find((entry) => entry.property === GOAL_NAME);
  if (!record || job?.actual !== 'Witness' || !job.trace?.steps.length) throw Error('Missing TCP handshake witness');
  // The sequence view needs lane keys and read/write sets, not the whole TCP diagram or action cards.
  const { actions, machines, state } = record.view;
  const model: Model = {
    machines: machines.map(({ state, map, domain, trivial }) => ({
      state,
      map,
      domain,
      trivial,
      nodes: [],
      edges: [],
    })),
    actions: actions.map(({ name, reads, writes }) => ({ name, reads, writes, card: [] })),
    state: state?.map(({ name, domain }) => ({ name, domain })),
    properties: [],
  };
  return { model, job };
}
const view = Bun.spawnSync([bin, 'view', tcp]);
if (view.exitCode) throw Error(view.stderr.toString());
const activeOpen = view.stdout
  .toString()
  .split('\n\n')
  .find((part) => part.trimStart().startsWith('active_open('));
if (!activeOpen) throw Error('Missing active_open in talia view output');
const data = {
  reading,
  activeOpen,
  handshake: await handshake(),
  search: graph('search'),
  searchFixed: graph('search-fixed'),
  stock: graph('reserve'),
  atomic: graph('reserve-fixed'),
  review: graph('review'),
  latest: graph('review-fixed'),
  photos: await photoModel('photos'),
  remember: await photoModel('photos-fixed'),
};

for (const [slug, file] of models) {
  const path = resolve(here, slug + '.tal');
  if (path !== file) await Bun.write(path, Bun.file(file));
}
await Bun.write(resolve(here, 'handshake.tal'), handshakeSource);
await Bun.write(resolve(site, 'components/home/atlas-data.json'), JSON.stringify(data, null, 2) + '\n');
