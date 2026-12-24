'use client';

import { type SyntheticEvent, useState } from 'react';
import { sequenceContent, sequenceOf } from '../../../serve-ui/src/components/Sequence';
import { StateGraphBodySvg } from '../../../serve-ui/src/components/StateGraph';
import { drawGrid } from '../../../serve-ui/src/components/States';
import { buildGrid } from '../../../serve-ui/src/grid';
import { useActiveSheetReadout } from '../../../serve-ui/src/sheetReadout';
import { buildTraceOverlay, layoutStateGraph } from '../../../serve-ui/src/stateGraph';
import { type AppState, initialState, type Walk } from '../../../serve-ui/src/store/state';
import type { Job } from '../../../serve-ui/src/types';
import data from './atlas-data.json';

// The Workbench reads only the actions, machines and variables for a sequence.
const witness: AppState = {
  ...initialState,
  model: data.handshake.model,
  reportId: 'preview',
  preview: { jobs: [data.handshake.job as Job] },
  jobIndex: 0,
  views: [{ kind: 'sequence' }],
};

export function Handshake() {
  const [step, setStep] = useState(4);
  const sequence = sequenceOf(witness);
  const { box, body } = sequenceContent({ ...witness, step });
  if (!box || !sequence) throw new Error('The TCP witness has no sequence diagram.');
  const { rows, messages, lanes } = sequence;
  const row = rows[step - 1];
  const exchange = messages
    .filter((m) => m.toRow !== null)
    .map((m) => `${lanes[m.from].id} sends ${m.label} to ${lanes[m.to].id}`)
    .join(', ');
  const summary = `TCP handshake in ${rows.length} steps between ${lanes.map((lane) => lane.id).join(' and ')}: ${exchange}.`;

  function select(event: SyntheticEvent) {
    const target = (event.target as Element).closest<SVGGElement>('.sq-row');
    if (!target) return;
    event.preventDefault();
    setStep(Number(target.dataset.step));
  }

  return (
    <>
      {/* biome-ignore lint/a11y/useSemanticElements: the SVG contains selectable Workbench rows */}
      <svg
        role="group"
        aria-label={summary}
        viewBox={`0 0 ${box.w} ${box.h}`}
        onClick={select}
        onKeyDown={(event) => {
          if (event.key === 'Enter' || event.key === ' ') select(event);
        }}
      >
        {body}
      </svg>
      <output>{[step, row?.label ?? 'Initial state', ...(row?.notes ?? [])].join(' · ')}</output>
    </>
  );
}

export const actions = {
  go_offline: 'Go offline',
  delete_in_cloud: 'Delete in cloud',
  reconnect: 'Reconnect',
  sync: 'Sync',
};
export type PhotoAction = keyof typeof actions;
export type Edge = [from: number, to: number, action: PhotoAction];
export const trace = data.photos.check.trace as PhotoAction[];

// Follow the same actions in both recordings. The last sync lands in a different state.
function photoPath(graph: typeof data.photos | typeof data.remember) {
  const edges = graph.edges as Edge[];
  const sequence = [0];
  for (const action of trace) {
    const edge = edges.find(([from, , name]) => from === sequence.at(-1) && action === name);
    if (!edge) throw new Error(`Missing ${action} in ${graph.filename}`);
    sequence.push(edge[1]);
  }
  const states = graph.states.map((state, id) => ({
    id,
    initial: id === 0,
    values: {
      online: state.online === 'True',
      phone: state.phone === 'True',
      cloud: state.cloud === 'True',
      ...('tombstone' in state ? { tombstone: state.tombstone === 'True' } : {}),
      deleted: state.deleted === 'True',
    },
  }));
  const layout = layoutStateGraph({ states, edges, state_count: states.length, bytes: 0, limit_bytes: 0 });
  const overlay = buildTraceOverlay({ job: 'stays_deleted', states: sequence });
  return { ...graph, sequence, edges, layout, overlay };
}

export const photos = photoPath(data.photos);
export const remember = photoPath(data.remember);

export function PhotoGraph({ fixed, step, select }: { fixed: boolean; step: number; select: (n: number) => void }) {
  const { layout, overlay, sequence } = fixed ? remember : photos;
  const readout = useActiveSheetReadout();

  function pick(event: SyntheticEvent) {
    const target = (event.target as Element).closest<SVGGElement>('[data-sg-state]');
    if (!target) return;
    const index = sequence.indexOf(Number(target.dataset.sgState));
    if (index >= 0) select(index);
  }
  return (
    <>
      {/* biome-ignore lint/a11y/useSemanticElements: The interactive SVG groups states and arrows. */}
      <svg
        viewBox={`0 0 ${layout.bodyW} ${layout.bodyH}`}
        role="group"
        aria-label="Workbench state graph for the photo library"
        onClickCapture={pick}
        onKeyDownCapture={(event) => {
          if (event.key === 'Enter' || event.key === ' ') pick(event);
        }}
      >
        <StateGraphBodySvg
          key={String(fixed)}
          layout={layout}
          overlay={overlay}
          activeTraceStep={step}
          traceTone="info"
          canScrubTrace={false}
          runId={fixed ? 2 : 1}
          y={0}
          markerBase="photo-graph"
        />
      </svg>
      <div className="graph-readout">
        {readout || 'Select a state or arrow to inspect it. Gold traces the five steps.'}
      </div>
    </>
  );
}

// Keep the Workbench grid on the two copies, independent of the route taken.
const states = data.photos.states.map(({ failed: _, ...flat }, i) => ({ id: String(i), initial: i === 0, flat }));
const byId = new Map(states.map((state) => [state.id, state]));
const edges = photos.edges.map(([from, to, action]) => ({ from: String(from), to: String(to), action }));
const grid = buildGrid({ states, edges, byId }, 'phone', 'cloud');
const walkStates = new Map(
  states.map(({ id, flat }) => [id, { id, values: Object.entries(flat).map(([name, value]) => ({ name, value })) }]),
);

export function PhotoGrid({ ids }: { ids: number[] }) {
  const [selected, setSelected] = useState<string | null>(null);
  const history = ids.map((id, i) => {
    const action = photos.edges.find(([from, to]) => from === ids[i - 1] && to === id)?.[2] ?? null;
    return { id: String(id), action, args: [], changes: [], label: action ?? 'init' };
  });
  const current = history[history.length - 1];
  const active = ids[ids.length - 1];
  const walk: Walk = {
    scenario: '',
    states: walkStates,
    history,
    failing: photos.states[active].failed ? current.id : null,
    transitions: [],
  };
  const key = selected ?? grid.cellOf(states[active].flat);
  const cell = grid.cells.find((item) => item.key === key);
  if (!cell) throw new Error('Missing photo grid cell');
  const values = { phone: grid.cols[cell.col], cloud: grid.rows[cell.row] };
  const { box, body } = drawGrid(
    { ...initialState, walk, selection: { kind: 'cell', facet: 0, key, values } },
    grid,
    0,
    false,
    false,
  );

  function pick(event: SyntheticEvent) {
    const target = (event.target as Element).closest<SVGGElement>('[data-sel]');
    if (!target?.dataset.sel) return;
    event.preventDefault();
    const key = target.dataset.sel.slice('cell:0:'.length);
    setSelected((current) => (key === current ? null : key));
  }

  return (
    <div className="photo-grid">
      {/* biome-ignore lint/a11y/useSemanticElements: the SVG contains selectable Workbench cells */}
      <svg
        viewBox={`0 0 ${box.w} ${box.h}`}
        role="group"
        aria-label="State grid of phone and cloud"
        onClick={pick}
        onKeyDown={(event) => {
          if (event.key === 'Enter' || event.key === ' ') pick(event);
          if (event.key === 'Escape') setSelected(null);
        }}
      >
        {body}
      </svg>
      <output>
        {selected ? `${cell.count} states` : current.label} · phone = {values.phone}, cloud = {values.cloud}
      </output>
    </div>
  );
}
