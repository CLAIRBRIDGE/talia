import { readFileSync } from 'node:fs';
import path from 'node:path';
import { formatValue } from '../../serve-ui/src/format';
import { buildSequence, type Sequence } from '../../serve-ui/src/sequence';
import type { Machine, ModelAction, StateVariable, TraceStep } from '../../serve-ui/src/types';
import { GOAL_NAME, HANDSHAKE_FILE, handshakeText } from './home-handshake-goal';

/* The run of the home page's Figure 2: the TCP model with one goal, checked by `talia check`, and the chart of the
   witness. The chart is derived by the workbench's own code (serve-ui/src/sequence.ts), so the page and the workbench
   show the same lanes and messages for a run.

   The record is lib/recorded/home-handshake.json; lib/home-handshake-goal.ts says what is checked and how. This file
   reads the record, so only the server may import it. */

/** What the page draws: the chart, and the label of each column (column 0 is the first state). */
export type HandshakeChart = { sequence: Sequence; labels: string[] };

type Job = { property: string; actual: string; trace?: { steps: TraceStep[] } | null };
type Raw = {
  text: string;
  view: { machines: Machine[]; actions: ModelAction[]; state?: StateVariable[] };
  report: { jobs: Job[] } | null;
};

/** The chart of the recorded witness. A record that is missing, or that holds no witness, stops the build. */
export function handshakeChart(tcp: string): HandshakeChart {
  const file = path.join(process.cwd(), 'lib/recorded/home-handshake.json');
  const record = (JSON.parse(readFileSync(file, 'utf8')) as Raw[]).find((r) => r.text === handshakeText(tcp));
  if (!record) throw new Error('The handshake of the home page has no recorded check. Run: bun run talia:record');
  const job = record.report?.jobs.find((j) => j.property === GOAL_NAME);
  const steps = job?.trace?.steps;
  if (job?.actual !== 'Witness' || !steps?.length)
    throw new Error(`The recorded check of ${HANDSHAKE_FILE} gives no witness of ${GOAL_NAME}`);
  const name = (s: TraceStep) =>
    s.action.arguments.length
      ? `${s.action.name}(${s.action.arguments.map((a) => formatValue(a.value)).join(', ')})`
      : s.action.name;
  // As the workbench does it (serve-ui/src/components/Sequence.tsx, sequenceOf): the first step sets each variable.
  const initial = new Map(steps[0].changes.map((c) => [c.path, c.after]));
  const sequence = buildSequence(
    record.view.machines.filter((m) => !m.trivial),
    initial,
    steps.slice(1).map((s) => ({
      label: name(s),
      action: s.action.name,
      args: s.action.arguments.map((a) => formatValue(a.value)),
      changes: s.changes,
    })),
    record.view.actions,
    record.view.state,
  );
  if (!sequence) throw new Error(`The witness of ${GOAL_NAME} has fewer than two lanes: no chart`);
  return { sequence, labels: steps.map(name) };
}
