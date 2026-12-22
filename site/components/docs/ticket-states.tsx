import { recorded } from '@/lib/recorded';
import { flatGraph, show } from '@/lib/state-grid';
import type { CheckGraph } from '@/lib/talia-core';
import { type Stage, type State, type TicketData, TicketGrid, type TraceStep } from './ticket-grid';

/* Every reachable state of a ticket model on docs/learn/why-talia.mdx and hidden-assumptions.mdx, from the check that
   scripts/record-talia.ts recorded for lib/docs-models/<model>.tal: the counts, the verdict of one_sale, the edges of
   the state graph and, when one_sale fails, its trace. `just site-check` fails when the engine gives other output. */

const FILES = { race: 'tickets', joined: 'tickets_joined', fixed: 'tickets_fixed' } as const;
// The rows and columns, so that every step goes to a neighbouring cell; a model shows the stages it has.
const ORDER: Stage[] = ['Refused', 'Browsing', 'Checked', 'Bought'];

type Job = {
  property: string;
  expected: string;
  actual: string;
  matched: boolean | null;
  states: number;
  transitions: number;
  trace?: {
    steps: {
      action: { name: string; arguments?: { value: unknown }[] };
      changes: { path: string; before: unknown; after: unknown }[];
    }[];
  } | null;
};

export function TicketStates({ model }: { model: keyof typeof FILES }) {
  return <TicketGrid {...ticketData(FILES[model])} />;
}

export function ticketData(file: (typeof FILES)[keyof typeof FILES]): TicketData {
  const report = recorded(`docs-${file}`)[0].report as { jobs: Job[]; graph?: CheckGraph } | null;
  if (!report?.graph) throw new Error(`lib/recorded/docs-${file}.json has no check with a graph`);
  const job = report.jobs.find((j) => j.property === 'one_sale');
  if (!job) throw new Error(`the check of ${file}.tal has no job one_sale`);
  const graph = flatGraph(report.graph);
  const stateOf = (id: string): State => {
    const flat = graph.byId.get(id)?.flat ?? {};
    return [flat['stage[1]'] as Stage, flat['stage[2]'] as Stage];
  };
  const edges = graph.edges.map((e): [State, State] => [stateOf(e.from), stateOf(e.to)]);
  const present = new Set(edges.flat(2));
  const good = job.matched === true && job.actual === 'Holds';
  return {
    stages: ORDER.filter((s) => present.has(s)),
    states: job.states,
    counts: `${job.states} states, ${job.transitions} transitions`,
    verdict: {
      good,
      text: good ? `${job.property} holds` : `${job.property}: expected ${job.expected}, got ${job.actual}`,
    },
    edges,
    trace: job.matched === false ? traceOf(job) : [],
  };
}

function traceOf(job: Job): TraceStep[] {
  const stage: Record<string, Stage> = {};
  return (job.trace?.steps ?? []).map((step) => {
    for (const c of step.changes) {
      if (c.path === 'stage') {
        for (const e of (c.after as { map: { key: unknown; value: Stage }[] }).map) stage[String(e.key)] = e.value;
      } else if (c.path.startsWith('stage[')) stage[c.path.slice(6, -1)] = c.after as Stage;
    }
    const args = step.action.arguments ?? [];
    return {
      action: args.length ? `${step.action.name}(${args.map((a) => show(a.value)).join(', ')})` : step.action.name,
      changes: step.changes.map((c) =>
        c.before === null || c.before === undefined
          ? `${c.path}: ${show(c.after)}`
          : `${c.path}: ${show(c.before)} → ${show(c.after)}`,
      ),
      state: [stage['1'], stage['2']] as State,
    };
  });
}
