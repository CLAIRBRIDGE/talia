import { readFileSync } from 'node:fs';
import path from 'node:path';
import type { CheckGraph, CheckJob, CheckReport } from '@/lib/talia-core';
import {
  type GraphTransition,
  type LeaseStateNode,
  type LockStateNode,
  type OwnerKey,
  RefinementGraphs,
  type RefinementGraphsData,
} from './refinement-graphs';

/* Explored state graphs of `lock.tal` and `lease_lock.tal` for `docs/reference/modules-and-refinement.md`,
   read straight from `lib/docs-models/refinement/recorded.json` (recorded by `scripts/record-talia.ts` from
   `talia check --json --deterministic --exact --graph`). */

type RecordedRefinement = {
  lock: CheckReport;
  lease_lock: CheckReport;
  refinement_owners?: Record<string, OwnerKey>;
};

function decodeOption(graph: CheckGraph, row: (number | null)[], variableIndex: number): OwnerKey {
  for (let i = 0; i < graph.paths.length; i++) {
    if (graph.paths[i].variable !== variableIndex || row[i] === null) continue;
    const p = graph.paths[i];
    const val = graph.values[i][row[i] as number];
    if (p.steps.length === 0) {
      if (val && typeof val === 'object' && 'record' in val && (val as { record: string }).record === 'None')
        return 'None';
    } else if ('record' in p.steps[0] && p.steps[0].record === 'Some') {
      return `Some(${String(val)})` as OwnerKey;
    }
  }
  throw new Error('Could not decode Option(Int) value from recorded state graph');
}

function decodeInt(graph: CheckGraph, row: (number | null)[], variableIndex: number): number {
  const pathIndex = graph.paths.findIndex((p) => p.variable === variableIndex && p.steps.length === 0);
  if (pathIndex < 0 || row[pathIndex] === null) throw new Error('Could not decode Int value from recorded state graph');
  return Number(graph.values[pathIndex][row[pathIndex] as number]);
}

function shortAction(name: string): string {
  const dot = name.lastIndexOf('.');
  return dot >= 0 ? name.slice(dot + 1) : name;
}

function collapseEdges(graph: CheckGraph, ownerOf: (id: number) => OwnerKey): GraphTransition[] {
  const byPair = new Map<string, GraphTransition>();
  for (let i = 0; i + 2 < graph.edges.length; i += 3) {
    const from = graph.edges[i];
    const to = graph.edges[i + 1];
    const action = shortAction(graph.actions[graph.edges[i + 2]].action);
    const key = `${from}->${to}`;
    const existing = byPair.get(key);
    if (existing) {
      if (!existing.actions.includes(action)) existing.actions.push(action);
    } else {
      byPair.set(key, { from, to, actions: [action], internal: ownerOf(from) === ownerOf(to) });
    }
  }
  return [...byPair.values()];
}

function loadRefinementData(): RefinementGraphsData {
  const raw = JSON.parse(
    readFileSync(path.join(process.cwd(), 'lib/docs-models/refinement/recorded.json'), 'utf8'),
  ) as RecordedRefinement;

  const lockGraph = raw.lock.graph;
  const leaseGraph = raw.lease_lock.graph;
  if (!lockGraph || !leaseGraph) throw new Error('refinement/recorded.json is missing a recorded state graph');

  const lockJob = raw.lock.jobs[0] as CheckJob | undefined;
  const refJob = raw.lease_lock.jobs.find((j) => j.property === 'spec_lock.main');
  if (!lockJob || !refJob) throw new Error('refinement/recorded.json is missing expected check jobs');

  const lockInitial = new Set(lockGraph.initial);
  const lockOwnerVar = lockGraph.variables.indexOf('owner');
  const lockStates: LockStateNode[] = lockGraph.states.map((row, id) => ({
    id,
    owner: decodeOption(lockGraph, row, lockOwnerVar),
    initial: lockInitial.has(id),
  }));
  const lockOwnerOf = (id: number) => lockStates[id].owner;
  const lockEdges = collapseEdges(lockGraph, lockOwnerOf);

  const refinementOwners = raw.refinement_owners;
  if (!refinementOwners) throw new Error('refinement/recorded.json is missing recorded refinement_owners');

  const leaseInitial = new Set(leaseGraph.initial);
  const holderVar = leaseGraph.variables.indexOf('holder');
  const ttlVar = leaseGraph.variables.indexOf('ttl');
  const leaseStates: LeaseStateNode[] = leaseGraph.states.map((row, id) => {
    const holder = decodeOption(leaseGraph, row, holderVar);
    const ttl = decodeInt(leaseGraph, row, ttlVar);
    const owner = refinementOwners[`${holder}|${ttl}`];
    if (!owner) throw new Error(`refinement/recorded.json has no recorded owner for (${holder}, ttl=${ttl})`);
    return { id, holder, ttl, owner, initial: leaseInitial.has(id) };
  });
  const leaseOwnerOf = (id: number) => leaseStates[id].owner;
  const leaseEdges = collapseEdges(leaseGraph, leaseOwnerOf);

  const good = refJob.matched === true && refJob.actual === 'Holds';

  return {
    lock: {
      states: lockStates,
      edges: lockEdges,
      counts: `${lockJob.states} states, ${lockJob.transitions} transitions`,
    },
    leaseLock: {
      states: leaseStates,
      edges: leaseEdges,
      counts: `${refJob.states} states, ${refJob.transitions} transitions`,
      verdict: {
        good,
        text: good ? `${refJob.property} holds` : `${refJob.property}: ${refJob.actual}`,
      },
    },
  };
}

export function RefinementStatesFigure() {
  const data = loadRefinementData();
  return (
    <figure className="not-prose my-8">
      <RefinementGraphs {...data} />
      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 2.</span> Explored state graphs from{' '}
        <code className="t-mono text-[0.9em]">talia check --graph</code>. The graph of{' '}
        <code className="t-mono text-[0.9em]">lock.tal</code> (
        <code className="t-mono text-[0.9em]">clients = {'{1, 2}'}</code>: {data.lock.counts}) allows transitions only
        through <code className="t-mono text-[0.9em]">None</code>. The graph of{' '}
        <code className="t-mono text-[0.9em]">lease_lock.tal</code> ({data.leaseLock.counts}) is grouped by{' '}
        <code className="t-mono text-[0.9em]">maps</code>: dashed arrows stay inside one{' '}
        <code className="t-mono text-[0.9em]">owner</code> band (internal steps), solid arrows cross bands along edges{' '}
        <code className="t-mono text-[0.9em]">lock.tal</code> allows, and no edge jumps directly between{' '}
        <code className="t-mono text-[0.9em]">Some(1)</code> and <code className="t-mono text-[0.9em]">Some(2)</code>.
      </figcaption>
    </figure>
  );
}
