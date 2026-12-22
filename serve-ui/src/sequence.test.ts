import { describe, expect, test } from 'bun:test';
import paths from '../fixtures/sequence-paths.json';
import { formatValue } from './format';
import { buildSequence, type Sequence, type SequenceStep } from './sequence';
import type { Change, Machine, ModelAction, Value } from './types';
import { parseKey, splitPath } from './walk';

/* Fixed paths of the examples (fixtures/sequence-paths.json): the first steps of a talia serve walk that show the
   lane fault of each example, cut to the machine variables, and two whole witnesses of `talia check --json`. */

type Fixture = (typeof paths)[number];

function chart(name: string): { sequence: Sequence; fixture: Fixture } {
  const fixture = paths.find((item) => item.name === name) as Fixture;
  const initial = new Map(fixture.initial.map((item) => [item.name, item.value as Value]));
  const steps = fixture.steps.map((step) => {
    const args = step.arguments.map((item) => formatValue(item.value as Value));
    return {
      label: args.length ? `${step.action}(${args.join(', ')})` : step.action,
      action: step.action,
      args,
      changes: step.changes as Change[],
    };
  });
  const machines = fixture.machines.map((machine) => ({ ...machine, nodes: [], edges: [] })) as Machine[];
  const sequence = buildSequence(machines, initial, steps, fixture.actions as ModelAction[]);
  if (!sequence) throw new Error(`no chart for ${name}`);
  return { sequence, fixture };
}

const laneName = (sequence: Sequence, lane: number | null) =>
  lane === null ? null : `${sequence.lanes[lane]?.variable}[${sequence.lanes[lane]?.id}]`;

/** Every change of a machine at a key is drawn on the lane of that machine and key, and on no other. */
function statesOnOwnLanes(name: string) {
  const { sequence, fixture } = chart(name);
  const machines = new Set(fixture.machines.map((machine) => machine.state));
  fixture.steps.forEach((step, index) => {
    const row = sequence.rows[index] as Sequence['rows'][number];
    const own = step.changes.flatMap((change) => {
      const split = splitPath(change.path);
      if (!split || !machines.has(split.name)) return [];
      const key =
        split.keys.length === 1 ? formatValue(parseKey(split.keys[0] as string) as Value) : split.name;
      return [`${split.name}[${key}]`];
    });
    const drawn = row.states.map((state) => {
      const lane = sequence.lanes[state.lane] as Sequence['lanes'][number];
      return `${lane.variable}[${lane.keyed ? lane.id : lane.variable}]`;
    });
    expect(drawn.sort()).toEqual(own.sort());
  });
}

describe('sequence lanes', () => {
  for (const name of [
    'GermanProtocol, model',
    'GermanProtocol, control',
    'GermanProtocol, mc_german_control',
    'chang_roberts, model',
    'tcp handshake witness',
    'two-phase commit witness',
    'bosco, model',
    'paxos_commit, model',
  ]) {
    test(`${name}: each state is drawn on the lane of its own machine and key`, () => statesOnOwnLanes(name));
  }

  test('two machines over the same keys have a lane each, and a change goes to its own', () => {
    const { sequence } = chart('GermanProtocol, control');
    const ids = sequence.lanes.map((lane) => `${lane.variable}[${lane.id}]`);
    expect(ids.filter((id) => id.endsWith('[N1]'))).toEqual([
      'cache[N1]',
      'chan1[N1]',
      'chan2[N1]',
      'chan3[N1]',
    ]);
    const row = sequence.rows[0] as Sequence['rows'][number];
    expect(row.states.map((state) => laneName(sequence, state.lane))).toEqual(['chan1[N1]']);
    expect(laneName(sequence, row.actor)).toBe('chan1[N1]');
  });

  test('pc and status of one process are two lanes (chang_roberts)', () => {
    const { sequence } = chart('chang_roberts, model');
    const row = sequence.rows[0] as Sequence['rows'][number];
    expect(row.states.map((state) => laneName(sequence, state.lane))).toEqual(['pc[2]']);
  });

  test('a step that only names a lane, and touches nothing of it, is taken by no lane', () => {
    const { sequence, fixture } = chart('two-phase commit witness');
    const actors = fixture.steps.map((step, index) => [
      step.action,
      laneName(sequence, (sequence.rows[index] as Sequence['rows'][number]).actor),
    ]);
    // tm_rcv_prepared(R1) changes tm_prepared, a set: it neither reads nor writes rm_state.
    for (const [action, actor] of actors) {
      if (action === 'tm_rcv_prepared') expect(actor).toBeNull();
      if (action === 'tm_commit') expect(actor).toBe('tm_state[tm_state]');
      if (action?.startsWith('rm_')) expect(actor).toMatch(/^rm_state\[R\d\]$/);
    }
    expect(actors.filter(([action]) => action === 'tm_rcv_prepared')).toHaveLength(3);
  });

  test("a process's own step that changes nothing stays on its lane (bosco only_receive)", () => {
    const { sequence, fixture } = chart('bosco, model');
    const last = fixture.steps.length - 1;
    expect(fixture.steps[last]?.action).toBe('only_receive');
    expect(fixture.steps[last]?.changes).toEqual([]);
    // only_receive(self, r) writes rcvd, a map over the same keys as pc: the step is process 2's.
    expect(laneName(sequence, (sequence.rows[last] as Sequence['rows'][number]).actor)).toBe('pc[2]');
  });

  test("a leader's step that names a participant is on no participant's lane (paxos_commit phase1a)", () => {
    const { sequence, fixture } = chart('paxos_commit, model');
    const last = fixture.steps.length - 1;
    expect(fixture.steps[last]?.action).toBe('phase1a');
    // phase1a(bal, rm) writes only msgs: rm is the instance, not the actor.
    expect((sequence.rows[last] as Sequence['rows'][number]).actor).toBeNull();
  });

  test('a map over rounds 1..3 is not kept for processes 1..3, though its keys print the same', () => {
    const keys = (value: Value) => ({ map: [1, 2, 3].map((key) => ({ key, value })) }) as Value;
    const machines = [{ state: 'pc', domain: 'procs', map: true, nodes: [], edges: [] }] as Machine[];
    const variables = [
      { name: 'pc', domain: 'procs' },
      { name: 'votes', domain: 'rounds' },
      { name: 'rcvd', domain: 'procs' },
    ];
    const initial = new Map<string, Value>([
      ['pc', keys('Idle')],
      ['votes', keys(0)],
      ['rcvd', keys(0)],
    ]);
    const actions = [
      { name: 'tally', reads: ['votes'], writes: ['votes'], card: [] },
      { name: 'take', reads: [], writes: ['rcvd'], card: [] },
    ] as ModelAction[];
    const steps = [
      { label: 'tally(1)', action: 'tally', args: ['1'], changes: [] },
      {
        label: 'tally(1)',
        action: 'tally',
        args: ['1'],
        changes: [{ path: 'votes[1]', before: 0, after: 1 }],
      },
      { label: 'take(2)', action: 'take', args: ['2'], changes: [] },
    ] as SequenceStep[];
    const sequence = buildSequence(machines, initial, steps, actions, variables) as Sequence;
    expect(sequence.rows.map((row) => laneName(sequence, row.actor))).toEqual([null, null, 'pc[2]']);
  });

  test('the TCP handshake keeps its three messages and its lanes', () => {
    const { sequence } = chart('tcp handshake witness');
    expect(sequence.lanes.map((lane) => lane.id)).toEqual(['A', 'B']);
    expect(sequence.messages).toEqual([
      { from: 0, fromRow: 1, to: 1, toRow: 3, label: 'Syn' },
      { from: 1, fromRow: 3, to: 0, toRow: 4, label: 'SynAck' },
      { from: 0, fromRow: 4, to: 1, toRow: 5, label: 'Ack' },
    ]);
    expect(sequence.rows.map((row) => laneName(sequence, row.actor))).toEqual([
      'connstate[A]',
      'connstate[B]',
      'connstate[B]',
      'connstate[A]',
      'connstate[B]',
    ]);
  });
});
