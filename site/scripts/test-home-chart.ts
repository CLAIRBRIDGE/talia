// Checks the chart of the home page's Figure 2: for the recorded witness of the handshake, the workbench's derivation
// (serve-ui/src/sequence.ts, through lib/home-handshake.ts) gives the two peers as lanes and the three messages of the
// handshake, each from its sender's step to its receiver's step. The page draws exactly what this returns.
//
// Usage: bun scripts/test-home-chart.ts   (from site/; part of `bun run verify`)
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { handshakeChart } from '../lib/home-handshake';

const { sequence, labels } = handshakeChart(readFileSync('lib/docs-models/tcp.tal', 'utf8'));
assert.deepEqual(
  sequence.lanes.map((l) => [l.variable, l.id, l.first]),
  [
    ['connstate', 'A', 'Closed'],
    ['connstate', 'B', 'Closed'],
  ],
);
assert.deepEqual(labels, [
  'init',
  'active_open(A, B)',
  'passive_open(B, A)',
  'listen(B, A)',
  'syn_sent(A, B)',
  'syn_received(B, A)',
]);
const [A, B] = [0, 1];
assert.deepEqual(sequence.messages, [
  { from: A, fromRow: 1, to: B, toRow: 3, label: 'Syn' },
  { from: B, fromRow: 3, to: A, toRow: 4, label: 'SynAck' },
  { from: A, fromRow: 4, to: B, toRow: 5, label: 'Ack' },
]);
assert.deepEqual(
  sequence.rows.map((r) => r.states.map((s) => [s.lane, s.value])),
  [[[A, 'SynSent']], [[B, 'Listen']], [[B, 'SynReceived']], [[A, 'Established']], [[B, 'Established']]],
);
console.log('The chart of the handshake has 2 lanes, 5 steps and the messages Syn, SynAck and Ack.');
