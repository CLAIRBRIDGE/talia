// Checks that each arrow of a machine reaches the layout engine with both of its ends. The engine drops a line that
// it cannot read, and the page matches the engine's output rows to the arrows by position, so one dropped arrow gives
// the later arrows the wrong curves.
//
// Usage: bun scripts/test-diagram-input.ts   (part of `bun run verify`)
//
// fixtures/any-target.view.json is the output of `talia view --json abstract.tal` in
// tests/fixtures/refinement/symmetric_enum (Talia 1.0.0-beta.1): the action `take` sets the state to a computed
// value, so its arrow ends in `any`, and the view lists no `any` box.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { engineInput, machineFor } from '../lib/diagram-layout';
import { fromView, type ViewV1 } from '../lib/model-view';

const view = JSON.parse(
  readFileSync(fileURLToPath(new URL('fixtures/any-target.view.json', import.meta.url)), 'utf8'),
) as ViewV1;
assert.ok(
  view.machines[0].nodes.every((n) => n.kind !== 'any') && view.machines[0].edges.some((e) => e.to.kind === 'any'),
  'the fixture has an arrow to `any` and no `any` box',
);

const machine = fromView(view, 'abstract.tal', '').machines[0];
assert.ok(
  machine.nodes.some((n) => n.any),
  'the machine has the `any` box that its arrow ends in',
);
for (const vertical of [false, true]) {
  for (const withDot of [false, true]) {
    const drawn = machineFor(machine, vertical);
    const lines = engineInput(drawn, vertical, withDot).split('\n');
    const edges = lines.filter((l) => l.startsWith('edge '));
    const states = lines.filter((l) => l.startsWith('node ')).length;
    const starts = withDot ? drawn.nodes.filter((n) => n.initial).length : 0;
    assert.equal(edges.length, drawn.edges.length + starts, 'one line for each arrow');
    for (const l of edges) {
      const [, from, to] = l.split(' ');
      assert.match(`${from} ${to}`, /^\d+ \d+$/, `both ends of "${l}" are states`);
      assert.ok(Number(from) < states && Number(to) < states, `both ends of "${l}" are among the ${states} states`);
    }
  }
}

// An arrow to a state that the machine does not have stops with its name, and does not reach the engine.
const broken = { ...machine, edges: [...machine.edges, { ...machine.edges[0], to: 'NoSuchState' }] };
assert.throws(() => engineInput(broken, false), /NoSuchState/);

console.log('diagram input: each arrow reaches the layout engine with both ends');
