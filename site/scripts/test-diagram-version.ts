// Checks that a diagram whose layout cannot be read shows a message in its place and does not throw: an engine of
// another version (an old talia.wasm in a cache after a deploy answers in version 1) or a refused request. React
// removes the whole page when a render throws and no boundary catches it, so a throw here would blank the page.
//
// Usage: bun scripts/test-diagram-version.ts   (part of `bun run verify`)
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { createElement } from 'react';
import { renderToStaticMarkup } from 'react-dom/server';
import { MachineDiagram } from '../components/machine-diagram';
import { fromView, type ViewV1 } from '../lib/model-view';

const view = JSON.parse(
  readFileSync(fileURLToPath(new URL('fixtures/any-target.view.json', import.meta.url)), 'utf8'),
) as ViewV1;
const machine = fromView(view, 'abstract.tal', '').machines[0];

const answers: [string, string, RegExp][] = [
  ['an engine of version 1', 'size 3000 1200 0 1\nnode 160 160 1000 520\n', /another version \(version 1\)/],
  ['an engine of version 3', 'v 3\nsize 3000 1200 0 1 0\n', /another version \(v 3\)/],
  ['a refused request', 'v 2\nerror 3 the width is -5; it must be from 0 to 100000\n', /refused the request at line 3/],
];
for (const [what, answer, reason] of answers) {
  const every = new Proxy({} as Record<string, string>, { get: () => answer });
  for (const vertical of [false, true]) {
    let html = '';
    assert.doesNotThrow(() => {
      html = renderToStaticMarkup(
        createElement(MachineDiagram, {
          machine,
          active: null,
          pinned: null,
          activeNode: null,
          hint: null,
          onPin: () => {},
          onFocus: () => {},
          vertical,
          layouts: every,
        }),
      );
    }, `${what}: the diagram throws`);
    assert.match(html, /The diagram could not be drawn: /, `${what}: no message in the diagram's place`);
    assert.match(html, reason, `${what}: the message does not say why`);
    assert.doesNotMatch(html, /<svg/, `${what}: a drawing from an answer that cannot be read`);
  }
}

console.log('diagram version: an answer that cannot be read shows a message and does not throw');
