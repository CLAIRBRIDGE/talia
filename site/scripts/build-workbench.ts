/// <reference types="bun" />
// Static, self-contained Workbench document for the two checked examples.
// Keep the canvas's global styles and shortcuts isolated from the Next app.
import { resolve } from 'node:path';
import { drawModel } from '../../serve-ui/src/layout';
import { type Recording, recordedSteps, type Walks } from '../../serve-ui/src/recording';

const site = resolve(import.meta.dir, '..');
const ui = resolve(site, '../serve-ui/src');
const output = resolve(site, 'public/workbench/example');

const result = await Bun.build({
  entrypoints: [resolve(ui, 'example.ts')],
  outdir: output,
  target: 'browser',
  format: 'esm',
  minify: true,
  define: { 'process.env.NODE_ENV': '"production"' },
  plugins: [
    {
      name: 'site-dependencies',
      setup(builder) {
        builder.onResolve({ filter: /^(react|react-dom|zustand|@base-ui\/react)(\/.*)?$/ }, ({ path }) => ({
          path: Bun.resolveSync(path, site),
        }));
      },
    },
  ],
});
if (!result.success) throw new AggregateError(result.logs, 'Workbench build failed');
for (const name of ['schibsted-grotesk-latin.woff2', 'jetbrains-mono-latin.woff2'])
  await Bun.write(resolve(output, name), Bun.file(resolve(ui, 'fonts', name)));
// Catch stale layout data or an incomplete walk before publishing either file.
const examples = ['ci', 'orders'];
for (const name of examples) {
  const saved = resolve(site, 'lib/recorded/workbench');
  const check = Bun.file(resolve(saved, `${name}.json`));
  const walks = Bun.file(resolve(saved, `${name}-steps.json`));
  const { payload, layouts, report } = (await check.json()) as Recording;
  if (!payload.model || (await drawModel(payload.model, async (input) => layouts[input])))
    throw Error(`Re-record ${name} with the current diagram engine.`);
  const steps = recordedSteps(() => walks.json() as Promise<Walks>);
  for (const scenario of payload.scenarios ?? []) {
    const { states } = await steps.start(scenario);
    const reachable = new Set(states.map((state) => state.id));
    let transitions = 0;
    for (const id of reachable) {
      const next = await steps.successors(id);
      for (const step of next.transitions) reachable.add(step.successor);
      transitions += next.transitions.length;
    }
    const job = report.jobs.find((j) => j.scenario === scenario);
    if (job?.states !== reachable.size || job.transitions !== transitions)
      throw Error(`Recorded steps for ${scenario} disagree with the check. Run scripts/record-workbench.ts again.`);
  }
  await Bun.write(resolve(output, `${name}.json`), check);
  await Bun.write(resolve(output, `${name}-steps.json`), walks);
}
const style = `:root{color-scheme:dark;background:#171510}
 @font-face{font-family:"Schibsted Grotesk";font-weight:400 900;src:url(./schibsted-grotesk-latin.woff2)}
 @font-face{font-family:"JetBrains Mono";font-weight:100 800;src:url(./jetbrains-mono-latin.woff2)}
 .embedded :is(.toolbar,.float-bottom,.phone-jump,[data-move],[data-remove-view],[data-hide-machine]){display:none}
 .embedded .canvas{cursor:default;touch-action:auto}
 @media(max-width:760px){.embedded .main{grid-template-rows:calc(100dvh - 34px)}}
 .connection{display:none}`;
// Separate documents keep model selection intact when a static host redirects .html URLs.
for (const name of examples) {
  const html = `<!doctype html><html lang="en" data-recorded="${name}"><head><meta charset="utf-8"><link rel="icon" href="data:,"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Talia Workbench</title>
 <link rel="preload" href="/workbench/example/${name}.json" as="fetch" crossorigin><link rel="stylesheet" href="/workbench/example/example.css"><style>${style}</style></head><body>
 <script type="module" src="/workbench/example/example.js"></script></body></html>`;
  await Bun.write(resolve(output, `${name}.html`), html);
}
