// Checks that talia.wasm gives the site's recorded output: for each recorded text (lib/recorded/), the view, the
// layout of each diagram and the check, called as the page calls them in the browser. The records come from the talia
// CLI (scripts/record-talia.ts), so this is the CLI and wasm parity of everything the site shows.
//
// Usage: bun scripts/verify-wasm.ts [path/to/talia.wasm]   (default: public/talia/talia.wasm)
// It runs before `next build`. With TALIA_LIVE on, a build without the wasm fails; with it off, it has nothing to do.
import { existsSync, readdirSync, readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { engineFrom } from '../lib/diagram-layout';
import { instantiate, TALIA_IMPORTS, TALIA_LIVE } from '../lib/talia-core';
import type { Recorded } from './record-talia';

const site = fileURLToPath(new URL('..', import.meta.url));
const wasmPath = resolve(process.argv[2] ?? join(site, 'public/talia/talia.wasm'));
if (!existsSync(wasmPath)) {
  if (!TALIA_LIVE) {
    console.log('TALIA_LIVE is off: the site loads no talia.wasm.');
    process.exit(0);
  }
  console.error(`No talia.wasm at ${wasmPath}. Copy the one that \`just wasm-check\` built in the Talia repo.`);
  process.exit(1);
}
const bytes = readFileSync(wasmPath);
const buffer = bytes.buffer.slice(bytes.byteOffset, bytes.byteOffset + bytes.byteLength) as ArrayBuffer;
const api = await instantiate(buffer);
const { instance } = await WebAssembly.instantiate(buffer, TALIA_IMPORTS);
const layout = engineFrom(instance.exports as unknown as Parameters<typeof engineFrom>[0]);
if (!api.check) {
  console.error(`${wasmPath} has no talia_check_json.`);
  process.exit(1);
}

const timing = (json: unknown) => JSON.stringify(json).replace(/"elapsed_ms":\d+/g, '"elapsed_ms":0');
const problems: string[] = [];
let checked = 0;
const dir = join(site, 'lib/recorded');
for (const name of readdirSync(dir).filter((f) => f.endsWith('.json'))) {
  const records = JSON.parse(readFileSync(join(dir, name), 'utf8')) as Recorded[];
  records.forEach((r, i) => {
    const where = `${name} [${i}] ${r.file}`;
    const view = api.view([{ name: r.file, text: r.text }]);
    if (!view.ok) problems.push(`${where}: the wasm view failed: ${JSON.stringify(view.diagnostics).slice(0, 200)}`);
    else if (JSON.stringify(view.view) !== JSON.stringify(r.view)) problems.push(`${where}: the view differs`);
    for (const [input, output] of Object.entries(r.layouts))
      if (layout.run(input) !== output) problems.push(`${where}: a layout differs (input of ${input.length} bytes)`);
    if (r.call) {
      const c = r.call;
      const result = api.check?.(c.files, c.scenario ?? undefined, {
        maxStates: c.maxStates,
        maxMillis: c.maxMillis,
        graph: c.graph,
      });
      if (!result?.ok) problems.push(`${where}: the wasm check failed: ${JSON.stringify(result).slice(0, 200)}`);
      else if (timing(result.report) !== timing(r.report)) problems.push(`${where}: the check report differs`);
    }
    checked++;
  });
}
if (problems.length) {
  console.error(`talia.wasm differs from the recorded output:\n  ${problems.join('\n  ')}`);
  process.exit(1);
}
console.log(`talia.wasm gives the recorded output for all ${checked} texts (view, layouts and checks).`);
