// Records what the site shows from the Talia engine, with the talia CLI, into lib/recorded/ and lib/demo/data/. The
// pages draw their first view, diagrams and check results from these records, so they are in the HTML; with the
// browser engine on (TALIA_LIVE in lib/talia-core.ts) talia.wasm then takes over. A text is recorded with its source,
// and the page finds its record by that text, so a page that shows a text without a record fails the build.
//
// Usage: bun scripts/record-talia.ts [--verify] [path/to/talia]   (default binary: $TALIA_BIN)
//          records again with that binary; with --verify it writes nothing and fails on any difference
//        bun scripts/record-talia.ts --check   (runs before `next build`, needs no binary: each record matches its file)
//
// What it records, for each text:
//   view      `talia view --json`                                 (talia-view-v1, read by lib/model-view.ts fromView)
//   layouts   `talia serve` POST /api/layout, for each input that lib/diagram-layout.ts plan asks for, both directions
//   report    `talia check --json --deterministic --exact --max-states N --max-millis M`, where the page shows a
//             check: the call that talia_check_json makes (docs/reference/wasm.md). The report is kept as the wasm
//             gives it: without the CLI-only fields memory_default and optimize, and with elapsed_ms set to 0.
// and the demo data in lib/demo/data (check.json, fault-check.json, graph.json and graph-fault.json of the Jugs
// demo).
import { spawn, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { plan } from '../lib/diagram-layout';
import { HANDSHAKE_CHECK, HANDSHAKE_FILE, handshakeText } from '../lib/home-handshake-goal';
import { fromView, type ViewV1 } from '../lib/model-view';
import { homeCommands } from './record-home-commands';

const site = fileURLToPath(new URL('..', import.meta.url));
const at = (...p: string[]) => resolve(site, ...p);
const OUT = at('lib/recorded');
const DATA = at('lib/demo/data');
const args = process.argv.slice(2);
const check = args.includes('--check');
const verify = args.includes('--verify');

type File = { name: string; text: string };
/** The check call that the page makes in the browser: its files in order (the text's own file first), scenario and
    budgets (CHECK_DEFAULTS of lib/talia-core.ts for the tour). */
export type Call = { files: File[]; scenario: string | null; maxStates: number; maxMillis: number; graph: boolean };
/** One text the page shows. `files` are the other files of its check, `entry` the file that the CLI check starts
    from (default: the text's own file), and `check` the scenario and budgets of the check, where the page shows one. */
type Spec = {
  file: string;
  text: string;
  files?: File[];
  entry?: string;
  check?: { scenario?: string; maxStates: number; maxMillis: number; graph?: boolean };
};
const TOUR_CHECK = { maxStates: 100_000, maxMillis: 10_000 };
/** The docs models: their check with its state graph, which components/docs/ticket-states.tsx draws. */
const DOCS_CHECK = { maxStates: 100_000, maxMillis: 10_000, graph: true };
type Group = { key: string; specs: Spec[] };
export type Recorded = {
  file: string;
  text: string;
  view: ViewV1;
  layouts: Record<string, string>;
  report: unknown | null;
  call: Call | null;
};

const read = (p: string) => readFileSync(p, 'utf8');
/** lib/demo/data/sources.ts: the demo's .tal files as string constants. */
const SOURCES: [string, string][] = [
  ['JUGS_SOURCE', 'jugs.tal'],
  ['JUGS_FAULT_SOURCE', 'jugs-fault.tal'],
  ['SIMPLE_SOURCE', 'simple.tal'],
];
const sourcesTs = () =>
  `// Generated from data/jugs.tal, data/jugs-fault.tal and data/simple.tal by scripts/record-talia.ts.\n${SOURCES.map(
    ([name, file]) => `export const ${name} = ${JSON.stringify(read(join(DATA, file)))};\n`,
  ).join('')}`;
const sha = (s: string | Buffer) => createHash('sha256').update(s).digest('hex');

/** Every text the site shows, from the files as they are now. */
function groups(): Group[] {
  const out: Group[] = [];
  const models = at('lib/docs-models');
  for (const name of readdirSync(models)
    .filter((f) => f.endsWith('.tal'))
    .sort())
    out.push({
      key: `docs-${name.replace(/\.tal$/, '')}`,
      specs: [{ file: name, text: read(join(models, name)), check: DOCS_CHECK }],
    });
  // The run of the home page's Figure 2 (lib/home-handshake.ts): the TCP model with one goal before it.
  out.push({
    key: 'home-handshake',
    specs: [{ file: HANDSHAKE_FILE, text: handshakeText(read(join(models, 'tcp.tal'))), check: HANDSHAKE_CHECK }],
  });
  const lessons = at('content/learn');
  for (const slug of readdirSync(lessons).sort()) {
    const specs: Spec[] = [];
    for (const name of ['model.tal', 'solution.tal']) {
      const p = join(lessons, slug, name);
      // The workbench names its file model.tal, whichever text it holds.
      if (existsSync(p)) specs.push({ file: 'model.tal', text: read(p), check: TOUR_CHECK });
    }
    if (specs.length) out.push({ key: `learn-${slug}`, specs });
  }
  return out;
}

if (check) {
  const problems: string[] = [];
  for (const g of groups()) {
    const p = join(OUT, `${g.key}.json`);
    if (!existsSync(p)) {
      problems.push(`no record for ${g.key}`);
      continue;
    }
    const texts = new Set((JSON.parse(read(p)) as Recorded[]).map((r) => r.text));
    for (const s of g.specs) if (!texts.has(s.text)) problems.push(`${g.key}: ${s.file} changed since it was recorded`);
  }
  // The demo copies are Talia's own example files (lib/demo/data/PROVENANCE.md).
  for (const name of ['simple.tal', 'jugs.tal'])
    if (read(join(DATA, name)) !== read(at('../examples/public/drafts', name)))
      problems.push(`lib/demo/data/${name} differs from examples/public/drafts/${name}: copy it again`);
  // The figure of the tutorial is drawn from lib/docs-models/orders.tal: the page's first two talia blocks (orders.tal
  // and orders-run.tal) as one file, without the line `use orders *` of the second.
  const tutorial = [...read(at('../docs/learn/tutorial.md')).matchAll(/^```talia[^\n]*\n([\s\S]*?)^```/gm)].map(
    (m) => m[1],
  );
  const pageModel = tutorial.length < 2 ? null : `${tutorial[0]}${tutorial[1].replace(/^use orders \*\n/m, '')}`;
  if (pageModel !== read(at('lib/docs-models/orders.tal')))
    problems.push(
      'lib/docs-models/orders.tal differs from the first two talia blocks of docs/learn/tutorial.md (joined, ' +
        'without the line `use orders *`): make them equal, then record again',
    );
  // The refinement state graphs are drawn from lib/docs-models/refinement/{lock,lease_lock}.tal, which must match
  // the lock.tal and lease_lock.tal code blocks in docs/reference/modules-and-refinement.md verbatim.
  const refinementBlocks = [
    ...read(at('../docs/reference/modules-and-refinement.md')).matchAll(/^```talia[^\n]*\n([\s\S]*?)^```/gm),
  ].map((m) => m[1]);
  const refRecorded = JSON.parse(read(at('lib/docs-models/refinement/recorded.json'))) as {
    hashes?: Record<string, string>;
  };
  for (const [name, prefix] of [
    ['lock.tal', '# lock.tal:'],
    ['lease_lock.tal', '# lease_lock.tal:'],
  ] as const) {
    const src = read(at('lib/docs-models/refinement', name));
    const block = refinementBlocks.find((b) => b.startsWith(prefix));
    if (block !== src)
      problems.push(
        `lib/docs-models/refinement/${name} differs from the ${name} block of docs/reference/modules-and-refinement.md: ` +
          'make them equal, then record again',
      );
    if (refRecorded.hashes?.[name] !== sha(src))
      problems.push(`lib/docs-models/refinement/${name} changed since recorded.json was recorded`);
  }
  if (read(join(DATA, 'sources.ts')) !== sourcesTs())
    problems.push('lib/demo/data/sources.ts differs from the .tal files');
  const jugs = JSON.parse(read(join(DATA, 'engine.json'))).jugs as Record<string, string> | undefined;
  for (const name of ['jugs.tal', 'jugs-fault.tal'])
    if (jugs?.[name] !== sha(read(join(DATA, name))))
      problems.push(`lib/demo/data/${name} changed since it was recorded`);
  if (problems.length) {
    console.error(
      `The site's recorded Talia output is out of date:\n  ${problems.join('\n  ')}\nRun: bun run talia:record`,
    );
    process.exit(1);
  }
  console.log('The recorded Talia output matches the site files.');
  process.exit(0);
}

const given = args.find((a) => !a.startsWith('--')) ?? process.env.TALIA_BIN;
if (!given || !existsSync(given)) {
  console.error(`No talia binary${given ? ` at ${given}` : ''}; pass its path or set TALIA_BIN.`);
  process.exit(1);
}
const bin = resolve(given);
// The build's features (`; features: test-hooks` of the program that the tests build) change no output: the record
// keeps the engine's version without them, so the release program and the test program give the same engine.json.
const version = spawnSync(bin, ['--version'], { encoding: 'utf8' })
  .stdout.trim()
  .replace(/; features: [^)]*/, '');

/** Runs talia in a fresh folder that holds `files`, so the report names them by their plain names. */
function talia(files: File[], cliArgs: string[]): { stdout: string; stderr: string; status: number | null } {
  const dir = mkdtempSync(join(tmpdir(), 'talia-record-'));
  try {
    for (const f of files) writeFileSync(join(dir, f.name), f.text);
    const r = spawnSync(bin, cliArgs, { cwd: dir, encoding: 'utf8', maxBuffer: 1 << 28 });
    if (r.error) throw r.error;
    return { stdout: r.stdout, stderr: r.stderr, status: r.status };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

/** A check report as talia_check_json gives it (docs/reference/wasm.md, scripts/build/wasm_smoke.mjs in the Talia repo). */
function asWasm(report: unknown): unknown {
  const r = { ...(report as Record<string, unknown>) };
  delete r.memory_default;
  delete r.optimize;
  return JSON.parse(JSON.stringify(r).replace(/"elapsed_ms":\d+/g, '"elapsed_ms":0'));
}

function json(files: File[], cliArgs: string[]): unknown {
  const { stdout, status } = talia(files, cliArgs);
  try {
    return JSON.parse(stdout);
  } catch {
    throw new Error(`talia ${cliArgs.join(' ')} gave no JSON (exit ${status}):\n${stdout.slice(0, 2000)}`);
  }
}

/* The layout engine: one `talia serve` for the whole run. plan() asks for layouts one at a time and needs each answer
   before the next question, so it runs again with every answer it has, until it asks for nothing new. */
const PORT = 7000 + Math.floor(Math.random() * 1000);
const serveDir = mkdtempSync(join(tmpdir(), 'talia-serve-'));
writeFileSync(join(serveDir, 'simple.tal'), read(join(DATA, 'simple.tal')));
const server = spawn(bin, ['serve', 'simple.tal', '--port', String(PORT)], { cwd: serveDir, stdio: 'ignore' });
const base = `http://127.0.0.1:${PORT}`;
for (let i = 0; ; i++) {
  try {
    if ((await fetch(`${base}/api/model`)).ok) break;
  } catch {}
  if (i > 100) throw new Error('talia serve did not start');
  await new Promise((r) => setTimeout(r, 100));
}

class Missing {
  constructor(readonly input: string) {}
}

async function layoutsFor(view: ViewV1, file: string, text: string): Promise<Record<string, string>> {
  const m = fromView(view, file, text);
  const known: Record<string, string> = {};
  for (;;) {
    try {
      for (const machine of m.machines)
        for (const vertical of [false, true])
          plan(machine, vertical, (input) => {
            if (!(input in known)) throw new Missing(input);
            return known[input];
          });
      return known;
    } catch (e) {
      if (!(e instanceof Missing)) throw e;
      const res = await fetch(`${base}/api/layout`, { method: 'POST', body: e.input });
      if (!res.ok) throw new Error(`/api/layout: ${res.status}`);
      known[e.input] = await res.text();
    }
  }
}

/** Every file that a recording writes, by path, with its content. */
const outputs = new Map<string, string>();
try {
  for (const g of groups()) {
    const records: Recorded[] = [];
    for (const s of g.specs) {
      const main = { name: s.file, text: s.text };
      const files = [main, ...(s.files ?? [])];
      const view = json([main], ['view', '--json', s.file]) as ViewV1;
      if ((view as { format?: string }).format !== 'talia-view-v1')
        throw new Error(`${g.key}: talia view gave ${JSON.stringify(view).slice(0, 300)}`);
      const c = s.check;
      const flags = c
        ? [
            ...(c.scenario ? ['--scenario', c.scenario] : []),
            '--max-states',
            `${c.maxStates}`,
            '--max-millis',
            `${c.maxMillis}`,
            ...(c.graph ? ['--graph'] : []),
          ]
        : [];
      const report = c
        ? asWasm(json(files, ['check', '--json', '--deterministic', '--exact', ...flags, s.entry ?? s.file]))
        : null;
      const call = c
        ? { files, scenario: c.scenario ?? null, maxStates: c.maxStates, maxMillis: c.maxMillis, graph: !!c.graph }
        : null;
      records.push({ file: s.file, text: s.text, view, layouts: await layoutsFor(view, s.file, s.text), report, call });
    }
    outputs.set(join(OUT, `${g.key}.json`), `${JSON.stringify(records)}\n`);
  }

  // The Jugs demo: the check of each model from the entry file jugs-execution.tal (`use jugs *`), and the graph of the
  // same check. The fault model is checked under the name jugs.tal, the name that the demo gives it too.
  const jugs = read(join(DATA, 'jugs.tal'));
  const fault = read(join(DATA, 'jugs-fault.tal'));
  const entry = read(at('../examples/public/drafts/jugs-execution.tal'));
  for (const [text, prefix, graphName] of [
    [jugs, '', 'graph.json'],
    [fault, 'fault-', 'graph-fault.json'],
  ] as const) {
    const files: File[] = [
      { name: 'jugs.tal', text },
      { name: 'jugs-execution.tal', text: entry },
    ];
    const cmd = ['check', '--json', '--deterministic', '--exact', 'jugs-execution.tal'];
    outputs.set(join(DATA, `${prefix}check.json`), `${JSON.stringify(asWasm(json(files, cmd)), null, 1)}\n`);
    const graph = (json(files, [...cmd, '--graph']) as { graph?: CompactGraph }).graph;
    if (!graph) throw new Error(`${graphName}: the check gave no graph`);
    outputs.set(join(DATA, graphName), `${JSON.stringify(demoGraph(graph), null, 1)}\n`);
  }
  // The refinement example of docs/reference/modules-and-refinement.md (multi-file `use lock`, so recorded via the CLI).
  const lockSrc = read(at('lib/docs-models/refinement/lock.tal'));
  const leaseLockSrc = read(at('lib/docs-models/refinement/lease_lock.tal'));
  const leaseLockBugSrc = leaseLockSrc.replace('require ttl == 0', 'require ttl <= 1');
  if (leaseLockBugSrc === leaseLockSrc) throw new Error('lease_lock.tal no longer contains `require ttl == 0`');
  const lockReport = asWasm(
    json(
      [
        { name: 'lock_run.tal', text: 'use lock *\nscenario two { clients = {1, 2} }\n' },
        { name: 'lock.tal', text: lockSrc },
      ],
      ['check', '--json', '--deterministic', '--exact', '--graph', '--scenario', 'two', 'lock_run.tal'],
    ),
  );
  const leaseLockReport = asWasm(
    json(
      [
        { name: 'lease_lock.tal', text: leaseLockSrc },
        { name: 'lock.tal', text: lockSrc },
      ],
      ['check', '--json', '--deterministic', '--exact', '--graph', 'lease_lock.tal'],
    ),
  );
  const leaseLockBugReport = asWasm(
    json(
      [
        { name: 'lease_lock.tal', text: leaseLockBugSrc },
        { name: 'lock.tal', text: lockSrc },
      ],
      ['check', '--json', '--deterministic', '--exact', 'lease_lock.tal'],
    ),
  );
  const refinementOwners = await recordRefinementOwners(bin, leaseLockSrc, lockSrc);
  outputs.set(
    at('lib/docs-models/refinement/recorded.json'),
    `${JSON.stringify(
      {
        hashes: { 'lock.tal': sha(lockSrc), 'lease_lock.tal': sha(leaseLockSrc) },
        lock: lockReport,
        lease_lock: leaseLockReport,
        lease_lock_bug: leaseLockBugReport,
        refinement_owners: refinementOwners,
      },
      null,
      1,
    )}\n`,
  );
  // The specimens of the home page's commands (scripts/record-home-commands.ts).
  outputs.set(at('components/home/commands-data.json'), await homeCommands(bin, read(at('lib/docs-models/tcp.tal'))));
  outputs.set(join(DATA, 'sources.ts'), sourcesTs());
  outputs.set(
    join(DATA, 'engine.json'),
    `${JSON.stringify({ talia: version, jugs: { 'jugs.tal': sha(jugs), 'jugs-fault.tal': sha(fault) } }, null, 2)}\n`,
  );
} finally {
  server.kill();
  rmSync(serveDir, { recursive: true, force: true });
}

if (verify) {
  const differ = [...outputs]
    .filter(([p, text]) => !existsSync(p) || read(p) !== text)
    .map(([p]) => p.slice(site.length));
  if (differ.length) {
    console.error(
      `${version} gives other output than the records:\n  ${differ.join('\n  ')}\nRun: bun run talia:record`,
    );
    process.exit(1);
  }
  console.log(`${version} gives the recorded output for all ${outputs.size} files.`);
} else {
  mkdirSync(OUT, { recursive: true });
  for (const [p, text] of outputs) writeFileSync(p, text);
  console.log(`Recorded ${outputs.size} files with ${version} (${bin}).`);
}

/* The report graph (docs/reference/report-format.md, "Optional explored graph") in the shape of the demo's
   graph.json: each state's values by variable, and each edge with its action, line and changes. The Jugs variables
   are plain integers, so a state's value of a variable is the value of its one path. */
type CompactGraph = {
  variables: string[];
  paths: { variable: number; steps: unknown[] }[];
  values: unknown[][];
  states: (number | null)[][];
  initial: number[];
  actions: { action: string; line: number }[];
  edges: number[];
};

function demoGraph(g: CompactGraph) {
  for (const p of g.paths) if (p.steps.length) throw new Error('the Jugs graph has a path below a variable');
  const initial = new Set(g.initial);
  const states = g.states.map((row, id) => ({
    id: String(id),
    values: Object.fromEntries(
      row.map((cell, i) => [g.variables[g.paths[i].variable], cell === null ? null : g.values[i][cell]]),
    ),
    initial: initial.has(id),
  }));
  const edges = [];
  for (let i = 0; i + 2 < g.edges.length; i += 3) {
    const [from, to, a] = [g.edges[i], g.edges[i + 1], g.edges[i + 2]];
    const before = states[from].values;
    const after = states[to].values;
    edges.push({
      from: String(from),
      to: String(to),
      action: g.actions[a].action,
      line: g.actions[a].line,
      changes: Object.keys(after)
        .filter((k) => before[k] !== after[k])
        .map((k) => ({ path: k, before: before[k], after: after[k] })),
    });
  }
  return { source: 'talia check --json --graph --deterministic (scripts/record-talia.ts)', states, edges };
}

function formatOptionJson(value: unknown): string {
  if (value && typeof value === 'object' && 'record' in value) {
    const rec = value as { record: string; fields?: Record<string, unknown> };
    if (rec.record === 'None') return 'None';
    if (rec.record === 'Some' && rec.fields && 'value' in rec.fields) return `Some(${String(rec.fields.value)})`;
  }
  throw new Error(`Unexpected Option(Int) JSON value from talia serve: ${JSON.stringify(value)}`);
}

/** Asks `talia serve` `POST /api/refinement` for the mapped `owner` of every concrete `(holder, ttl)` state. */
async function recordRefinementOwners(
  taliaBin: string,
  leaseLockSrc: string,
  lockSrc: string,
): Promise<Record<string, string>> {
  const port = 8000 + Math.floor(Math.random() * 1000);
  const dir = mkdtempSync(join(tmpdir(), 'talia-refinement-'));
  writeFileSync(join(dir, 'lease_lock.tal'), leaseLockSrc);
  writeFileSync(join(dir, 'lock.tal'), lockSrc);
  const child = spawn(taliaBin, ['serve', 'lease_lock.tal', '--port', String(port)], { cwd: dir, stdio: 'ignore' });
  const url = `http://127.0.0.1:${port}`;
  try {
    for (let i = 0; ; i++) {
      try {
        if ((await fetch(`${url}/api/model`)).ok) break;
      } catch {}
      if (i > 100) throw new Error('talia serve (refinement) did not start');
      await new Promise((r) => setTimeout(r, 100));
    }
    const checkRes = await fetch(`${url}/api/check`, {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ graph: true, graph_on_server: true }),
    });
    if (!checkRes.ok) throw new Error(`POST /api/check (refinement): ${checkRes.status}`);
    const graphRes = await fetch(`${url}/api/graph`, {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({}),
    });
    if (!graphRes.ok) throw new Error(`POST /api/graph (refinement): ${graphRes.status}`);
    const graphPayload = (await graphRes.json()) as {
      omitted?: string;
      states?: { id: number; values: { holder: unknown; ttl: number } }[];
    };
    if (graphPayload.omitted || !graphPayload.states) {
      throw new Error(`POST /api/graph (refinement) gave no states: ${JSON.stringify(graphPayload)}`);
    }
    const byId = new Map(graphPayload.states.map((st) => [st.id, st.values]));

    const refRes = await fetch(`${url}/api/refinement`, {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ instance: 'spec_lock' }),
    });
    if (!refRes.ok) throw new Error(`POST /api/refinement: ${refRes.status}`);
    const payload = (await refRes.json()) as {
      omitted?: string;
      groups?: {
        key: { owner: unknown };
        states?: number[];
      }[];
    };
    if (payload.omitted || !payload.groups) {
      throw new Error(`POST /api/refinement gave no groups: ${JSON.stringify(payload)}`);
    }
    const pairs: [string, string][] = [];
    for (const group of payload.groups) {
      const owner = formatOptionJson(group.key.owner);
      for (const id of group.states ?? []) {
        const vals = byId.get(id);
        if (!vals) throw new Error(`POST /api/refinement referenced unknown graph state id ${id}`);
        const holder = formatOptionJson(vals.holder);
        pairs.push([`${holder}|${vals.ttl}`, owner]);
      }
    }
    pairs.sort(([a], [b]) => a.localeCompare(b));
    return Object.fromEntries(pairs);
  } finally {
    child.kill();
    rmSync(dir, { recursive: true, force: true });
  }
}
