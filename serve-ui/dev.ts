// The page on recorded `talia serve` responses, rebuilt and reloaded on every save. No Talia binary needed.
// ?m=<name> picks the recording in fixtures/. See README.md.
import { watch } from 'node:fs';
import { bundle } from './build';
import { transitionsFrom } from './dev-steps';
import { formatValue } from './src/format';
import type { Report } from './src/types';

const fixtures = `${import.meta.dir}/fixtures/`;
// A hidden page gives its stream back, and the build number it gets on return tells it if it missed a rebuild.
const reloadScript = (build: number) =>
  `<script>{let e;const open=()=>{e=new EventSource('/__reload');e.addEventListener('message',m=>{if(m.data!=='${build}')location.reload()})};const close=()=>{e&&e.close();e=null};addEventListener('pagehide',close);document.addEventListener('visibilitychange',()=>{document.hidden?close():e||open()});document.hidden||open()}</script>`;

const json = (name: string) => Bun.file(`${fixtures}${name}.json`).json();
// The answer for a recording that cannot serve a request, in the shape the page shows in its error box.
const unavailable = (message: string) =>
  Response.json({ protocol: 'talia-serve-v1', diagnostics: [{ message, source: null }] }, { status: 404 });
// A rough copy of Report::human (src/trace/report_human.rs), to try the Output view on recordings. The real text must
// come from Talia itself. Not every line kind is here, and the wording of the rarer ones will differ.
function humanStandIn(report: { jobs: any[]; warnings?: any[] }): string {
  const short = (file: string) => file.split('/').pop() as string;
  const name = (job: any) => (job.property === '<structural>' ? 'types and ranges' : job.property);
  const verb = (job: any) => {
    const hold = job.property === '<structural>' ? 'hold' : 'holds';
    const verbs: Record<string, string> = {
      Holds: hold,
      Witness: 'is reachable',
      Unreachable: 'is unreachable',
      Counterexample: 'has a counterexample',
      Deadlock: 'reaches a deadlock',
    };
    return verbs[job.actual] ?? job.actual;
  };
  const line = (job: any) => {
    if (job.actual === 'NotChecked' || job.actual === 'NotRun') {
      return `• ${name(job)}: ${job.reason ?? job.actual}`;
    }
    if (job.matched) return `✓ ${name(job)} ${verb(job)}`;
    return `✗ ${name(job)}: expected ${job.expected}, got ${job.actual}`;
  };
  const column = Math.max(0, ...report.jobs.map((job) => line(job).length)) + 5;
  const groups = new Map<string, any[]>();
  for (const job of report.jobs) {
    const key = JSON.stringify([job.spec, job.scenario]);
    groups.set(key, [...(groups.get(key) ?? []), job]);
  }
  const out: string[] = [];
  for (const warning of report.warnings ?? []) {
    if (typeof warning === 'string') out.push(`warning: ${warning}`);
    else {
      out.push(`warning: ${warning.message} (${short(warning.source?.file ?? '')}:${warning.source?.line})`);
    }
  }
  [...groups.values()].forEach((jobs, i) => {
    if (i) out.push('');
    const { spec, scenario, source, states, transitions, engine } = jobs[0];
    const group = scenario === spec ? `spec ${spec}` : `spec ${spec}, scenario ${scenario}`;
    const counts = states == null ? '' : `: ${states} states, ${transitions} transitions (${engine})`;
    out.push(`${short(source.file)}, ${group}${counts}`);
    for (const job of jobs) {
      out.push(`${line(job).padEnd(column)}${short(job.source.file)}:${job.source.line}`);
      for (const step of job.trace?.steps ?? []) {
        const args = step.action.arguments.map((item: any) => formatValue(item.value)).join(', ');
        const place = `${short(step.action.source.file)}:${step.action.source.line}`;
        out.push(`  ${step.index} ${step.action.name}${args ? `(${args})` : ''} (${place})`);
        for (const change of step.changes) {
          out.push(
            step.initial
              ? `     ${change.path}: ${formatValue(change.after)}`
              : `     ${change.path}: ${formatValue(change.before)} → ${formatValue(change.after)}`,
          );
        }
      }
      const end = job.trace?.end;
      if (end) {
        out.push(
          end.kind === 'loop' ? `  ↺ back to step ${end.step}` : `  ↺ stutters forever from step ${end.step}`,
        );
      }
    }
  });
  return `${out.join('\n')}\n`;
}

// A step request may name a walk. The stand-in keeps no walk, so every key gets the same answers; a key the real server
// would refuse is refused here too.
const validWalk = (walk: unknown) =>
  walk == null || (typeof walk === 'string' && /^[A-Za-z0-9_-]{1,64}$/.test(walk));
const badWalk = () =>
  Response.json(
    { protocol: 'talia-serve-v1', diagnostics: [{ message: 'invalid walk key', source: null }] },
    { status: 400 },
  );

const recording = (req: Request) => {
  const fromPage = new URL(req.headers.get('referer') ?? 'http://x/').searchParams.get('m');
  return new URL(req.url).searchParams.get('m') ?? fromPage ?? 'tickets';
};

type Graph = {
  states: { id: number | string; initial: boolean; values: Record<string, unknown> }[];
  edges: { from: number | string; to: number | string; action: string; line?: number }[];
};

/** A recorded graph in the shape the server now sends. The recordings keep the old shape, which the stepping
    endpoints below read. A nonempty map opens into one path per key and a record with fields into one per field; the
    server also orders paths so that every state rebuilds in its own order, and here the first state that has a path
    places it. */
function sentGraph(graph: Graph) {
  const variables = Object.keys(graph.states[0]?.values ?? {}).sort();
  const paths: { variable: number; steps: unknown[] }[] = [];
  const pathIds = new Map<string, number>();
  const values: unknown[][] = [];
  const valueIds: Map<string, number>[] = [];
  const leaves = (variable: number, value: any, steps: unknown[], row: [number, number][]) => {
    if (value?.map?.length) {
      for (const entry of value.map) leaves(variable, entry.value, [...steps, { key: entry.key }], row);
    } else if (value?.record !== undefined && value.fields && Object.keys(value.fields).length) {
      for (const [field, inner] of Object.entries(value.fields)) {
        leaves(variable, inner, [...steps, { record: value.record, field }], row);
      }
    } else {
      const pathKey = JSON.stringify([variable, steps]);
      let path = pathIds.get(pathKey);
      if (path === undefined) {
        path = paths.length;
        pathIds.set(pathKey, path);
        paths.push({ variable, steps });
        values.push([]);
        valueIds.push(new Map());
      }
      const valueKey = JSON.stringify(value);
      let index = valueIds[path]?.get(valueKey);
      if (index === undefined) {
        index = values[path]?.length ?? 0;
        valueIds[path]?.set(valueKey, index);
        values[path]?.push(value);
      }
      row.push([path, index]);
    }
  };
  const rows = graph.states.map((state) => {
    const row: [number, number][] = [];
    variables.forEach((name, variable) => {
      leaves(variable, state.values[name], [], row);
    });
    return row;
  });
  const order = paths
    .map((_, i) => i)
    .sort((a, b) => (paths[a]?.variable ?? 0) - (paths[b]?.variable ?? 0) || a - b);
  const position = new Map(order.map((path, at) => [path, at]));
  const ids = new Map(graph.states.map((state, at) => [String(state.id), at]));
  const actions: { action: string; line: number }[] = [];
  return {
    variables,
    paths: order.map((path) => paths[path]),
    values: order.map((path) => values[path]),
    states: rows.map((row) => {
      const cells: (number | null)[] = order.map(() => null);
      for (const [path, index] of row) cells[position.get(path) as number] = index;
      return cells;
    }),
    initial: graph.states.flatMap((state, at) => (state.initial ? [at] : [])),
    actions,
    edges: graph.edges.flatMap((edge) => {
      const line = edge.line ?? 0;
      let action = actions.findIndex((item) => item.action === edge.action && item.line === line);
      if (action < 0) action = actions.push({ action: edge.action, line }) - 1;
      return [ids.get(String(edge.from)), ids.get(String(edge.to)), action];
    }),
  };
}

/** A graph in the report's shape, as the stepping endpoints below read it: each state with its values. Each value is
    put back at its steps; a step equal to the one before it at the same place goes into the same entry or field. A
    graph in the recorded shape stays as it is. */
function recordedShape(graph: any): Graph {
  if (!graph.variables) return graph;
  const states = graph.states.map((row: (number | null)[], id: number) => {
    const values: Record<string, any> = {};
    graph.paths.forEach((path: { variable: number; steps: any[] }, i: number) => {
      const cell = row[i];
      if (cell === null || cell === undefined) return;
      const leaf = graph.values[i][cell];
      let holder: any = values;
      let slot: string = graph.variables[path.variable];
      for (const step of path.steps) {
        if ('key' in step) {
          holder[slot] ??= { map: [] };
          const entries = holder[slot].map;
          let entry = entries[entries.length - 1];
          if (!entry || JSON.stringify(entry.key) !== JSON.stringify(step.key)) {
            entry = { key: step.key, value: null };
            entries.push(entry);
          }
          holder = entry;
          slot = 'value';
        } else {
          holder[slot] ??= { record: step.record, fields: {} };
          holder = holder[slot].fields;
          slot = step.field;
        }
      }
      holder[slot] = leaf;
    });
    return { id: String(id), initial: graph.initial.includes(id), values };
  });
  const edges = [];
  for (let i = 0; i + 2 < graph.edges.length; i += 3) {
    const action = graph.actions[graph.edges[i + 2]];
    edges.push({
      from: String(graph.edges[i]),
      to: String(graph.edges[i + 1]),
      action: action.action,
      line: action.line,
    });
  }
  return { states, edges };
}

// A recording of several scenarios holds one graph for each in `graphs`, with state ids unique across them.
async function graphOf(name: string, scenario?: string): Promise<Graph | undefined> {
  const { graph, graphs } = await json(`${name}.check`);
  if (!graphs) return graph && recordedShape(graph);
  const parts: Graph[] = (scenario ? [graphs[scenario]] : Object.values(graphs))
    .filter(Boolean)
    .map(recordedShape);
  if (!parts.length) return undefined;
  return { states: parts.flatMap((part) => part.states), edges: parts.flatMap((part) => part.edges) };
}

// The layout comes from the real engine: talia.wasm, built on another machine if this one has no Talia build.
const wasmPath =
  process.env.TALIA_WASM ?? `${import.meta.dir}/../target/wasm32-unknown-unknown/wasm-release/talia.wasm`;
type TaliaExports = {
  memory: WebAssembly.Memory;
  talia_alloc(length: number): number;
  talia_free(pointer: number, length: number): void;
  talia_layout(pointer: number, length: number): number;
};
const livePort = import.meta.main && process.env.TALIA_DEV_PORT ? Number(process.env.TALIA_DEV_PORT) : null;
const liveHost = (livePort && process.env.TALIA_DEV_HOST) || '127.0.0.1';
// An optional, trusted local export supplies only the flow when the server omits a large graph.
// Never mix its paths with another model, source revision, or scenario.
const flowFile = livePort && process.env.TALIA_DEV_FLOW;
async function withFlow(response: Response, port: number) {
  if (!flowFile || response.status !== 200) return response;
  const report = (await response.clone().json()) as Report;
  if (report.graph_omitted !== 'too_many_states' || report.stopped || report.decision_flow) return response;
  try {
    const saved = (await Bun.file(flowFile).json()) as Report & { sources: { file: string; text: string }[] };
    const scenario = saved.jobs[0]?.scenario;
    if (
      !saved.decision_flow ||
      !scenario ||
      !saved.sources?.length ||
      !report.jobs.some(
        (j) => j.states === saved.jobs[0]?.states && j.transitions === saved.jobs[0]?.transitions,
      ) ||
      report.jobs.some((j) => j.scenario !== scenario)
    )
      return response;
    const model = await (await fetch(`http://127.0.0.1:${port}/api/model`)).json();
    if (JSON.stringify(model.sources) !== JSON.stringify(saved.sources.map((s) => s.file))) return response;
    for (const { file, text } of saved.sources) {
      if ((await Bun.file(`${import.meta.dir}/../${file}`).text()) !== text) return response;
    }
    return Response.json({ ...report, decision_flow: saved.decision_flow });
  } catch {
    return response;
  }
}

const talia =
  !livePort && (await Bun.file(wasmPath).exists())
    ? ((
        await WebAssembly.instantiate(await Bun.file(wasmPath).arrayBuffer(), {
          env: { talia_now_ms: () => performance.now() },
        })
      ).instance.exports as unknown as TaliaExports)
    : null;
if (!talia && !livePort) console.warn(`No ${wasmPath}: diagrams cannot be drawn. Set TALIA_WASM.`);

function layout(engine: TaliaExports, input: string): string {
  const bytes = new TextEncoder().encode(input);
  const pointer = engine.talia_alloc(bytes.length);
  new Uint8Array(engine.memory.buffer, pointer, bytes.length).set(bytes);
  const result = engine.talia_layout(pointer, bytes.length);
  engine.talia_free(pointer, bytes.length);
  const length = new DataView(engine.memory.buffer).getUint32(result, true);
  const text = new TextDecoder().decode(new Uint8Array(engine.memory.buffer, result + 4, length));
  engine.talia_free(result, length + 4);
  return text;
}

let page = await bundle();
let build = 0;
let keptCleared = false;
const reloads = new Set<ReadableStreamDefaultController>();
const models = new Set<ReadableStreamDefaultController>();
const stream = (group: Set<ReadableStreamDefaultController>, hello = ': ok') =>
  new Response(
    new ReadableStream({
      start(controller) {
        controller.enqueue(new TextEncoder().encode(`${hello}\n\n`));
        group.add(controller);
      },
      cancel(controller) {
        group.delete(controller);
      },
    }),
    { headers: { 'content-type': 'text/event-stream' } },
  );
const send = (group: Set<ReadableStreamDefaultController>, text: string) => {
  const bytes = new TextEncoder().encode(text);
  for (const controller of group) {
    try {
      controller.enqueue(bytes);
    } catch {
      group.delete(controller);
    }
  }
};

/** The open pages, kept as talia serve keeps them. Each event stream is a page with an id. A view command goes only to
    the page the person used last, and only that page's report answers. Here /__push plays the agent, so the target
    page shows the agent sign. */
type DevPage = { id: number; used: number; controller: ReadableStreamDefaultController; report: string };
const pages = new Map<number, DevPage>();
let pageIds = 0;
let clock = 0;
const target = () => [...pages.values()].sort((a, b) => b.used - a.used)[0];
const tell = (page: DevPage, text: string) => {
  try {
    page.controller.enqueue(new TextEncoder().encode(text));
  } catch {
    pages.delete(page.id);
  }
};
const signs = () => {
  const on = target();
  for (const page of pages.values()) {
    tell(page, `event: page\ndata: ${JSON.stringify({ id: page.id, agent: page === on })}\n\n`);
  }
};
const pageStream = () => {
  let id = 0;
  return new Response(
    new ReadableStream({
      start(controller) {
        controller.enqueue(new TextEncoder().encode(': connected\n\n'));
        models.add(controller);
        id = ++pageIds;
        pages.set(id, { id, used: ++clock, controller, report: '' });
        signs();
      },
      cancel(controller) {
        models.delete(controller);
        pages.delete(id);
        signs();
      },
    }),
    { headers: { 'content-type': 'text/event-stream' } },
  );
};
/** The target page's views, with its id, and the open pages when there are more than one, as talia serve gives them. */
const viewsOfTarget = () => {
  const on = target();
  if (!on) return '{}';
  const open = [...pages.values()].sort((a, b) => b.used - a.used);
  const listed = open.length > 1 ? { pages: open.map((page) => ({ page: page.id })) } : {};
  return JSON.stringify({ page: on.id, ...listed, ...JSON.parse(on.report || '{}') });
};

let timer: ReturnType<typeof setTimeout> | undefined;
if (import.meta.main)
  watch(`${import.meta.dir}/src`, { recursive: true }, () => {
    clearTimeout(timer);
    timer = setTimeout(async () => {
      try {
        page = await bundle();
        build += 1;
        send(reloads, `data: ${build}\n\n`);
        console.log('rebuilt');
      } catch (error) {
        console.error(error);
      }
    }, 50);
  });

// Tests import the same server on a free loopback port. It exits with their process.
export const server = Bun.serve({
  port: import.meta.main ? Number(process.env.PORT || 3200) : 0,
  hostname: import.meta.main && !livePort ? undefined : liveHost,
  idleTimeout: 0,
  async fetch(req, local) {
    const { pathname } = new URL(req.url);
    const name = recording(req);
    if (pathname === '/') {
      return new Response(
        page.replace('</body>', () => `${reloadScript(build)}</body>`),
        {
          headers: { 'content-type': 'text/html' },
        },
      );
    }
    if (pathname === '/__reload') return stream(reloads, `data: ${build}`);
    // In live mode serve only our own UI and relay same-origin requests to a local talia serve.
    if (livePort) {
      const host = req.headers.get('host');
      const origin = req.headers.get('origin');
      if (host !== `${liveHost}:${local.port}` || (origin && origin !== `http://${host}`))
        return new Response('Forbidden', { status: 403 });
      if (!pathname.startsWith('/api/')) return new Response('Not found', { status: 404 });
      const url = new URL(req.url);
      const headers = new Headers();
      headers.set('content-type', req.headers.get('content-type') ?? 'application/json');
      const response = await fetch(`http://127.0.0.1:${livePort}${pathname}${url.search}`, {
        method: req.method,
        headers,
        body: req.body ? await req.arrayBuffer() : undefined,
        signal: req.signal,
        redirect: 'manual',
      });
      return pathname === '/api/check' && flowFile ? withFlow(response, livePort) : response;
    }
    if (pathname === '/api/events') return pageStream();
    // Sends a raw server event to the open pages, to test saves: curl -d $'event: model\ndata: {...}\n\n'. A view
    // command goes only to the page the person used last, as an agent's does.
    if (pathname === '/__push') {
      const text = await req.text();
      if (text.startsWith('event: model')) keptCleared = true;
      const on = target();
      if (text.startsWith('event: view') && on) tell(on, text);
      else send(models, text);
      return new Response('ok');
    }
    // A page posts its views and its uses here. GET gives the target page's views, so a test can read what the page did
    // with a pushed command, or its reason when it refused.
    if (pathname === '/api/views') {
      if (req.method !== 'POST')
        return new Response(viewsOfTarget(), { headers: { 'content-type': 'application/json' } });
      const { page: id, used, ...report } = await req.json();
      const page = pages.get(id);
      if (!page) return Response.json({ error: { message: `page ${id} is not open` } }, { status: 400 });
      if (used) {
        page.used = ++clock;
        signs();
      }
      if (Object.keys(report).length) page.report = JSON.stringify(report);
      return Response.json({ ok: true });
    }
    if (pathname === '/api/layout') {
      if (!talia) return new Response('dev.ts has no talia.wasm', { status: 503 });
      return new Response(layout(talia, await req.text()), {
        headers: { 'content-type': 'text/plain; charset=utf-8' },
      });
    }
    if (pathname === '/api/model') {
      if (name.startsWith('graph_')) {
        const key = name.slice(6);
        const all = (await json('graph.recorded')) as Record<string, any>;
        const rec = all[key];
        if (!rec) return unavailable(`No saved state graph case ${key}.`);
        return Response.json({
          protocol: 'talia-serve-v1',
          sources: [rec.model],
          scenarios: ['main'],
          refines: [],
          model: {
            format: 'talia-view-v1',
            files: [rec.model],
            machines: [],
            actions: [],
            properties: [],
            state: [],
          },
          diagnostics: [],
        });
      }
      if (name.startsWith('view_')) {
        const rawKey = name.slice(5);
        const key = rawKey === 'lease_lock_bug' ? 'lease_lock' : rawKey.replace(/-/g, '_');
        const all = (await json('view-tags.recorded')) as Record<string, any>;
        const model = all[key];
        if (!model) return unavailable(`No saved view-tags case ${rawKey}.`);
        return Response.json({
          protocol: 'talia-serve-v1',
          sources: model.files ?? [`${key}.tal`],
          scenarios: ['main'],
          refines: [],
          model,
          diagnostics: [],
        });
      }
      if (name.startsWith('ref_')) {
        const key = name.slice(4);
        const all = (await json('refinement.recorded')) as Record<string, any>;
        const rec = all[key];
        if (!rec) return unavailable(`No saved refinement case ${key}.`);
        const refines = rec.refines ?? [
          {
            indexed: false,
            instance: rec.answer.instance,
            job: `${rec.answer.instance}.main`,
            maps: [{ state: 'n', text: 'x' }],
            reference: `${rec.answer.instance}.main`,
            spec: 'main',
          },
        ];
        return Response.json({
          protocol: 'talia-serve-v1',
          sources: [rec.model],
          scenarios: ['main'],
          refines,
          model: {
            format: 'talia-view-v1',
            files: [rec.model],
            machines: [],
            actions: [],
            properties: [],
            state: [],
          },
          diagnostics: [],
        });
      }
      return Response.json(await json(`${name}.model`));
    }
    if (pathname === '/api/refinement') {
      if (name.startsWith('ref_')) {
        const key = name.slice(4);
        const all = (await json('refinement.recorded')) as Record<string, any>;
        const rec = all[key];
        if (!rec) return unavailable(`No saved refinement case ${key}.`);
        const body = JSON.parse((await req.text()) || '{}') as { instance?: string; property?: string[] };
        if (key === 'second_clause' && body.instance === 'spec_lock') {
          return Response.json(all.holds.answer);
        }
        if (key === 'omitted_specs' && body.property?.includes('spec_lock.main')) {
          return Response.json(all.own_spec.answer);
        }
        return Response.json(rec.answer);
      }
      return unavailable(`No saved refinement for ${name}.`);
    }
    if (pathname === '/api/graph') {
      if (name.startsWith('graph_')) {
        const key = name.slice(6);
        const all = (await json('graph.recorded')) as Record<string, any>;
        const rec = all[key];
        if (!rec) return unavailable(`No saved state graph case ${key}.`);
        const body = JSON.parse((await req.text()) || '{}') as { property?: string[] };
        if (key === 'omitted_specs' && body.property?.includes('spec_lock.main')) {
          return Response.json(all.holds.answer);
        }
        return Response.json(rec.answer);
      }
      if (await Bun.file(`${fixtures}${name}.check.json`).exists()) {
        const g = await graphOf(name);
        if (g) {
          const idMap = new Map(g.states.map((st, idx) => [String(st.id), idx]));
          const states = g.states.map((st, idx) => ({ id: idx, initial: st.initial, values: st.values }));
          const edges = g.edges.map((e) => [
            idMap.get(String(e.from)) ?? 0,
            idMap.get(String(e.to)) ?? 0,
            e.action,
          ]);
          const payload = {
            protocol: 'talia-serve-v1',
            limit_bytes: 200000,
            bytes: 0,
            state_count: states.length,
            states,
            edges,
            traces: [],
          };
          const bytes = JSON.stringify(payload).length;
          if (bytes > 200000) {
            return Response.json({
              protocol: 'talia-serve-v1',
              limit_bytes: 200000,
              omitted: 'too_large',
              bytes,
            });
          }
          payload.bytes = bytes;
          return Response.json(payload);
        }
      }
      return Response.json({ protocol: 'talia-serve-v1', limit_bytes: 200000, omitted: 'not_run' });
    }
    if (
      pathname === '/api/grid' &&
      (name.startsWith('ref_') || name.startsWith('graph_') || name.startsWith('view_'))
    ) {
      return Response.json({ candidates: [], ranked: { pairs: [], sampled: false }, auto: null, states: 0 });
    }
    if (pathname === '/api/check' && name.startsWith('graph_')) {
      const key = name.slice(6);
      const all = (await json('graph.recorded')) as Record<string, any>;
      const rec = all[key];
      if (!rec) return unavailable(`No saved state graph case ${key}.`);
      const asked = JSON.parse((await req.text()) || '{}') as { property?: string[]; scenario?: string[] };
      const effective =
        key === 'omitted_specs' && asked.property?.includes('spec_lock.main') ? all.holds : rec;
      const jobs = (
        effective.check?.jobs ?? [
          { property: 'spec_lock.main', scenario: 'main', actual: 'Holds', trace: null },
        ]
      ).map((j: { property: string; scenario: string; actual: string; trace: unknown }) => ({
        property: j.property,
        scenario: j.scenario,
        spec: 'main',
        expected: 'Holds',
        actual: j.actual,
        matched: j.actual === 'Holds',
        states: effective.answer.state_count ?? null,
        transitions: null,
        trace: j.trace ?? null,
        source: { file: effective.model, line: 1 },
      }));
      return Response.json({
        protocol: 'talia-serve-v1',
        run: effective.check?.run ?? 1,
        selection: { scenario: asked.scenario ?? [], property: asked.property ?? [] },
        graph_kept: effective.check?.graph_kept ?? true,
        graph_omitted: effective.check?.graph_omitted ?? undefined,
        jobs,
        human: humanStandIn({ jobs }),
      });
    }
    if (pathname === '/api/check' && name.startsWith('view_')) {
      if (name === 'view_lease_lock_bug') {
        const rec = (await json('view-lease-lock-bug.check')) as {
          run?: number;
          graph_kept?: boolean;
          graph_omitted?: string | null;
          jobs?: ({ actual?: string } & Record<string, unknown>)[];
        };
        const jobs = (rec.jobs ?? []).map((job) => ({
          spec: 'main',
          expected: 'Holds',
          matched: job.actual === 'Holds',
          source: { file: 'lease_lock_bug.tal', line: 1 },
          ...job,
        }));
        return Response.json({
          protocol: 'talia-serve-v1',
          run: rec.run ?? 1,
          graph_kept: rec.graph_kept ?? true,
          graph_omitted: rec.graph_omitted ?? undefined,
          jobs,
          human: humanStandIn({ jobs }),
        });
      }
      return new Response(null, { status: 204 });
    }
    if (pathname === '/api/check' && name.startsWith('ref_')) {
      const key = name.slice(4);
      const all = (await json('refinement.recorded')) as Record<string, any>;
      const rec = all[key];
      if (!rec) return unavailable(`No saved refinement case ${key}.`);
      const asked = JSON.parse((await req.text()) || '{}') as {
        kept?: boolean;
        property?: string[];
        scenario?: string[];
      };
      if (asked.kept && keptCleared) return new Response(null, { status: 204 });
      const effective =
        key === 'omitted_specs' && asked.property?.includes('spec_lock.main') ? all.own_spec : rec;
      const jobs = (effective.check?.jobs ?? [['r.main', 'main', 'ToolError']]).map(
        ([property, scenario, actual]: [string, string, string]) => ({
          property,
          scenario,
          spec: 'main',
          expected: 'Holds',
          actual,
          matched: actual === 'Holds',
          states: effective.answer.state_count ?? null,
          transitions: null,
          source: { file: effective.model, line: 1 },
        }),
      );
      return Response.json({
        protocol: 'talia-serve-v1',
        run: effective.check?.run ?? 1,
        selection: { scenario: asked.scenario ?? [], property: asked.property ?? [] },
        graph_kept: effective.check?.graph_kept ?? true,
        graph_omitted: effective.check?.graph_omitted ?? undefined,
        jobs,
        human: humanStandIn({ jobs }),
      });
    }
    if (
      (pathname === '/api/check' || pathname.startsWith('/api/step/')) &&
      !(await Bun.file(`${fixtures}${name}.check.json`).exists())
    ) {
      return unavailable(`No saved check for ${name}.`);
    }
    if (pathname === '/api/check') {
      const report = await json(`${name}.check`);
      const asked = JSON.parse((await req.text()) || '{}');
      if (asked.scenario) {
        report.jobs = report.jobs.filter((job: { scenario: string }) =>
          asked.scenario.includes(job.scenario),
        );
      }
      if (report.graphs) {
        if (asked.scenario?.length === 1) report.graph = report.graphs[asked.scenario[0]];
        delete report.graphs;
      }
      if (!asked.graph) delete report.graph;
      // A recording made before the new shape is converted; a newer one is sent as it is.
      if (report.graph && !report.graph.variables) report.graph = sentGraph(report.graph);
      report.human = humanStandIn(report);
      return Response.json(report);
    }
    if (pathname === '/api/step/start') {
      const { scenario, walk } = await req.json();
      if (!validWalk(walk)) return badWalk();
      const graph = await graphOf(name, scenario);
      if (!graph)
        return unavailable(`The saved check for ${name} has no graph, so this dev page cannot step.`);
      return Response.json({
        protocol: 'talia-serve-v1',
        scenario,
        states: graph.states
          .filter((state) => state.initial)
          .map((state) => ({
            id: String(state.id),
            values: Object.entries(state.values).map(([key, value]) => ({ name: key, value })),
          })),
        diagnostics: [],
      });
    }
    if (pathname === '/api/step/successors') {
      const graph = await graphOf(name);
      if (!graph)
        return unavailable(`The saved check for ${name} has no graph, so this dev page cannot step.`);
      const { state: id, walk } = await req.json();
      if (!validWalk(walk)) return badWalk();
      const trace = (await json(`${name}.check`)).jobs.flatMap((job: any) => job.trace?.steps ?? []);
      const unknown = new Set<string>();
      const transitions = transitionsFrom(graph, await json(`${name}.model`), trace, String(id), unknown);
      if (unknown.size)
        console.warn(`${name}: no arguments recorded for ${[...unknown].join(', ')}; sent empty.`);
      return Response.json({ protocol: 'talia-serve-v1', state: id, transitions, diagnostics: [] });
    }
    return new Response('not found', { status: 404 });
  },
});

if (import.meta.main) console.log(`http://${liveHost}:${server.port}/${livePort ? '' : '?m=tickets'}`);
