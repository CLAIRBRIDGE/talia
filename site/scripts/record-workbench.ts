/// <reference types="bun" />
// Run with bun scripts/record-workbench.ts path/to/talia. The site serves only fixed
// examples. Keep the checker and stepping API out of the deployed site.
import { basename, dirname, resolve } from 'node:path';
import { drawModel } from '../../serve-ui/src/layout';
import type { Walks } from '../../serve-ui/src/recording';
import type { BlockedAction, ModelPayload, Report, StepState, Transition } from '../../serve-ui/src/types';

const root = resolve(import.meta.dir, '../..');
const binary = process.argv[2] || process.env.TALIA_BIN || Bun.which('talia');
if (!binary) throw Error('Pass the path to talia as the first argument.');
const bin = resolve(binary);

async function record(name: string, file: string) {
  const path = resolve(root, file);
  const child = Bun.spawn([bin, 'serve', basename(path), '--port', '49841'], {
    cwd: dirname(path),
    stdout: 'pipe',
    stderr: 'inherit',
  });
  try {
    const { value } = await child.stdout.getReader().read();
    const line = new TextDecoder().decode(value);
    const origin = line.match(/Serving (http:\/\/127\.0\.0\.1:\d+)\//)?.[1];
    if (!origin) throw Error(`Cannot start Talia: ${line}`);
    async function ask(route: string, body?: object | string) {
      const result = await fetch(`${origin}/api/${route}`, {
        method: body ? 'POST' : 'GET',
        headers: {
          'Content-Type': typeof body === 'string' ? 'text/plain' : 'application/json',
          Origin: origin as string,
        },
        body: typeof body === 'string' ? body : JSON.stringify(body),
      });
      if (!result.ok) throw Error(`${route} ${result.status}: ${await result.text()}`);
      return result;
    }
    const payload = (await (await ask('model')).json()) as ModelPayload;
    if (!payload.model) throw Error(`Missing model ${file}`);
    const report = (await (
      await ask('check', name === 'ci' ? { graph: true, decision_flow: true, human: true } : { human: true })
    ).json()) as Report;
    if (!report.jobs.every((j) => j.matched) || (name === 'ci' && !report.decision_flow))
      throw Error(`Unexpected result ${file}`);
    const graph = await (
      await ask('graph', {
        scenario: report.selection?.scenario ?? [],
        property: report.selection?.property ?? [],
        file: false,
        ...(report.run != null ? { run: report.run } : {}),
      })
    ).json();
    const layouts: Record<string, string> = {};
    const error = await drawModel(payload.model, async (input) => {
      const output = await (await ask('layout', input)).text();
      layouts[input] = output;
      return output;
    });
    if (error) throw Error(error);
    const walks: Walks = {};
    for (const scenario of payload.scenarios ?? []) {
      const walk = 'static-example';
      const { states } = (await (await ask('step/start', { scenario, walk })).json()) as { states: StepState[] };
      if (!states.length || states.some((state, i) => state.id !== String(i)))
        throw Error('Expected consecutive step IDs');
      // Store each initial value once per column. Most columns are constant.
      const initial = states[0].values.map(({ name }, i) => {
        const values = states.map((state) => state.values[i].value);
        const domain = [...new Set(values)];
        return { name, domain, codes: domain.length > 1 ? values.map((v) => domain.indexOf(v)) : undefined };
      });
      // A native stepping session gives its states consecutive IDs. The same
      // changes and blocked guards often occur in thousands of different states.
      const responses = new Map<string, number>();
      const successors: number[][] = [];
      let total = states.length;
      for (let i = 0; i < total; i++) {
        const { transitions, step_takes, blocked } = (await (
          await ask('step/successors', { walk, state: String(i) })
        ).json()) as {
          transitions: Transition[];
          step_takes: Record<string, boolean>;
          blocked: BlockedAction[];
        };
        const reply = JSON.stringify({
          step_takes,
          blocked,
          transitions: transitions.map(({ successor, ...rest }) => rest),
        });
        if (!responses.has(reply)) responses.set(reply, responses.size);
        const targets = transitions.map((t) => Number(t.successor));
        total = Math.max(total, ...targets.map((id) => id + 1));
        successors.push([responses.get(reply) as number, ...targets]);
        if (i % 5000 === 0) console.log(name, scenario, i, 'of', total);
      }
      walks[scenario] = {
        initial,
        count: states.length,
        replies: [...responses.keys()].map((t) => JSON.parse(t)),
        successors,
      };
    }
    const dir = resolve(root, 'site/lib/recorded/workbench');
    await Bun.write(
      resolve(dir, `${name}.json`),
      `${JSON.stringify({ payload, layouts, report: { ...report, cached: true }, graph })}\n`,
    );
    await Bun.write(resolve(dir, `${name}-steps.json`), `${JSON.stringify(walks)}\n`);
  } finally {
    child.kill();
    await child.exited;
  }
}
await record('orders', 'skills/talia/models/orders-run.tal');
await record('ci', 'tests/self/ci/gha_ci.tal');
