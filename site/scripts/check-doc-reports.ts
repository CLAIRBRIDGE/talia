// Checks the report blocks of the docs pages against the program: each fenced block marked `report` that is listed
// here must be, line for line, what `talia` prints on standard output for the command beside it. A page shows such
// a block as typed text; this step is what holds the text to the program, so a change of the program's output fails
// `bun run verify` until the page follows.
//
// Usage: bun scripts/check-doc-reports.ts [path/to/talia]   (default binary: $TALIA_BIN; part of `bun run verify`)
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../..', import.meta.url));
const binary = process.argv[2] ?? process.env.TALIA_BIN;
if (!binary) {
  console.error('check-doc-reports: give the talia binary as the argument or in TALIA_BIN');
  process.exit(2);
}

/** What a block shows of the output: all of it, everything before the fingerprint note, lines by prefix,
    named specs, one job's lines, the first block of a multi-scenario report, or the paragraph (the lines up
    to the next empty line) that starts with the given words. */
type Part =
  | { all: true }
  | { beforeFingerprint: true }
  | { linesFrom: string[] }
  | { specs: string[] }
  | { job: string; spec?: string }
  | { firstScenario: true }
  | { beforeJob: string; spec: string }
  | { paragraph: string };

type FileSpec =
  | { name: string; block: number; page?: string }
  | { name: string; fragment: number; page?: string }
  | { name: string; build: (ctx: { talia: string[]; fragments: string[] }) => string };

type Run = {
  /** One or more files written into the temporary run directory, derived from the page's own fenced code blocks. */
  files: FileSpec[];
  args: string[];
  /** The n-th `report` block of the page (from 0), and the part of the output that it shows. */
  shows: { block: number; part: Part }[];
  /** The same for the n-th `text` block of the page: an output of a command that is not a check report. */
  texts?: { block: number; part: Part }[];
  /** The n-th `json` block of the page: a value of the `--json` report. With `subset`, the page may leave
      out keys of an object (the page says which); each key that it shows must have the program's value. */
  jsons?: { block: number; pick: (report: any) => unknown; subset?: boolean }[];
};

const sameJson = (shown: unknown, given: unknown, subset: boolean): boolean => {
  if (shown === null || given === null || typeof shown !== 'object' || typeof given !== 'object')
    return shown === given;
  if (Array.isArray(shown) || Array.isArray(given))
    return (
      Array.isArray(shown) &&
      Array.isArray(given) &&
      shown.length === given.length &&
      shown.every((item, i) => sameJson(item, given[i], subset))
    );
  const a = shown as Record<string, unknown>;
  const b = given as Record<string, unknown>;
  if (!subset && Object.keys(a).join() !== Object.keys(b).join()) return false;
  return Object.keys(a).every((key) => key in b && sameJson(a[key], b[key], subset));
};

const replaceBlock = (source: string, header: string, replacement: string): string => {
  const start = source.indexOf(header);
  if (start === -1) throw new Error(`block starting with ${JSON.stringify(header)} not found`);
  let depth = 0;
  let end = start;
  for (let i = start; i < source.length; i++) {
    if (source[i] === '{') depth++;
    else if (source[i] === '}') {
      depth--;
      if (depth === 0) {
        end = i + 1;
        break;
      }
    }
  }
  return `${source.slice(0, start)}${replacement}${source.slice(end)}`;
};

const PAGES: { page: string; runs: Run[] }[] = [
  {
    page: 'docs/learn/fairness.mdx',
    runs: [
      {
        files: [{ name: 'gate.tal', block: 1 }],
        args: ['check', 'gate.tal'],
        shows: [
          { block: 0, part: { linesFrom: ['warning:'] } },
          { block: 1, part: { specs: ['weak'] } },
          { block: 2, part: { specs: ['intermittent'] } },
          { block: 3, part: { specs: ['strong'] } },
        ],
      },
    ],
  },
  {
    page: 'docs/learn/symbolic-checking.mdx',
    runs: [
      {
        files: [{ name: 'counter.tal', block: 0 }],
        args: ['check', 'counter.tal', '--engine', 'symbolic', '--length', '10'],
        shows: [{ block: 0, part: { all: true } }],
      },
      {
        files: [{ name: 'counter.tal', block: 0 }],
        args: ['check', 'counter.tal', '--engine', 'symbolic', '--inductive', 'non_negative'],
        shows: [{ block: 1, part: { all: true } }],
      },
      {
        files: [{ name: 'counter.tal', block: 0 }],
        args: ['check', 'counter.tal', '--engine', 'symbolic', '--inductive', 'strengthened'],
        shows: [{ block: 2, part: { all: true } }],
      },
      {
        files: [{ name: 'gate.tal', block: 1, page: 'docs/learn/fairness.mdx' }],
        args: ['check', 'gate.tal', '--engine', 'symbolic', '--length', '6'],
        shows: [{ block: 3, part: { specs: ['intermittent', 'strong'] } }],
      },
    ],
  },
  {
    page: 'docs/learn/tutorial.md',
    runs: [
      {
        files: [
          { name: 'orders.tal', fragment: 0 },
          { name: 'orders-run.tal', fragment: 1 },
        ],
        args: ['check', '--deterministic', 'orders-run.tal'],
        shows: [{ block: 0, part: { all: true } }],
      },
      {
        files: [
          { name: 'orders.tal', fragment: 0 },
          { name: 'orders-run.tal', build: ({ fragments }) => `${fragments[1]}\n\n${fragments[2]}` },
        ],
        args: ['check', '--deterministic', 'orders-run.tal'],
        shows: [
          { block: 1, part: { linesFrom: ['warning:'] } },
          { block: 2, part: { job: 'paid_orders_leave_paid', spec: 'warehouse_works' } },
        ],
      },
      {
        files: [
          {
            name: 'orders.tal',
            build: ({ fragments }) => replaceBlock(fragments[0], 'action pay(order)', fragments[3]),
          },
          { name: 'orders-run.tal', build: ({ fragments }) => `${fragments[1]}\n\n${fragments[2]}` },
        ],
        args: ['check', '--deterministic', 'orders-run.tal'],
        shows: [{ block: 3, part: { beforeJob: 'something_ships', spec: 'main' } }],
      },
    ],
  },
  {
    page: 'docs/learn/properties.mdx',
    runs: [
      {
        files: [{ name: 'parking.tal', block: 0 }],
        args: ['check', '--deterministic', 'parking.tal'],
        shows: [{ block: 0, part: { beforeFingerprint: true } }],
      },
      {
        files: [
          {
            name: 'parking.tal',
            build: ({ talia, fragments }) => replaceBlock(talia[0], 'action open_gate', fragments[1]),
          },
        ],
        args: ['check', '--deterministic', 'parking.tal'],
        shows: [{ block: 1, part: { beforeFingerprint: true } }],
      },
      {
        files: [
          {
            name: 'parking.tal',
            build: ({ talia, fragments }) =>
              `${replaceBlock(talia[0], 'action enter', fragments[5])}\n\n${fragments[2]}\n\n${fragments[6]}`,
          },
        ],
        args: ['check', '--deterministic', 'parking.tal'],
        shows: [{ block: 2, part: { beforeFingerprint: true } }],
      },
      {
        files: [
          {
            name: 'parking.tal',
            build: ({ talia, fragments }) =>
              `${replaceBlock(talia[0], 'action enter', fragments[5])}\n\n${fragments[2]}\n\n${fragments[6]}\n\n${fragments[7]}`,
          },
        ],
        args: ['check', '--deterministic', 'parking.tal'],
        shows: [{ block: 3, part: { job: 'full_with_gate_open' } }],
      },
      {
        files: [
          {
            name: 'parking.tal',
            build: ({ talia, fragments }) =>
              `${replaceBlock(talia[0], 'action enter', fragments[5])}\n\n${fragments[2]}\n\n${fragments[6]}\n\n${fragments[9]}\n\n${fragments[7]}`,
          },
        ],
        args: ['check', '--deterministic', 'parking.tal'],
        shows: [{ block: 4, part: { job: 'open_gate_closes' } }],
      },
      {
        files: [{ name: 'parking.tal', block: 1 }],
        args: ['check', '--deterministic', 'parking.tal'],
        shows: [{ block: 5, part: { job: 'open_gate_closes', spec: 'gate_works' } }],
      },
    ],
  },
  {
    page: 'docs/learn/read-a-counterexample.md',
    runs: [
      {
        files: [{ name: 'lock.tal', block: 0 }],
        args: ['check', '--deterministic', 'lock.tal'],
        shows: [{ block: 0, part: { beforeFingerprint: true } }],
      },
      {
        files: [{ name: 'lock.tal', block: 0 }],
        args: ['check', '--json', '--deterministic', 'lock.tal'],
        shows: [],
        jsons: [{ block: 0, pick: (report) => report.jobs[1].trace.steps[2] }],
      },
      {
        files: [
          {
            name: 'lock.tal',
            build: ({ talia, fragments }) => replaceBlock(talia[0], 'action enter(p)', fragments[0]),
          },
        ],
        args: ['check', '--deterministic', 'lock.tal'],
        shows: [{ block: 1, part: { beforeFingerprint: true } }],
      },
      {
        files: [
          {
            name: 'lock.tal',
            build: ({ talia, fragments }) =>
              `${replaceBlock(talia[0], 'action enter(p)', fragments[0])}\n\n${fragments[1]}`,
          },
        ],
        args: ['check', '--deterministic', 'lock.tal'],
        shows: [{ block: 2, part: { all: true } }],
      },
    ],
  },
  {
    page: 'docs/learn/states-and-actions.mdx',
    runs: [
      {
        files: [{ name: 'lift.tal', block: 0 }],
        args: ['check', '--deterministic', 'lift.tal'],
        shows: [{ block: 0, part: { beforeFingerprint: true } }],
      },
      {
        files: [{ name: 'lift.tal', block: 1 }],
        args: ['check', '--deterministic', 'lift.tal'],
        shows: [{ block: 1, part: { beforeFingerprint: true } }],
      },
      {
        files: [{ name: 'lift.tal', block: 0 }],
        args: ['view', '--graph', 'lift.tal'],
        shows: [],
        texts: [{ block: 0, part: { paragraph: 'State graph' } }],
      },
      {
        files: [{ name: 'lift.tal', block: 0 }],
        args: ['view', 'lift.tal'],
        shows: [],
        texts: [{ block: 1, part: { paragraph: 'State machines' } }],
      },
    ],
  },
  {
    page: 'docs/learn/scale-up-a-model.mdx',
    runs: [
      {
        files: [{ name: 'counters.tal', block: 0 }],
        args: ['check', '--deterministic', 'counters.tal'],
        shows: [{ block: 0, part: { beforeFingerprint: true } }],
      },
      {
        files: [
          {
            name: 'counters.tal',
            build: ({ talia, fragments }) => replaceBlock(talia[0], 'spec main', fragments[0]),
          },
        ],
        args: ['check', '--deterministic', 'counters.tal'],
        shows: [{ block: 1, part: { linesFrom: ['warning:', 'help:'] } }],
      },
      {
        files: [
          {
            name: 'counters.tal',
            build: ({ talia, fragments }) => replaceBlock(talia[0], 'spec main', fragments[2]),
          },
        ],
        args: ['check', '--deterministic', 'counters.tal'],
        shows: [{ block: 2, part: { beforeFingerprint: true } }],
      },
      {
        files: [{ name: 'queue.tal', block: 1 }],
        args: ['check', '--deterministic', 'queue.tal'],
        shows: [{ block: 3, part: { beforeFingerprint: true } }],
      },
      {
        files: [{ name: 'counters.tal', block: 0 }],
        args: ['check', '--deterministic', 'counters.tal', '--max-states', '100'],
        shows: [{ block: 4, part: { beforeFingerprint: true } }],
      },
      {
        files: [{ name: 'counters.tal', block: 0 }],
        args: ['check', '--json', '--deterministic', 'counters.tal', '--max-states', '100'],
        shows: [],
        jsons: [
          {
            block: 0,
            subset: true,
            pick: (report) =>
              report.jobs.find((job: any) => job.property === 'below_limit' && job.scenario === 'four_workers'),
          },
        ],
      },
      {
        files: [{ name: 'counters.tal', block: 0 }],
        args: [
          'check',
          'counters.tal',
          '--scenario',
          'four_workers',
          '--simulate',
          '100',
          '--depth',
          '20',
          '--seed',
          '42',
        ],
        shows: [{ block: 5, part: { all: true } }],
      },
      {
        files: [{ name: 'counters.tal', block: 0 }],
        args: ['check', 'counters.tal', '--engine', 'symbolic', '--length', '10'],
        shows: [{ block: 6, part: { firstScenario: true } }],
      },
    ],
  },
  {
    page: 'docs/reference/modules-and-refinement.md',
    runs: [
      {
        files: [
          {
            name: 'lock.tal',
            build: ({ fragments }) => {
              const src = fragments.find((f) => f.startsWith('# lock.tal:'));
              if (!src) throw new Error('missing lock.tal fragment');
              return src;
            },
          },
          {
            name: 'lease_lock.tal',
            build: ({ fragments }) => {
              const base = fragments.find((f) => f.startsWith('# lease_lock.tal:'));
              const buggyAcquire = fragments.find((f) => f.includes('require ttl <= 1'));
              if (!base || !buggyAcquire) throw new Error('missing lease_lock.tal or buggy acquire fragment');
              return replaceBlock(base, 'action acquire(c: Int)', buggyAcquire);
            },
          },
        ],
        args: ['check', '--json', '--deterministic', '--exact', 'lease_lock.tal'],
        shows: [],
        jsons: [
          {
            block: 0,
            pick: (report) => {
              const job = report.jobs.find((j: any) => j.property === 'spec_lock.main');
              return job.trace.steps[job.trace.steps.length - 1].mapped;
            },
          },
        ],
      },
    ],
  },
];

const fenced = (text: string, mark: string) =>
  [...text.matchAll(new RegExp(`^\`\`\`${mark}\\n([\\s\\S]*?)\\n\`\`\`$`, 'gm'))].map((m) => m[1]);

const stripFingerprint = (output: string): string => {
  const cut = output.indexOf('\nfingerprint mode:');
  return (cut === -1 ? output : output.slice(0, cut)).trim();
};

const specSection = (output: string, spec: string): string => {
  const parts = stripFingerprint(output).split('\n\n');
  const found = parts.find((p) => new RegExp(`^\\S+, spec ${spec}\\b`, 'm').test(p));
  if (!found) throw new Error(`the output has no part for the spec ${spec}`);
  return found.slice(found.search(new RegExp(`^\\S+, spec ${spec}\\b`, 'm')));
};

function part(output: string, what: Part): string {
  if ('all' in what) return output.trim();
  if ('beforeFingerprint' in what) return stripFingerprint(output);
  if ('linesFrom' in what)
    return output
      .split('\n')
      .filter((line) => what.linesFrom.some((prefix) => line.startsWith(prefix)))
      .join('\n');
  if ('specs' in what) return what.specs.map((spec) => specSection(output, spec)).join('\n\n');
  if ('paragraph' in what) {
    const found = output.split('\n\n').find((p) => p.startsWith(what.paragraph));
    if (!found) throw new Error(`the output has no paragraph that starts with ${JSON.stringify(what.paragraph)}`);
    return found.trimEnd();
  }
  if ('firstScenario' in what) return stripFingerprint(output).split('\n\n')[0];
  if ('beforeJob' in what) {
    const section = specSection(output, what.spec);
    const lines = section.split('\n');
    const cut = lines.findIndex((line) => new RegExp(`^[✓✗•]\\s+${what.beforeJob}\\b`).test(line));
    if (cut === -1) throw new Error(`spec ${what.spec} has no job ${what.beforeJob}`);
    return lines.slice(0, cut).join('\n');
  }
  const section = what.spec ? specSection(output, what.spec) : stripFingerprint(output);
  const lines = section.split('\n');
  const start = lines.findIndex((line) => new RegExp(`^[✓✗•]\\s+${what.job}\\b`).test(line));
  if (start === -1) throw new Error(`output has no job ${what.job}`);
  let end = start + 1;
  while (end < lines.length && lines[end].startsWith('  ')) end++;
  return lines.slice(start, end).join('\n');
}

const problems: string[] = [];
let checked = 0;
for (const { page, runs } of PAGES) {
  const text = readFileSync(resolve(root, page), 'utf8');
  const reports = fenced(text, 'report');
  const texts = fenced(text, 'text');
  const jsons = fenced(text, 'json');
  const talia = fenced(text, 'talia');
  const fragments = fenced(text, 'talia fragment');
  const listed = new Set(runs.flatMap((run) => run.shows.map((s) => s.block)));
  for (let i = 0; i < reports.length; i++)
    if (!listed.has(i)) problems.push(`${page}: report block ${i} has no command in scripts/check-doc-reports.ts`);
  for (const run of runs) {
    const dir = mkdtempSync(join(tmpdir(), 'talia-doc-report-'));
    try {
      for (const f of run.files) {
        let content: string | undefined;
        if ('build' in f) {
          content = f.build({ talia, fragments });
        } else if ('fragment' in f) {
          const from = f.page ? fenced(readFileSync(resolve(root, f.page), 'utf8'), 'talia fragment') : fragments;
          content = from[f.fragment];
        } else {
          const from = f.page ? fenced(readFileSync(resolve(root, f.page), 'utf8'), 'talia') : talia;
          content = from[f.block];
        }
        if (content === undefined) throw new Error(`${page}: missing source block for ${f.name}`);
        writeFileSync(join(dir, f.name), `${content}\n`);
      }
      // The memory limit keeps the run small; it changes nothing on standard output.
      const limit = run.args[0] === 'check' ? ['--memory-limit', '2048'] : [];
      const result = spawnSync(resolve(binary), [...run.args, ...limit], {
        cwd: dir,
        encoding: 'utf8',
      });
      const command = `talia ${run.args.join(' ')}`;
      if (result.error) throw result.error;
      const held = [
        ...run.shows.map((s) => ({ ...s, kind: 'report', from: reports })),
        ...(run.texts ?? []).map((s) => ({ ...s, kind: 'text', from: texts })),
      ];
      for (const { block, part: what, kind, from } of held) {
        checked++;
        const shown = from[block];
        const given = part(result.stdout, what);
        if (shown === undefined) problems.push(`${page}: no ${kind} block ${block} for \`${command}\``);
        else if (shown !== given)
          problems.push(
            `${page}: ${kind} block ${block} is not the output of \`${command}\`:\n--- the page\n${shown}\n--- the program\n${given}`,
          );
      }
      for (const { block, pick, subset } of run.jsons ?? []) {
        checked++;
        const shown = jsons[block];
        const given = pick(JSON.parse(result.stdout));
        if (shown === undefined) problems.push(`${page}: no json block ${block} for \`${command}\``);
        else if (!sameJson(JSON.parse(shown), given, subset ?? false))
          problems.push(
            `${page}: json block ${block} is not the value of \`${command}\`:\n--- the page\n${shown}\n--- the program\n${JSON.stringify(given, null, 2)}`,
          );
      }
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
}
// A report block on any other docs page has no command here, so nothing holds it: it fails too.
const known = new Set(PAGES.map(({ page }) => page));
const walk = (dir: string): string[] =>
  readdirSync(resolve(root, dir), { withFileTypes: true }).flatMap((entry) =>
    entry.isDirectory() ? walk(`${dir}/${entry.name}`) : /\.mdx?$/.test(entry.name) ? [`${dir}/${entry.name}`] : [],
  );
for (const page of walk('docs'))
  if (!known.has(page) && fenced(readFileSync(resolve(root, page), 'utf8'), 'report').length)
    problems.push(`${page}: it has a report block, and scripts/check-doc-reports.ts has no command for the page`);
if (problems.length) {
  console.error(`A report block of a docs page is not what the program prints:\n${problems.join('\n')}`);
  process.exit(1);
}
console.log(`The ${checked} held output blocks of the docs pages are the program's output, line for line.`);
