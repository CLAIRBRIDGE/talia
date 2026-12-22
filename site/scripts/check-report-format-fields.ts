// Checks the JSON field tables in docs/reference/report-format.md against the real keys emitted by `talia check --json`
// and `talia view --json`. Fails if the program emits any undocumented key, or if a documented key in the exercised
// tables is no longer emitted by the program.
//
// Usage: bun scripts/check-report-format-fields.ts [path/to/talia]   (default binary: $TALIA_BIN; part of `bun run verify`)
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../..', import.meta.url));
const binary = process.argv[2] ?? process.env.TALIA_BIN;
if (!binary) {
  console.error('check-report-format-fields: give the talia binary as the argument or in TALIA_BIN');
  process.exit(2);
}
const bin = resolve(binary);

const doc = readFileSync(resolve(root, 'docs/reference/report-format.md'), 'utf8');

/** Returns the text between a heading line and the next heading of the same or higher level. */
function section(heading: string, parentHeading?: string): string {
  let scope = doc;
  if (parentHeading) {
    const pIdx = doc.indexOf(`\n${parentHeading}\n`);
    if (pIdx < 0) throw new Error(`Parent heading not found in report-format.md: ${parentHeading}`);
    const pLevel = parentHeading.match(/^#+/)?.[0].length ?? 2;
    const afterParent = doc.slice(pIdx + 1);
    const nextPeer = afterParent.slice(parentHeading.length).search(new RegExp(`\n#{1,${pLevel}} `));
    scope = nextPeer < 0 ? afterParent : afterParent.slice(0, parentHeading.length + nextPeer);
  }
  const idx = scope.indexOf(`\n${heading}\n`);
  const start = idx >= 0 ? idx + 1 : scope.startsWith(`${heading}\n`) ? 0 : -1;
  if (start < 0) throw new Error(`Heading not found in report-format.md: ${heading}`);
  const level = heading.match(/^#+/)?.[0].length ?? 3;
  const rest = scope.slice(start + heading.length);
  const next = rest.search(new RegExp(`\n#{1,${level}} `));
  return next < 0 ? rest : rest.slice(0, next);
}

/** Extracts backticked field names from the first column of the first markdown table in `text`. */
function tableFirstColKeys(text: string, tableIndex = 0): Set<string> {
  const lines = text.split('\n');
  let seen = -1;
  let inTable = false;
  const keys = new Set<string>();
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i].trim();
    if (!inTable && line.startsWith('|') && i + 1 < lines.length && lines[i + 1].trim().startsWith('| ---')) {
      seen++;
      inTable = true;
      i++; // skip separator
      continue;
    }
    if (inTable) {
      if (!line.startsWith('|')) {
        if (seen === tableIndex) break;
        inTable = false;
        continue;
      }
      if (seen === tableIndex) {
        const firstCol = line.split('|')[1]?.trim() ?? '';
        for (const m of firstCol.matchAll(/`([a-zA-Z0-9_]+)`/g)) keys.add(m[1]);
      }
    }
  }
  if (!keys.size) throw new Error(`No keys parsed from table ${tableIndex} of section:\n${text.slice(0, 200)}`);
  return keys;
}

/** Extracts backticked field names from the second column of a row matching `rowName` in the given table. */
function nestedRowKeys(text: string, rowName: string, tableIndex = 0): Set<string> {
  const lines = text.split('\n');
  let seen = -1;
  let inTable = false;
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i].trim();
    if (!inTable && line.startsWith('|') && i + 1 < lines.length && lines[i + 1].trim().startsWith('| ---')) {
      seen++;
      inTable = true;
      i++;
      continue;
    }
    if (inTable) {
      if (!line.startsWith('|')) {
        if (seen === tableIndex) break;
        inTable = false;
        continue;
      }
      if (seen === tableIndex) {
        const cols = line.split('|').map((c) => c.trim());
        if (cols[1] === rowName) {
          const keys = new Set<string>();
          for (const m of (cols[2] ?? '').matchAll(/`([a-zA-Z0-9_]+)`/g)) keys.add(m[1]);
          return keys;
        }
      }
    }
  }
  throw new Error(`Row ${JSON.stringify(rowName)} not found in table ${tableIndex}`);
}

type JsonObj = Record<string, unknown>;

function asObj(v: unknown): JsonObj | null {
  return v && typeof v === 'object' && !Array.isArray(v) ? (v as JsonObj) : null;
}

function asArray(v: unknown): JsonObj[] {
  return Array.isArray(v) ? (v.filter((x) => asObj(x) !== null) as JsonObj[]) : [];
}

function runJson(files: Record<string, string>, args: string[], cwdOverride?: string): JsonObj {
  if (cwdOverride) {
    const r = spawnSync(bin, args, { cwd: cwdOverride, encoding: 'utf8', maxBuffer: 1 << 26 });
    if (r.error) throw r.error;
    return JSON.parse(r.stdout) as JsonObj;
  }
  const dir = mkdtempSync(join(tmpdir(), 'talia-fmt-check-'));
  try {
    for (const [name, content] of Object.entries(files)) writeFileSync(join(dir, name), content);
    const r = spawnSync(bin, args, { cwd: dir, encoding: 'utf8', maxBuffer: 1 << 26 });
    if (r.error) throw r.error;
    if (!r.stdout.trim()) throw new Error(`talia ${args.join(' ')} produced empty stdout (stderr: ${r.stderr})`);
    return JSON.parse(r.stdout) as JsonObj;
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

// Parse documented field sets from docs/reference/report-format.md.
const nestedTable = section('### Nested fields', '## `talia-check-v1` JSON');
const machineSection = section('### Machine', '## `talia-view-v1` JSON');

const docFields = {
  checkReport: tableFirstColKeys(section('### Report fields', '## `talia-check-v1` JSON')),
  checkJob: tableFirstColKeys(section('### Job fields', '## `talia-check-v1` JSON')),
  checkBound: tableFirstColKeys(section('## Static bound: `talia-bound-v1`')),
  checkGraph: tableFirstColKeys(section('### Optional explored graph', '## `talia-check-v1` JSON')),
  checkView: tableFirstColKeys(section('### The view of a job', '## `talia-check-v1` JSON')),
  checkOptimize: tableFirstColKeys(section('### The `optimize` entries', '## `talia-check-v1` JSON')),
  checkFingerprintWarn: new Set([
    'kind',
    'message',
    'source',
    ...tableFirstColKeys(section('### Warnings', '## `talia-check-v1` JSON'), 1),
  ]),
  checkSelection: new Set(['scenario', 'property', 'selected', 'total']),
  checkSpan: nestedRowKeys(nestedTable, 'source span'),
  checkTrace: nestedRowKeys(nestedTable, 'trace'),
  checkStep: nestedRowKeys(nestedTable, 'step'),
  checkAction: nestedRowKeys(nestedTable, 'action'),
  checkArgument: new Set(['name', 'value', 'role']),
  checkChange: nestedRowKeys(nestedTable, 'change'),
  checkDiagnosis: nestedRowKeys(nestedTable, 'diagnosis'),
  checkDiagnosisAction: nestedRowKeys(nestedTable, 'diagnosis action'),
  checkReplay: nestedRowKeys(nestedTable, 'replay mark'),
  checkTransitionSite: nestedRowKeys(nestedTable, 'transition site'),
  checkSourceFile: nestedRowKeys(nestedTable, 'source file'),
  checkSymmetry: new Set(['group_size', 'orbits', 'not_applied']),
  checkIncomplete: new Set(['budget', 'states', 'transitions', 'elapsed_ms']),
  viewTop: tableFirstColKeys(section('### Top-level fields', '## `talia-view-v1` JSON')),
  viewState: tableFirstColKeys(section('### State', '## `talia-view-v1` JSON')),
  viewMachine: tableFirstColKeys(machineSection, 0),
  viewInstances: nestedRowKeys(machineSection, 'instances', 1),
  viewNode: nestedRowKeys(machineSection, 'node', 1),
  viewEdge: nestedRowKeys(machineSection, 'edge', 1),
  viewTarget: new Set(['kind', 'name', 'source']),
  viewWrite: nestedRowKeys(machineSection, 'write', 1),
  viewAction: tableFirstColKeys(section('### Action', '## `talia-view-v1` JSON'), 0),
  viewFlow: tableFirstColKeys(section('### Flow', '## `talia-view-v1` JSON')),
  viewGraph: tableFirstColKeys(section('### Graph', '## `talia-view-v1` JSON')),
  viewProperty: tableFirstColKeys(section('### Property', '## `talia-view-v1` JSON')),
};

// Filter non-field prose tokens (enum values, Talia keywords) out of prose-described nested table rows.
const NON_FIELD_PROSE_TOKENS: Partial<Record<keyof typeof docFields, Set<string>>> = {
  checkTrace: new Set(['null', 'kind', 'loop', 'stuttering']),
  checkStep: new Set(['when', 'choose', 'else']),
  checkAction: new Set(['index', 'argument', 'choose', 'false', 'value', 'role']),
  checkChange: new Set(['null']),
  checkDiagnosis: new Set([
    'fairness_gap',
    'deadlock_like_end',
    'no_fairness_gap',
    'no_fairness_stuttering',
    'view_step',
    'view_loop',
  ]),
  checkDiagnosisAction: new Set([
    'continuous',
    'intermittent',
    'no_change',
    'step_cannot_take',
    'false',
    'step',
    'require',
  ]),
  checkTransitionSite: new Set(['choose', 'action']),
  viewNode: new Set(['any', 'variant', 'bool']),
  viewEdge: new Set(['any', 'all', 'when', 'else']),
  viewWrite: new Set(['adds', 'e']),
};
for (const [group, drop] of Object.entries(NON_FIELD_PROSE_TOKENS) as [keyof typeof docFields, Set<string>][]) {
  for (const tok of drop) docFields[group].delete(tok);
}

// Verify explicitly enumerated non-table field sets appear in their own narrow subsection.
const problems: string[] = [];
const narrowCheck: [keyof typeof docFields, string][] = [
  ['checkSelection', section('### Report fields', '## `talia-check-v1` JSON')],
  ['checkArgument', nestedTable],
  ['checkSymmetry', section('#### The `symmetry` object', '## `talia-check-v1` JSON')],
  ['checkIncomplete', section('#### Budget stops and incomplete jobs', '## `talia-check-v1` JSON')],
  ['viewTarget', machineSection],
];
for (const [group, scope] of narrowCheck) {
  for (const key of docFields[group]) {
    if (!scope.includes(`\`${key}\``) && !scope.includes(`"${key}"`)) {
      problems.push(`report-format.md: expected documented key "${key}" for ${group} to appear in its subsection`);
    }
  }
}

// Track all observed keys across real `talia check --json` and `talia view --json` runs.
const observed: Record<keyof typeof docFields, Set<string>> = Object.fromEntries(
  Object.keys(docFields).map((k) => [k, new Set<string>()]),
) as Record<keyof typeof docFields, Set<string>>;

function record(group: keyof typeof docFields, obj: unknown, context: string) {
  if (!obj || typeof obj !== 'object' || Array.isArray(obj)) return;
  const allowed = docFields[group];
  for (const key of Object.keys(obj as Record<string, unknown>)) {
    observed[group].add(key);
    if (!allowed.has(key)) {
      problems.push(`${context}: program emitted undocumented key "${key}" in ${group}`);
    }
  }
}

function inspectCheckReport(report: JsonObj, label: string) {
  record('checkReport', report, label);
  if (report.bound) record('checkBound', report.bound, `${label}.bound`);
  if (report.graph) record('checkGraph', report.graph, `${label}.graph`);
  if (report.selection) record('checkSelection', report.selection, `${label}.selection`);
  for (const opt of asArray(report.optimize)) record('checkOptimize', opt, `${label}.optimize`);
  for (const src of asArray(report.sources)) record('checkSourceFile', src, `${label}.sources`);
  for (const w of asArray(report.warnings)) {
    if (w.kind === 'fingerprint_collision') record('checkFingerprintWarn', w, `${label}.warnings[fp]`);
    if (w.source) record('checkSpan', w.source, `${label}.warnings.source`);
  }
  const visitJob = (job: JsonObj, path: string) => {
    record('checkJob', job, path);
    if (job.source) record('checkSpan', job.source, `${path}.source`);
    if (job.incomplete) record('checkIncomplete', job.incomplete, `${path}.incomplete`);
    if (job.symmetry) record('checkSymmetry', job.symmetry, `${path}.symmetry`);
    if (job.view) record('checkView', job.view, `${path}.view`);
    if (job.replay) record('checkReplay', job.replay, `${path}.replay`);
    for (const site of asArray(job.transitions_by_site)) {
      record('checkTransitionSite', site, `${path}.transitions_by_site`);
      if (site.location) record('checkSpan', site.location, `${path}.transitions_by_site.location`);
    }
    const diag = asObj(job.diagnosis);
    if (diag) {
      record('checkDiagnosis', diag, `${path}.diagnosis`);
      for (const da of asArray(diag.actions)) {
        record('checkDiagnosisAction', da, `${path}.diagnosis.actions`);
      }
    }
    const trace = asObj(job.trace);
    if (trace) {
      record('checkTrace', trace, `${path}.trace`);
      for (const st of asArray(trace.steps)) {
        record('checkStep', st, `${path}.trace.steps`);
        const act = asObj(st.action);
        if (act) {
          record('checkAction', act, `${path}.trace.steps.action`);
          if (act.source) record('checkSpan', act.source, `${path}.trace.steps.action.source`);
          for (const arg of asArray(act.arguments)) {
            record('checkArgument', arg, `${path}.trace.steps.action.arguments`);
          }
        }
        for (const ch of asArray(st.changes)) record('checkChange', ch, `${path}.trace.steps.changes`);
      }
    }
    for (const sub of asArray(job.index_results)) visitJob(sub, `${path}.index_results`);
  };
  for (const job of asArray(report.jobs)) visitJob(job, `${label}.jobs[${String(job.property)}]`);
}

function inspectViewReport(view: JsonObj, label: string) {
  record('viewTop', view, label);
  for (const st of asArray(view.state)) record('viewState', st, `${label}.state`);
  for (const m of asArray(view.machines)) {
    record('viewMachine', m, `${label}.machines[${String(m.state)}]`);
    if (m.instances) record('viewInstances', m.instances, `${label}.machines[${String(m.state)}].instances`);
    for (const n of asArray(m.nodes)) record('viewNode', n, `${label}.machines[${String(m.state)}].nodes`);
    for (const e of asArray(m.edges)) {
      record('viewEdge', e, `${label}.machines[${String(m.state)}].edges`);
      if (e.to) record('viewTarget', e.to, `${label}.machines[${String(m.state)}].edges.to`);
      for (const w of asArray(e.delta)) record('viewWrite', w, `${label}.machines[${String(m.state)}].edges.delta`);
      for (const w of asArray(e.delta_full))
        record('viewWrite', w, `${label}.machines[${String(m.state)}].edges.delta_full`);
    }
  }
  for (const a of asArray(view.actions)) record('viewAction', a, `${label}.actions[${String(a.name)}]`);
  for (const f of asArray(view.flow)) record('viewFlow', f, `${label}.flow`);
  if (view.graph) record('viewGraph', view.graph, `${label}.graph`);
  for (const p of asArray(view.properties)) record('viewProperty', p, `${label}.properties[${String(p.name)}]`);
}

// 1. Plain fingerprint check + violation trace + branch + step invariant + constraint clause
const doorModel = `
type Mode {
  Closed
  Open
}
state mode: Mode
state opens: 0..4
init { mode = Closed
  opens = 0 }
action toggle {
  when mode == Closed {
    require opens < 4
    next {
      mode' = Open
      opens' = opens + 1
    }
  } else {
    next { mode' = Closed }
  }
}
step { toggle }
derived small_opens = opens <= 3
invariant few_opens { opens < 2 }
invariant mono { opens' >= opens }
spec main {
  constraint small_opens
  allow Deadlock
}
`;
inspectCheckReport(runJson({ 'door.tal': doorModel }, ['check', '--json', 'door.tal']), 'door-default');
inspectCheckReport(
  runJson({ 'door.tal': doorModel }, [
    'check',
    '--json',
    '--deterministic',
    '--exact',
    '--graph',
    '--no-source-text',
    'door.tal',
  ]),
  'door-graph',
);
inspectCheckReport(
  runJson({ 'door.tal': doorModel }, ['check', '--json', '--max-states', '2', 'door.tal']),
  'door-stopped',
);

const graphDir = mkdtempSync(join(tmpdir(), 'talia-gdir-'));
try {
  inspectCheckReport(
    runJson({ 'door.tal': doorModel }, ['check', '--json', '--graph-dir', graphDir, 'door.tal']),
    'door-graph-dir',
  );
} finally {
  rmSync(graphDir, { recursive: true, force: true });
}

// 2. Symmetry + view (unknown and proved_unsafe) + temporal liveness diagnosis + depends_on + dependency_note
const symViewLiveModel = `
type Node {
  A
  B
}
const nodes = {A, B}
state active[nodes]: Bool
state x: 0..2
state y: 0..1
init { active |-> False
  x = 0
  y = 0 }
action flip(n: Node) {
  require !active[n]
  next { active'[n] = True }
}
action step_xy {
  require x < 2
  next { x' = x + 1
    y' = 1 - y }
}
action idle { next {} }
step {
  choose {
    choose n in nodes { flip(n) }
    step_xy
    idle
  }
}
derived parity = x % 2
temporal reach_two { eventually { x == 2 } }
temporal two_all {
  all n in nodes { eventually { active[n] } } && all m in nodes { eventually { active[m] } }
}
invariant ok { x <= 2 }
spec sym_spec {
  symmetric nodes
  allow Deadlock
}
spec view_spec {
  view parity
  allow Deadlock
}
spec live_spec {
  allow Deadlock
  fair step_xy
}
spec unfair_spec {
  allow Deadlock
}
`;
inspectCheckReport(runJson({ 'svl.tal': symViewLiveModel }, ['check', '--json', 'svl.tal']), 'sym-view-live');

const unsafeViewModel = `
state x: 0..2
init { x = 0 }
action up {
  require x < 2
  next { x' = x + 1 }
}
step { up }
derived parity = x % 2
temporal never_two { always { x != 2 } }
spec main {
  view parity
  allow Deadlock
}
`;
inspectCheckReport(runJson({ 'uview.tal': unsafeViewModel }, ['check', '--json', 'uview.tal']), 'unsafe-view');

// 3. Refinement + mapped assert (`fits`, `kind: "assert"`, `mapped`) + indexed instance (`index_results`)
const cellMod = `
pub state n: 0..2
init { n = 0 }
pub action go(k: Int) {
  require n == 0 && k in 1..2
  assert not_two { k != 2 }
  next { n' = 1 }
}
step { choose k in 1..2 { go(k) } }
pub invariant small { n <= 1 }
pub reach reached { n == 1 }
spec main { allow Deadlock }
`;
const mappedMain = `
use cell
state x: 0..2
inst c = cell() maps { n = x }
inst cs[i in 1..2] = cell()
init { x = 0 }
action inc {
  require x == 0
  next { x' = 1 }
}
step {
  choose {
    inc
    choose i in 1..2 { cs[i].go(1) }
  }
}
spec main {
  allow Deadlock
  refines c.main
}
`;
inspectCheckReport(
  runJson({ 'cell.tal': cellMod, 'main.tal': mappedMain }, ['check', '--json', 'main.tal']),
  'mapped-indexed',
);

// 4. `talia view --json` (Paxos for flow + enum machines + actions + properties) & `talia view --json --graph` (door + temporal)
inspectViewReport(runJson({}, ['view', '--json', 'examples/public/ports/Paxos/model.tal'], root), 'view-paxos');
inspectViewReport(runJson({ 'door.tal': doorModel }, ['view', '--json', '--graph', 'door.tal']), 'view-door-graph');
inspectViewReport(runJson({ 'svl.tal': symViewLiveModel }, ['view', '--json', 'svl.tal']), 'view-svl');

// Verify documented fields are not stale across ALL shapes: every documented key must be emitted
// by at least one run unless explicitly listed as requiring an external tool or rare failure mode.
const externalOrRare: Partial<Record<keyof typeof docFields, Set<string>>> = {
  checkReport: new Set(['certificate', 'comparison']),
  checkJob: new Set(['dependency_note']),
  checkView: new Set(['tlc_rule']),
  checkAction: new Set(['arguments_known']),
  checkDiagnosis: new Set(['loop_actions']),
  checkDiagnosisAction: new Set(['clause', 'step_calls', 'own_guard']),
  checkReplay: new Set(['fault', 'not_checked']),
};
for (const [group, allowed] of Object.entries(docFields) as [keyof typeof docFields, Set<string>][]) {
  const skip = externalOrRare[group] ?? new Set<string>();
  for (const key of allowed) {
    if (!skip.has(key) && !observed[group].has(key)) {
      problems.push(`report-format.md: documented key "${key}" in ${group} was never emitted by any test run`);
    }
  }
}

if (problems.length) {
  console.error(`JSON format documentation mismatch:\n  ${problems.join('\n  ')}`);
  process.exit(1);
}
const totalObserved = Object.values(observed).reduce((sum, s) => sum + s.size, 0);
console.log(
  `report-format.md matches talia check --json and talia view --json (${totalObserved} distinct keys verified across ${Object.keys(docFields).length} object shapes).`,
);
