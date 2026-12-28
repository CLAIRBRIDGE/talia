// Selecting a report or a job, and running a check.
import { decisionFor, pipeline } from '../decision';
import type { Report } from '../types';
import { setDiagnostics } from './model';
import { currentReport, pickJobIndex, runSummary } from './reports';
import { getState, type ReportId } from './state';
import { update } from './update';

// Leave the inspector idle while a successful run is showing its paths.
function viewsForRun(s: ReturnType<typeof getState>, report: Report | null, current = true) {
  const flow = current && decisionFor(s.model, report);
  const views =
    flow &&
    !s.decisionDismissed &&
    s.views.some((v) => v.kind === 'overview') &&
    !s.views.some((v) => v.kind === 'decision')
      ? [...s.views, { kind: 'decision' as const }]
      : s.views;
  const idle = flow && views.some((v) => v.kind === 'decision') && report?.jobs.every((j) => j.matched);
  return { views, jobIndex: idle ? null : pickJobIndex(report) };
}

export function selectReport(id: ReportId): void {
  const next = { ...getState(), reportId: id };
  const report = currentReport(next);

  update({
    reportId: id,
    walk: null,
    ...viewsForRun(next, report, next.runs.find((r) => r.id === id)?.gen === next.gen),
    step: null,
    selection: null,
  });
}

export function selectJob(jobIndex: number | null): void {
  const s = getState();
  const name = jobIndex == null ? null : currentReport(s)?.jobs[jobIndex]?.property;
  const inspect =
    name && s.views.some((v) => v.kind === 'overview') && s.model?.properties.some((p) => p.name === name);
  update({
    walk: null,
    jobIndex,
    step: null,
    anchor: null,
    selection: name && inspect ? { kind: 'property', name } : null,
  });
}

/** A graph request adds up the graphs of every scenario it runs, so the grid asks for one scenario at a time. The
    server keeps the graph and sends the grid from `POST /api/grid`; a server that sends the graph is read as before. */
export function checkRequest(options?: { property?: string[]; scenario?: string[] }): {
  scenario?: string[];
  property?: string[];
  graph?: boolean;
  graph_on_server?: boolean;
  decision_flow?: boolean;
  human: boolean;
} {
  const s = getState();
  const graph = pipeline(s.model)
    ? { graph: true, graph_on_server: false, decision_flow: true }
    : { graph: true, graph_on_server: true };
  const prop = options?.property?.length ? { property: options.property } : {};
  if (options?.scenario?.length) {
    return { scenario: options.scenario, ...prop, ...graph, human: true };
  }
  if (s.scenarios.length < 2) return { ...prop, ...graph, human: true };
  return s.scenario ? { scenario: [s.scenario], ...prop, ...graph, human: true } : { ...prop, human: true };
}

/** Puts a report in the run list and on show. */
export function addRun(report: Report, scope: string): void {
  const s = getState();
  const id = (s.runs.at(-1)?.id ?? 0) + 1;
  const summary = runSummary(report);
  const kept = report.report_file
    ? `, from the result file ${report.report_file}`
    : report.cached
      ? ', a kept result with no new search'
      : '';
  update({
    runs: [...s.runs, { id, gen: s.gen, scope, report }],
    diagnostics: report.diagnostics || [],
    reportId: id,
    walk: null,
    ...viewsForRun(s, report),
    step: null,
    selection: null,
    status: `Run ${id}: ${summary}${kept}.`,
  });
}

/** Puts the report of an agent's check in the run list and on show, with the job the agent chose. */
export function showAgentRun(report: Report, jobIndex: number): void {
  // Keep the active report and filters when an incoming graphless agent report
  // selects the exact witness already on the page, or when a decision flow is active.
  const s = getState();
  const job = report.jobs[jobIndex];
  const run = s.runs.find((r) => r.id === s.reportId && r.gen === s.gen);
  const index = run?.report.jobs.findIndex(
    (j) =>
      j.property === job.property &&
      j.scenario === job.scenario &&
      j.actual === job.actual &&
      JSON.stringify(j.trace) === JSON.stringify(job.trace),
  );
  const keepCurrent =
    run &&
    (decisionFor(s.model, run.report) ||
      ((run.report.graph || run.report.graph_kept) && !report.graph && !report.graph_kept));
  if (job?.trace && index !== undefined && index >= 0 && keepCurrent) {
    selectJob(index);
    return;
  }
  addRun(report, "the agent's check");
  update({ jobIndex, step: null, selection: null });
}

/** Gets the result that the server kept for the source as it is now, so that a page that opens needs no new search. */
export async function loadKept(): Promise<void> {
  const before = getState();
  if (before.busy || before.runs.some((run) => run.gen === before.gen)) return;
  try {
    const response = await fetch('/api/check', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({
        kept: true,
        graph_on_server: !pipeline(before.model),
        human: true,
      }),
    });
    // A result file of another version of the model is refused with a diagnostic that names the file that differs.
    if (response.status === 422) {
      const refused = (await response.json()) as Report;
      if (refused.diagnostics?.length) setDiagnostics(refused.diagnostics);
      return;
    }
    if (response.status !== 200) return;
    const report = (await response.json()) as Report;
    const s = getState();
    if (!Array.isArray(report.jobs) || s.gen !== before.gen || s.runs.some((run) => run.gen === s.gen))
      return;
    const scenarios = report.selection?.scenario || [];
    addRun(report, scenarios.length === 1 ? (scenarios[0] as string) : '');
  } catch {
    // The page works without a kept result.
  }
}

export async function runCheck(options?: { property?: string[]; scenario?: string[] }): Promise<void> {
  if (getState().busy) return;
  update({ busy: true });
  try {
    const response = await fetch('/api/check', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify(checkRequest(options)),
    });
    const report = (await response.json()) as Report;
    if (report.busy && !report.jobs?.length) {
      setDiagnostics(
        report.diagnostics?.length
          ? report.diagnostics
          : [{ message: 'A check is already running.', source: null }],
      );
      return;
    }
    if (!response.ok || !Array.isArray(report.jobs)) {
      setDiagnostics(
        report.diagnostics?.length
          ? report.diagnostics
          : [{ message: `The check could not run (${response.status}).`, source: null }],
      );
      return;
    }
    addRun(report, options?.scenario?.length === 1 ? (options.scenario[0] as string) : getState().scenario);
  } catch (error) {
    setDiagnostics([{ message: `The check could not run: ${(error as Error).message}`, source: null }]);
  } finally {
    update({ busy: false });
  }
}
