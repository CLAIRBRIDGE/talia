// Observed concrete state graph fetched from `POST /api/graph` for the kept check run on show.
import { isGraphOmitted, MAX_DRAWN_GRAPH_STATES, shouldAutoOpenStateGraph } from '../stateGraph';
import type { Report, StateGraphAnswer } from '../types';
import { currentReport, currentRun } from './reports';
import { type AppState, getState, type StateGraphEntry } from './state';
import { update } from './update';

/** The cached state graph entry for the current numeric finished run, or null when no current finished run is on show. */
export function stateGraphEntryOf(
  s: Pick<AppState, 'reportId' | 'preview' | 'runs' | 'stateGraphs' | 'gen'>,
): StateGraphEntry | null {
  const report = currentReport(s);
  const run = currentRun(s);
  if (typeof s.reportId !== 'number' || !report || report.stopped) return null;
  if (run && run.gen !== s.gen) return null;
  return s.stateGraphs[s.reportId] ?? null;
}

function reportTooLargeToAutoOpen(report: Report): boolean {
  if (report.report_file) return true;
  const counts = report.jobs.map((j) => j.states).filter((n): n is number => typeof n === 'number');
  return counts.length > 0 && Math.max(...counts) > MAX_DRAWN_GRAPH_STATES;
}

/** Asks `POST /api/graph` when the State graph sheet is open or eligible to auto-open for a finished run. */
export function fetchStateGraph(s: AppState): void {
  const report = currentReport(s);
  const run = currentRun(s);
  if (typeof s.reportId !== 'number' || !report || report.stopped) return;
  if (run && run.gen !== s.gen) return;
  const reportId = s.reportId;
  const open = s.views.some((v) => v.kind === 'graph');
  const canAutoOpen =
    !open && !s.graphDismissed && shouldAutoOpenStateGraph(s.model) && !reportTooLargeToAutoOpen(report);
  if (!open && !canAutoOpen) return;
  if (s.stateGraphs[reportId] !== undefined) return;

  update({ stateGraphs: { ...s.stateGraphs, [reportId]: 'loading' } });
  void loadStateGraph(reportId, report);
}

async function askStateGraph(report: Report): Promise<{ status: number; answer: StateGraphAnswer | null }> {
  try {
    const response = await fetch('/api/graph', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({
        scenario: report.selection?.scenario ?? [],
        property: report.selection?.property ?? [],
        file: Boolean(report.report_file),
        ...(report.run != null ? { run: report.run } : {}),
      }),
    });
    if (!response.ok) return { status: response.status, answer: null };
    return { status: response.status, answer: (await response.json()) as StateGraphAnswer };
  } catch {
    return { status: 0, answer: null };
  }
}

async function loadStateGraph(reportId: number, report: Report): Promise<void> {
  const { status, answer } = await askStateGraph(report);
  const s = getState();
  if (s.stateGraphs[reportId] !== 'loading') return;
  const open = s.views.some((v) => v.kind === 'graph');
  const canAutoOpen =
    !open && !s.graphDismissed && shouldAutoOpenStateGraph(s.model) && !reportTooLargeToAutoOpen(report);
  if (s.reportId !== reportId || (!open && !canAutoOpen)) {
    const { [reportId]: _, ...rest } = s.stateGraphs;
    update({ stateGraphs: rest });
    return;
  }
  const entry: StateGraphEntry = answer ? answer : status === 409 ? 'evicted' : 'failed';
  const isDrawing = Boolean(
    answer && !isGraphOmitted(answer) && answer.states.length <= MAX_DRAWN_GRAPH_STATES,
  );
  update({
    stateGraphs: { ...s.stateGraphs, [reportId]: entry },
    ...(canAutoOpen && isDrawing ? { views: [...s.views, { kind: 'graph' }] } : {}),
  });
}
