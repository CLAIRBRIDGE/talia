// Refinement quotient views fetched from `POST /api/refinement` for the kept check run on show.
import type { RefinementAnswer, Report } from '../types';
import { currentReport, currentRun } from './reports';
import { type AppState, getState, type RefinementEntry } from './state';
import { update } from './update';

export const refinementKey = (reportId: number, instance: string): string =>
  JSON.stringify([reportId, instance]);

/** The cached refinement entry for `instance` on the current numeric finished run, or null when no check run is on show. */
export function refinementEntryOf(
  s: Pick<AppState, 'reportId' | 'preview' | 'runs' | 'refinements' | 'gen'>,
  instance: string,
): RefinementEntry | null {
  const report = currentReport(s);
  const run = currentRun(s);
  if (typeof s.reportId !== 'number' || !report || report.stopped || (run && run.gen !== s.gen)) return null;
  return s.refinements[refinementKey(s.reportId, instance)] ?? null;
}

/** Asks `POST /api/refinement` for any open refinement sheet whose data has not been fetched yet on the current run. */
export function fetchRefinements(s: AppState): void {
  const report = currentReport(s);
  const run = currentRun(s);
  if (typeof s.reportId !== 'number' || !report || report.stopped || (run && run.gen !== s.gen)) return;
  const reportId = s.reportId;
  const openInstances = s.views.flatMap((v) => (v.kind === 'refinement' ? [v.instance] : []));
  if (!openInstances.length) return;

  const missing = openInstances.filter((inst) => s.refinements[refinementKey(reportId, inst)] === undefined);
  if (!missing.length) return;

  const next = { ...s.refinements };
  for (const inst of missing) next[refinementKey(reportId, inst)] = 'loading';
  update({ refinements: next });

  for (const inst of missing) {
    void loadRefinement(reportId, report, inst);
  }
}

async function askRefinement(
  report: Report,
  instance: string,
): Promise<{ status: number; answer: RefinementAnswer | null }> {
  try {
    const response = await fetch('/api/refinement', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({
        scenario: report.selection?.scenario ?? [],
        property: report.selection?.property ?? [],
        file: Boolean(report.report_file),
        ...(report.run != null ? { run: report.run } : {}),
        instance,
      }),
    });
    if (!response.ok) return { status: response.status, answer: null };
    return { status: response.status, answer: (await response.json()) as RefinementAnswer };
  } catch {
    return { status: 0, answer: null };
  }
}

async function loadRefinement(reportId: number, report: Report, instance: string): Promise<void> {
  const { status, answer } = await askRefinement(report, instance);
  const s = getState();
  const key = refinementKey(reportId, instance);
  if (s.refinements[key] !== 'loading') return;
  const stillOpen =
    s.reportId === reportId && s.views.some((v) => v.kind === 'refinement' && v.instance === instance);
  if (!stillOpen) {
    const { [key]: _, ...rest } = s.refinements;
    update({ refinements: rest });
    return;
  }
  const entry: RefinementEntry = answer ? answer : status === 409 ? 'evicted' : 'failed';
  update({ refinements: { ...s.refinements, [key]: entry } });
}
