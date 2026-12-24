import { actionLink, varLink } from './hover';
import {
  type CanvasFields,
  currentJob,
  currentReport,
  currentRun,
  getState,
  select,
  selectJob,
} from './store';

export type Subject = { kind: 'action' | 'property' | 'variable'; name: string };
export const checkLink = (name: string) => `check:${encodeURIComponent(name)}`;
export const subjectLink = ({ kind, name }: Subject) =>
  kind === 'action' ? actionLink(name) : kind === 'property' ? checkLink(name) : varLink(name);

/** A trace is context. Following a variable or an action must not discard the step. */
export function subjectOf(s: CanvasFields): Subject | undefined {
  const sel = s.selection;
  if (sel?.kind === 'action' || sel?.kind === 'property' || sel?.kind === 'variable') return sel;
  if (sel?.kind === 'node') return { kind: 'variable', name: sel.diagram };
  const job = currentJob(s);
  const run = currentRun(s);
  if (s.walk || !job || (run && run.gen !== s.gen)) return;
  const property = s.model?.properties.find((p) => p.name === job.property);
  if (property) return { kind: 'property', name: property.name };
}

/** Match the currently inspected scenario. With multiple possible runs the rail owns the choice. */
export function inspect(subject: Subject) {
  const s = getState();
  if (
    subject.kind === 'property' &&
    currentJob(s)?.property === subject.name &&
    (!s.selection || s.selection.kind === 'property') &&
    !s.walk
  ) {
    selectJob(null);
    return;
  }
  if (s.selection?.kind === subject.kind && s.selection.name === subject.name) {
    select(null);
    return;
  }
  if (subject.kind === 'property') {
    const jobs = currentReport(s)?.jobs ?? [];
    const scenario = currentJob(s)?.scenario || s.scenario;
    const matches = jobs
      .map((job, index) => ({ job, index }))
      .filter(({ job }) => job.property === subject.name);
    const match =
      matches.find(({ job }) => job.scenario === scenario) ?? (matches.length === 1 ? matches[0] : undefined);
    if (match && match.index !== s.jobIndex) {
      selectJob(match.index);
      return;
    }
  }
  select(subject);
}
