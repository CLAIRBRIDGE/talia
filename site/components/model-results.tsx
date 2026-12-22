'use client';

import { useEffect, useRef, useState } from 'react';
import { EXECUTION, EXECUTION_FILE, SCENARIO } from '@/lib/demo/simple-check';
import type { CheckReport } from '@/lib/talia-core';
import { type CheckJob, type CheckRun, type Diagnostic, runCheck, TALIA_LIVE } from '@/lib/talia-wasm';

/* The results panel: the same content as `talia check`, for the home page's model view. A text with a report that
   scripts/record-talia.ts recorded (`reports`) shows that report. Any other text is the reader's own, typed after the
   engine loaded, so the check runs in the browser when the reader stops typing. Without the engine (TALIA_LIVE off)
   such a text hides the panel. */

export { BUG_FROM, BUG_TO } from '@/lib/demo/simple-check';

const WAIT_MS = 400;

type Change = { path: string; before: unknown; after: unknown };
type Step = {
  index: number;
  initial?: boolean;
  action: { name: string; arguments?: { name: string; value: unknown }[] };
  changes: Change[];
};
type Trace = { steps: Step[]; end?: { kind: string; step: number } | null };
type Job = CheckJob & {
  expected?: string;
  reason?: string | null;
  error?: string | null;
  diagnosis?: { kind: string } | null;
};
type Run =
  | { kind: 'jobs'; jobs: Job[] }
  | { kind: 'errors'; errors: Diagnostic[] }
  | { kind: 'stopped'; message: string };

function show(v: unknown): string {
  if (typeof v === 'boolean') return v ? 'True' : 'False';
  if (v && typeof v === 'object') {
    if ('map' in v) {
      const map = (v as { map: { key: unknown; value: unknown }[] }).map;
      return `{${map.map((e) => `${show(e.key)}: ${show(e.value)}`).join(', ')}}`;
    }
    if ('set' in v) return `{${(v as { set: unknown[] }).set.map(show).join(', ')}}`;
    if ('sequence' in v) return `[${(v as { sequence: unknown[] }).sequence.map(show).join(', ')}]`;
  }
  return String(v);
}

function JobLine({
  job,
  open,
  onToggle,
  onLine,
  onAction,
}: {
  job: Job;
  open: boolean;
  onToggle: () => void;
  onLine: (line: number | null) => void;
  onAction: (action: string | null) => void;
}) {
  const structural = job.property === '<structural>';
  const name = structural ? 'types and ranges hold' : job.property;
  const good = job.matched === true;
  const note = job.incomplete
    ? 'not decided: the run stopped early'
    : !good
      ? job.error || `expected ${job.expected}, got ${job.actual}`
      : job.expected === 'Holds'
        ? null
        : `${job.actual}, as expected`;
  const trace = job.trace as Trace | null | undefined;
  const at = job.source as { file?: string; line: number } | null;
  const here = !structural && at?.file === 'simple.tal' ? at.line : null;
  return (
    <li>
      <button
        type="button"
        disabled={!trace}
        aria-expanded={trace ? open : undefined}
        onClick={onToggle}
        onPointerEnter={() => onLine(here)}
        onPointerLeave={() => onLine(null)}
        className="flex w-full items-baseline gap-2 rounded-md px-1.5 py-1 text-left enabled:cursor-pointer enabled:hover:bg-(--sunk)"
      >
        <span aria-hidden className={good ? 'text-(--muted)' : 'font-semibold text-(--violation)'}>
          {good ? '✓' : '✗'}
        </span>
        <span className={good ? '' : 'font-semibold'}>{name}</span>
        {note && <span className="text-[12px] text-(--muted)">{note}</span>}
      </button>
      {trace && open && (
        <ol className="mb-2 ml-6 border-l border-(--rule) pl-3 text-[12px]">
          {trace.steps.map((s) => (
            <li key={s.index}>
              <button
                type="button"
                className="w-full rounded-md px-1.5 py-0.5 text-left hover:bg-(--sunk)"
                onPointerEnter={() => onAction(s.initial ? null : s.action.name)}
                onPointerLeave={() => onAction(null)}
              >
                <span className="text-(--muted)">{s.index} </span>
                <span className="font-semibold">
                  {s.action.name}
                  {s.action.arguments?.length ? `(${s.action.arguments.map((a) => show(a.value)).join(', ')})` : ''}
                </span>
                {s.changes.map((c) => (
                  <span key={c.path} className="block pl-3 text-(--ink-2)">
                    {c.path}: {c.before === null ? show(c.after) : `${show(c.before)} → ${show(c.after)}`}
                  </span>
                ))}
              </button>
            </li>
          ))}
          {trace.end?.kind === 'stuttering' && (
            <li className="px-1.5 py-0.5 text-(--ink-2)">↺ stutters forever from step {trace.end.step}</li>
          )}
          {trace.end?.kind === 'loop' && (
            <li className="px-1.5 py-0.5 text-(--ink-2)">↺ loops back to step {trace.end.step}</li>
          )}
          {job.diagnosis?.kind.startsWith('no_fairness') && (
            <li className="px-1.5 py-0.5 text-(--muted)">the spec has no fairness</li>
          )}
        </ol>
      )}
    </li>
  );
}

export function ModelResults({
  source,
  bug,
  onBug,
  onLine,
  onAction,
  onUnavailable,
  reports,
}: {
  source: string;
  bug: boolean;
  onBug: (on: boolean) => void;
  onLine: (line: number | null) => void;
  onAction: (action: string | null) => void;
  onUnavailable: () => void;
  reports?: { text: string; report: CheckReport | null }[];
}) {
  const [run, setRun] = useState<Run | null>(null);
  const [busy, setBusy] = useState(false);
  const [openName, setOpenName] = useState<string | null>(null);
  const current = useRef<CheckRun | null>(null);

  useEffect(() => {
    const report = reports?.find((r) => r.text === source)?.report;
    if (report) {
      current.current?.cancel();
      setBusy(false);
      setOpenName(null);
      setRun({ kind: 'jobs', jobs: (report.jobs as Job[]).filter((j) => j.reason !== 'not selected') });
      return;
    }
    if (!TALIA_LIVE) return onUnavailable();
    const timer = setTimeout(() => {
      setBusy(true);
      const r = runCheck(
        [
          { name: 'simple.tal', text: source },
          { name: EXECUTION_FILE, text: EXECUTION },
        ],
        { scenario: SCENARIO, maxStates: 100_000, maxMillis: 5_000 },
      );
      current.current = r;
      r.result.then((result) => {
        if (current.current !== r) return;
        setBusy(false);
        setOpenName(null);
        if (result.ok) {
          const jobs = (result.report.jobs as Job[]).filter((j) => j.reason !== 'not selected');
          setRun({ kind: 'jobs', jobs });
        } else if ('stopped' in result) {
          if (result.stopped === 'unavailable') onUnavailable();
          else if (result.stopped !== 'cancelled')
            setRun({ kind: 'stopped', message: `The check stopped: ${result.stopped}.` });
        } else setRun({ kind: 'errors', errors: result.diagnostics });
      });
    }, WAIT_MS);
    return () => clearTimeout(timer);
  }, [source, onUnavailable, reports]);

  useEffect(() => () => current.current?.cancel(), []);

  const jobs = run?.kind === 'jobs' ? run.jobs : [];
  const counts = jobs.find((j) => j.states != null);
  const failed = jobs.find((j) => j.matched === false && j.trace);
  const open = openName ?? failed?.property ?? null;
  return (
    <div className="t-scroll t-mono min-h-0 flex-1 overflow-auto px-3 py-3 text-[13px] max-md:hidden">
      <div className="flex items-baseline gap-3 pb-2 font-sans">
        <h3 className="text-[12px] text-(--muted)">
          Scenario <span className="t-mono text-(--ink-2)">{SCENARIO}</span>
          {counts ? `: ${counts.states} states, ${counts.transitions} transitions` : ''}
          {busy ? ' (checking…)' : ''}
        </h3>
        <span className="ml-auto flex gap-1 text-[12px]">
          {[false, true].map((b) => (
            <button
              key={String(b)}
              type="button"
              aria-pressed={bug === b}
              onClick={() => onBug(b)}
              className="rounded-md px-2 py-1 text-(--muted) aria-pressed:bg-(--sunk) aria-pressed:text-(--ink)"
            >
              {b ? 'With a bug' : 'As written'}
            </button>
          ))}
        </span>
      </div>
      {run?.kind === 'errors' && (
        <ul className="text-[12px] text-(--ink-2)">
          {run.errors.slice(0, 3).map((d) => (
            <li key={`${d.line}:${d.column}:${d.message}`} className="py-0.5">
              {d.line != null && (
                <span className="text-(--muted)">
                  {d.line}:{d.column ?? 1}{' '}
                </span>
              )}
              {d.message}
            </li>
          ))}
        </ul>
      )}
      {run?.kind === 'stopped' && <p className="text-[12px] text-(--ink-2)">{run.message}</p>}
      <ul className={busy ? 'opacity-50' : ''}>
        {jobs.map((j) => (
          <JobLine
            key={j.property}
            job={j}
            open={open === j.property}
            onToggle={() => setOpenName(open === j.property ? '' : j.property)}
            onLine={onLine}
            onAction={onAction}
          />
        ))}
      </ul>
    </div>
  );
}
