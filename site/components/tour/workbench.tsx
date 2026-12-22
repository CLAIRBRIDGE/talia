'use client';

import { Play, Square } from 'lucide-react';
import { useEffect, useMemo, useRef, useState } from 'react';
import { blockRange } from '@/components/demo/parts';
import { MachineDiagram } from '@/components/machine-diagram';
import { CodePane, type EngineState } from '@/components/model-view';
import { fromView, type ModelView } from '@/lib/model-view';
import type { RecordedText } from '@/lib/recorded';
import {
  type CheckJob,
  type CheckReport,
  type CheckRun,
  type CheckRunResult,
  type Diagnostic,
  loadTalia,
  runCheck,
  TALIA_LIVE,
  type Talia,
} from '@/lib/talia-wasm';

/* The tour's right-hand side: the lesson's code, and under it the model view or the check result. The lesson's
   starting code and its solution have recorded output (`records`, scripts/record-talia.ts): their view, and the
   report that Run check shows, need no engine, and Show solution switches between them. The browser engine
   (talia.wasm) is fetched only when the reader asks to edit (Edit, or a click in the code); then the view redraws as
   they type, and Run check on their own text runs the check in the browser. In development, ?talia-mock=<mode>
   answers with the recorded Jugs runs whatever the code says; the panel says that too, so a lesson is never judged
   by it. */

const FILE = 'model.tal';

type Tab = 'view' | 'check';
type CheckState =
  | { kind: 'idle' }
  | { kind: 'running'; run: CheckRun }
  | { kind: 'done'; result: CheckRunResult; text: string };

export function Workbench({
  model,
  solution,
  records,
  layouts,
}: {
  model: string;
  solution: string | null;
  records: RecordedText[];
  layouts: Record<string, string>;
}) {
  const recordOf = (text: string) => records.find((r) => r.text === text) ?? null;
  const [source, setSource] = useState(model);
  const [view, setView] = useState<ModelView | null>(() => recordOf(model)?.view ?? null);
  const [errors, setErrors] = useState<Diagnostic[]>([]);
  const [engineState, setEngineState] = useState<EngineState>('idle');
  const [caps, setCaps] = useState<Talia['caps'] | null>(null);
  const [tab, setTab] = useState<Tab>('view');
  const [check, setCheck] = useState<CheckState>({ kind: 'idle' });
  const [focus, setFocus] = useState<string | null>(null);
  const t = useRef<Talia | null>(null);
  const lines = useMemo(() => source.replace(/\n$/, '').split('\n'), [source]);

  // Fetch the engine when the reader first asks to edit, never before.
  useEffect(() => {
    if (engineState !== 'loading') return;
    let gone = false;
    loadTalia((r, files) => {
      if (gone) return;
      if (r.ok) {
        setView(fromView(r.view, FILE, files[0].text));
        setErrors([]);
      } else setErrors(r.diagnostics);
    }).then((talia) => {
      if (gone) return talia?.dispose();
      t.current = talia;
      setCaps(talia?.caps ?? null);
      setEngineState(talia ? 'ready' : 'failed');
    });
    return () => {
      gone = true;
    };
  }, [engineState]);
  useEffect(() => () => t.current?.dispose(), []);

  // A text with a record shows its record; any other text is the reader's own, typed with the engine there.
  const edit = (text: string) => {
    setSource(text);
    const r = recordOf(text);
    if (r) {
      setView(r.view);
      setErrors([]);
    } else t.current?.request([{ name: FILE, text }]);
  };

  const run = () => {
    if (check.kind === 'running') return check.run.cancel();
    setTab('check');
    const text = source;
    const report = recordOf(text)?.report;
    if (report) return setCheck({ kind: 'done', result: { ok: true, report: report as CheckReport }, text });
    const r = runCheck([{ name: FILE, text }]);
    setCheck({ kind: 'running', run: r });
    r.result.then((result) =>
      setCheck((c) => (c.kind === 'running' && c.run === r ? { kind: 'done', result, text } : c)),
    );
  };
  // A finished run says nothing about code edited since.
  const outdated = check.kind === 'done' && check.text !== source;

  const actionLine = useMemo(() => new Map(view?.actions.map((a) => [a.name, a.line]) ?? []), [view]);
  const range = focus ? blockRange(lines, actionLine.get(focus) ?? null) : null;

  return (
    <div className="flex min-h-0 flex-1 flex-col">
      <CodePane
        file={FILE}
        lines={lines}
        range={range}
        errorLines={new Set(errors.flatMap((d) => (d.line ? [d.line] : [])))}
        follow={false}
        onHoverLine={() => {}}
        edit={
          engineState === 'ready'
            ? {
                text: source,
                onChange: edit,
                onReset: source === model ? undefined : () => edit(model),
              }
            : null
        }
        engine={
          TALIA_LIVE
            ? { state: engineState, onWant: () => setEngineState((s) => (s === 'idle' ? 'loading' : s)) }
            : null
        }
        className="h-[320px] lg:h-auto lg:min-h-0 lg:flex-[3]"
      />

      <div className="flex items-center gap-1 border-y border-(--rule) px-2 py-1.5 text-[13px]">
        {(['view', 'check'] as const).map((k) => (
          <button
            key={k}
            type="button"
            aria-pressed={tab === k}
            onClick={() => setTab(k)}
            className="rounded-md px-2.5 py-1.5 text-(--muted) aria-pressed:bg-(--sunk) aria-pressed:text-(--ink)"
          >
            {k === 'view' ? 'Model view' : 'Check'}
          </button>
        ))}
        <span className="ml-auto flex items-center gap-1">
          {solution && (
            <button
              type="button"
              className="rounded-md px-2.5 py-1.5 text-(--muted) hover:text-(--ink)"
              onClick={() => {
                edit(source === solution ? model : solution);
                setCheck({ kind: 'idle' });
              }}
            >
              {source === solution ? 'Show starting code' : 'Show solution'}
            </button>
          )}
          <button
            type="button"
            onClick={run}
            className="inline-flex items-center gap-1.5 rounded-md bg-(--ink) px-3 py-1.5 font-medium text-(--on-ink)"
          >
            {check.kind === 'running' ? (
              <>
                <Square aria-hidden size={12} strokeWidth={2.5} /> Stop
              </>
            ) : (
              <>
                <Play aria-hidden size={12} strokeWidth={2.5} /> Run check
              </>
            )}
          </button>
        </span>
      </div>

      <div className="t-scroll min-h-[260px] overflow-auto lg:min-h-0 lg:flex-[2]" aria-live="polite">
        {tab === 'view' ? (
          <ViewPanel
            view={view}
            errors={errors}
            engineState={engineState}
            layouts={layouts}
            focus={focus}
            onFocus={setFocus}
          />
        ) : (
          <CheckPanel
            check={check}
            outdated={outdated}
            mock={caps?.mock ?? null}
            recorded={recordOf(source)?.report ?? null}
          />
        )}
      </div>
    </div>
  );
}

function Note({ children }: { children: React.ReactNode }) {
  return <p className="px-4 py-3 text-[14px] text-(--muted)">{children}</p>;
}

function ViewPanel({
  view,
  errors,
  engineState,
  layouts,
  focus,
  onFocus,
}: {
  view: ModelView | null;
  errors: Diagnostic[];
  engineState: EngineState;
  layouts: Record<string, string>;
  focus: string | null;
  onFocus: (action: string | null) => void;
}) {
  if (engineState === 'failed' && !view) return <Note>The model view could not load in this browser.</Note>;
  if (!view && !errors.length) return <Note>Loading the model view…</Note>;
  return (
    <div>
      {errors.length > 0 && (
        <ul className="t-mono border-b border-(--rule) px-3 py-2 text-[12px] text-(--ink-2)">
          {errors.slice(0, 3).map((d, i) => (
            // biome-ignore lint/suspicious/noArrayIndexKey: diagnostics have no identity; the list is replaced whole
            <li key={i} className="truncate" title={d.message}>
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
      {view && (
        <div className={errors.length ? 'opacity-50' : ''}>
          {view.machines.map((m) => (
            <figure key={m.state} className="border-b border-(--rule)">
              <figcaption className="flex items-baseline gap-2 px-3 pt-2 text-[13px]">
                <span className="t-mono">{m.label}</span>
                <span className="t-mono text-(--muted)">{m.enum}</span>
              </figcaption>
              <div className="t-scroll overflow-x-auto px-2 py-3">
                <MachineDiagram
                  machine={m}
                  active={focus}
                  pinned={null}
                  activeNode={null}
                  hint={null}
                  layouts={layouts}
                  onPin={(a) => onFocus(focus === a ? null : a)}
                  onFocus={(f) => onFocus(f?.kind === 'action' ? f.name : null)}
                />
              </div>
            </figure>
          ))}
          <ul className="t-mono grid gap-x-6 px-3 py-3 text-[13px] sm:grid-cols-2">
            {view.actions.map((a) => (
              <li key={a.name} className="py-1">
                <span className="font-semibold">{a.name}</span>
                <span className="block text-[12px] text-(--ink-2)">
                  <span className="text-(--muted)">writes </span>
                  {a.writes.length ? a.writes.join(', ') : 'nothing'}
                </span>
              </li>
            ))}
          </ul>
        </div>
      )}
    </div>
  );
}

const STOPPED: Record<string, string> = {
  cancelled: 'Stopped.',
  timeout: 'The check did not finish in time.',
  crashed: 'The checker stopped unexpectedly.',
};

function CheckPanel({
  check,
  outdated,
  mock,
  recorded,
}: {
  check: CheckState;
  outdated: boolean;
  mock: string | null;
  recorded: CheckReport | null;
}) {
  const banner = mock && (
    <p className="border-b border-(--rule) bg-(--sunk) px-4 py-2 text-[13px] text-(--ink-2)">
      Stand-in results (development only, <span className="t-mono">?talia-mock={mock}</span>): these replay the water
      jugs example and ignore the code above.
    </p>
  );
  if (check.kind === 'idle')
    return (
      <>
        {banner}
        <Note>Press Run check to check every property of the model.</Note>
      </>
    );
  if (check.kind === 'running')
    return (
      <>
        {banner}
        <Note>Checking…</Note>
      </>
    );
  const r = check.result;
  if (!r.ok && 'stopped' in r) {
    if (r.stopped !== 'unavailable') return <Note>{STOPPED[r.stopped]}</Note>;
    return (
      <>
        <Note>
          This version of the site can&rsquo;t run the checker in the browser yet.
          {recorded ? ' Here is the result for this code, recorded with talia check:' : ''}
        </Note>
        {recorded && <Report report={recorded} />}
      </>
    );
  }
  if (!r.ok)
    return (
      <>
        {banner}
        <ul className="t-mono px-4 py-3 text-[13px]">
          {r.diagnostics.map((d, i) => (
            // biome-ignore lint/suspicious/noArrayIndexKey: diagnostics have no identity
            <li key={i}>
              {d.line != null && (
                <span className="text-(--muted)">
                  {d.line}:{d.column ?? 1}{' '}
                </span>
              )}
              {d.message}
            </li>
          ))}
        </ul>
      </>
    );
  return (
    <>
      {banner}
      {outdated && <Note>The code has changed since this check. Run it again to see the new result.</Note>}
      <div className={outdated ? 'opacity-50' : ''}>
        <Report report={r.report} />
      </div>
    </>
  );
}

/* ---------- One talia-check-v1 report ---------- */

const OUTCOME: Record<string, { text: string; tone: 'holds' | 'violation' | 'neutral' }> = {
  Holds: { text: 'holds', tone: 'holds' },
  Counterexample: { text: 'violated', tone: 'violation' },
  Witness: { text: 'reached', tone: 'holds' },
  Deadlock: { text: 'deadlock', tone: 'violation' },
};

function Report({ report }: { report: CheckReport }) {
  const states = report.jobs.find((j) => j.states != null)?.states;
  return (
    <div className="px-4 py-3">
      {states != null && (
        <p className="pb-2 text-[13px] text-(--muted)">
          {states.toLocaleString('en')} {states === 1 ? 'state' : 'states'} explored
        </p>
      )}
      <ul className="flex flex-col gap-3">
        {report.jobs.map((j) => (
          <JobRow key={`${j.scenario}/${j.property}`} job={j} />
        ))}
      </ul>
    </div>
  );
}

function JobRow({ job }: { job: CheckJob }) {
  const name = job.property === '<structural>' ? 'types and ranges' : job.property;
  const o = OUTCOME[job.actual] ?? {
    text: job.incomplete
      ? `stopped at the ${job.incomplete.budget === 'max_states' ? 'state' : 'time'} budget`
      : job.actual,
    tone: 'neutral' as const,
  };
  const tone = {
    holds: 'text-(--holds) bg-(--holds-soft)',
    violation: 'text-(--violation) bg-(--violation-soft)',
    neutral: 'text-(--ink-2) bg-(--sunk)',
  }[o.tone];
  const expected = job.expected as string | undefined;
  return (
    <li>
      <div className="flex flex-wrap items-baseline gap-x-2 gap-y-1 text-[14px]">
        <span className="t-mono">{name}</span>
        <span className={`rounded-md px-1.5 py-0.5 text-[12px] font-medium ${tone}`}>{o.text}</span>
        {job.matched === false && expected && (
          <span className="text-[12px] text-(--muted)">expected {OUTCOME[expected]?.text ?? expected}</span>
        )}
      </div>
      {job.trace?.steps.length ? (
        <ol className="t-mono mt-1.5 border-l border-(--rule) pl-3 text-[12px] leading-[1.6]">
          {job.trace.steps.map((s) => (
            <li key={s.index}>
              <span className="text-(--muted)">{s.index} </span>
              {s.action.name}
              {argList(s.action)}
              <span className="block pl-4 text-(--ink-2)">
                {s.changes
                  .map((c) =>
                    s.initial ? `${c.path} = ${show(c.after)}` : `${c.path}: ${show(c.before)} → ${show(c.after)}`,
                  )
                  .join(', ')}
              </span>
            </li>
          ))}
        </ol>
      ) : null}
    </li>
  );
}

function argList(action: object) {
  const args = (action as { arguments?: unknown }).arguments;
  return Array.isArray(args) && args.length ? `(${args.map(show).join(', ')})` : '';
}

function show(v: unknown): string {
  if (v === null || v === undefined) return '–';
  // Talia writes its Booleans as True and False.
  if (typeof v === 'boolean') return v ? 'True' : 'False';
  if (typeof v === 'string' || typeof v === 'number') return String(v);
  return JSON.stringify(v);
}
