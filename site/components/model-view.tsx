'use client';

import { type ReactNode, useCallback, useEffect, useMemo, useRef, useState } from 'react';
import { blockRange, tokens } from '@/components/demo/parts';
import { ConditionLine, MachineDiagram } from '@/components/machine-diagram';
import { BUG_FROM, BUG_TO, ModelResults } from '@/components/model-results';
import { loadEngine } from '@/lib/diagram-layout';
import { fromView, type ModelView as View } from '@/lib/model-view';
import type { RecordedText } from '@/lib/recorded';
import { type Diagnostic, loadTalia, TALIA_LIVE, type Talia } from '@/lib/talia-wasm';

/** The browser engine of a view: not asked for, loading, ready, or it could not load in this browser. */
export type EngineState = 'idle' | 'loading' | 'ready' | 'failed';

/* The model view: each enum-valued state drawn as a machine, straight from the declarations, next to the source.
   Diagram and source point at each other: hovering or focusing an action's arrow lights up the action in the
   source, and hovering an action in the source lights up its arrows.
   The page shows the output recorded with the talia CLI (`recorded`, scripts/record-talia.ts): the view, the diagrams'
   layouts and, with `checks`, the check results (components/model-results.tsx). A text that has a record, such as the
   source as written or the text that "With a bug" loads, always shows its record. The browser engine (talia.wasm) is
   fetched only when the reader asks to edit the source; then the view redraws as they type. A view with no source
   pane (`diagramOnly`) never fetches it. */

type Focus =
  | { kind: 'action'; name: string; from: 'diagram' | 'source' }
  | { kind: 'node'; name: string }
  | { kind: 'line'; line: number }
  | null;

// `diagramOnly`: no source pane, for a page that already shows the code; the diagrams get the full width.
// `layouts`: the diagrams' layouts recorded ahead (lib/recorded.ts), so they are in the HTML.
// `checks`: show the check results of simple.tal (components/model-results.tsx). No page sets it today.
// `bare`: with `diagramOnly`, also no actions and properties lists, for two diagrams compared on one page.
// `noHint`: no "hover an action" note, for the second of those diagrams.
// `children`: shown in the same card under the diagrams, such as the model's check output.
// `recorded`: the recorded output for each text the view can show without the engine.
export function ModelView({
  view: initial,
  diagramOnly = false,
  layouts,
  checks = false,
  bare = false,
  noHint = false,
  children,
  recorded,
}: {
  view: View;
  diagramOnly?: boolean;
  layouts?: Record<string, string>;
  checks?: boolean;
  bare?: boolean;
  noHint?: boolean;
  children?: ReactNode;
  recorded?: RecordedText[];
}) {
  const [source, setSource] = useState(initial.source);
  const [view, setView] = useState(initial);
  const [errors, setErrors] = useState<Diagnostic[]>([]);
  const engine = useRef<Talia | null>(null);
  // The browser engine: not asked for until the reader asks to edit, then loading, then ready or failed.
  const [engineState, setEngineState] = useState<EngineState>('idle');
  const live = engineState === 'ready';
  const file = initial.file;
  const [focus, setFocus] = useState<Focus>(null);
  // A tapped, clicked, or keyboard-selected action stays selected until toggled off, Escape, or tapping elsewhere.
  const [pinned, setPinned] = useState<string | null>(null);
  // Tracks which machine diagram was last interacted with so phone feedback sits directly beneath it.
  const [activeMachine, setActiveMachine] = useState<string | null>(null);
  // The handwritten "tap an action" note: shown on every page load, gone after the first touch of the diagram. Nothing
  // is stored, so a refresh shows it again.
  const [hint, setHint] = useState(!noHint);
  const root = useRef<HTMLElement>(null);
  const [checkable, setCheckable] = useState(true);
  const onUnavailable = useCallback(() => setCheckable(false), []);
  const results = checks && checkable;
  const lines = useMemo(() => source.replace(/\n$/, '').split('\n'), [source]);
  // Below md the source sits under the diagram in place of the actions and properties lists. The DOM is
  // in that order (diagram, source), and from lg lg:order puts the source back on the left.

  const dismissHint = () => setHint(false);
  const pin = (name: string, machineState?: string) => {
    dismissHint();
    setFocus(null);
    if (machineState) setActiveMachine(machineState);
    setPinned((p) => (p === name ? null : name));
  };
  // A tap anywhere outside an action or pressing Escape clears the selection.
  useEffect(() => {
    if (!pinned) return;
    const clear = (e: PointerEvent) => {
      if (!(e.target instanceof Element && e.target.closest('[data-action-pin]'))) setPinned(null);
    };
    const clearOnEsc = (e: KeyboardEvent) => {
      if (e.key === 'Escape') setPinned(null);
    };
    document.addEventListener('pointerdown', clear);
    document.addEventListener('keydown', clearOnEsc);
    return () => {
      document.removeEventListener('pointerdown', clear);
      document.removeEventListener('keydown', clearOnEsc);
    };
  }, [pinned]);

  // Fetch the engine when the reader first asks to edit, never before.
  const wantEngine = () => setEngineState((state) => (state === 'idle' ? 'loading' : state));
  useEffect(() => {
    if (engineState !== 'loading') return;
    let gone = false;
    // The layout engine loads with the model's wasm, so a new view never waits for it.
    loadEngine().catch(() => {});
    loadTalia((r, files) => {
      if (r.ok) {
        setView(fromView(r.view, file, files[0].text));
        setErrors([]);
      } else setErrors(r.diagnostics);
    }).then((t) => {
      if (gone) return t?.dispose();
      engine.current = t;
      setEngineState(t ? 'ready' : 'failed');
    });
    return () => {
      gone = true;
    };
  }, [engineState, file]);
  useEffect(() => () => engine.current?.dispose(), []);

  // A text with a record shows its record. Any other text comes from the reader's typing, so the engine is there: it
  // answers only the newest text, so there is no debounce to tune.
  const edit = (text: string) => {
    setSource(text);
    const r = recorded?.find((x) => x.text === text);
    if (r) {
      setView(r.view);
      setErrors([]);
    } else engine.current?.request([{ name: file, text }]);
  };

  // Source line of each action's declaration, and the reverse: which action's block holds a line. While the source
  // doesn't compile these come from the last view that did.
  const actionLine = useMemo(() => new Map(view.actions.map((a) => [a.name, a.line])), [view.actions]);
  const actionAt = useMemo(() => {
    const at = new Map<number, string>();
    for (const a of view.actions) {
      const r = blockRange(lines, a.line);
      if (r) for (let n = r[0]; n <= r[1]; n++) at.set(n, a.name);
    }
    return at;
  }, [view.actions, lines]);

  // What is lit: a pinned action takes precedence so hover never conflicts with a pressed button; else hover/focus.
  const shown: Focus = pinned ? { kind: 'action', name: pinned, from: 'diagram' } : focus;
  let range: [number, number] | null = null;
  if (shown?.kind === 'action') range = blockRange(lines, actionLine.get(shown.name) ?? null);
  if (shown?.kind === 'node') {
    const name = shown.name;
    const n = lines.findIndex((l) => new RegExp(`^\\s+${name}\\s*$`).test(l)) + 1;
    if (n > 0) range = [n, n];
  }
  if (shown?.kind === 'line') range = blockRange(lines, shown.line);
  const active = shown?.kind === 'action' ? shown.name : null;
  const stale = errors.length > 0;
  const feedbackMachine =
    (activeMachine && view.machines.some((m) => m.state === activeMachine) ? activeMachine : null) ??
    (active ? view.machines.find((m) => m.edges.some((e) => e.actions.some((a) => a.name === active)))?.state : null) ??
    view.machines[0]?.state ??
    null;

  return (
    <figure ref={root} aria-label={`Model view of ${view.file}`}>
      <div className="rounded-xl border border-(--rule-strong) bg-(--surface)">
        <div
          className={`grid grid-cols-[minmax(0,1fr)] ${diagramOnly ? '' : 'lg:grid-cols-[minmax(360px,1fr)_minmax(0,auto)]'}`}
        >
          <div className={`flex min-w-0 flex-col lg:order-2 ${diagramOnly ? '' : 'lg:h-[540px]'}`}>
            {errors.length > 0 && (
              <ul aria-live="polite" className="t-mono border-b border-(--rule) px-3 py-2 text-[12px] text-(--ink-2)">
                {errors.slice(0, 3).map((d, i) => (
                  // biome-ignore lint/suspicious/noArrayIndexKey: diagnostics have no identity; the list is replaced whole
                  <li key={i} className="truncate" title={d.detail ?? d.message}>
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
            <div
              className={`flex min-h-0 flex-1 flex-col transition-opacity duration-150 ${stale ? 'opacity-50' : ''}`}
            >
              {/* The machines are the parallel regions of one statechart: a dashed line between two regions, as in
                  statechart notation, and a full line under the last one. */}
              {view.machines.map((m, i) => (
                <div key={m.state}>
                  <figure className={`border-b border-(--rule) ${i < view.machines.length - 1 ? 'border-dashed' : ''}`}>
                    <figcaption className="flex flex-wrap items-baseline gap-x-2 px-3 pt-2 text-[13px]">
                      <span className="t-mono">{m.label}</span>
                      <span className="t-mono text-(--muted)">{m.enum}</span>
                      {m.each && <span className="text-(--muted)">one for each key in {m.each}</span>}
                    </figcaption>
                    {i === 0 && m.state === feedbackMachine && (
                      <ConditionLine className="md:hidden" machines={view.machines} action={active} quiet={noHint} />
                    )}
                    <div className="t-scroll overflow-x-auto px-2 py-3">
                      {/* Top to bottom on a phone, left to right from md: both are rendered, CSS shows one. */}
                      {[true, false].map((vertical) => (
                        <MachineDiagram
                          key={String(vertical)}
                          vertical={vertical}
                          className={vertical ? 'md:hidden' : 'max-md:hidden'}
                          machine={m}
                          active={active}
                          pinned={pinned}
                          activeNode={shown?.kind === 'node' ? shown.name : null}
                          hint={m === view.machines[0] ? hint : null}
                          layouts={layouts}
                          onPin={(name) => pin(name, m.state)}
                          onFocus={(f) => {
                            if (f) {
                              dismissHint();
                              setActiveMachine(m.state);
                            }
                            setFocus(f && (f.kind === 'action' ? { ...f, from: 'diagram' } : f));
                          }}
                        />
                      ))}
                    </div>
                  </figure>
                  {i > 0 && m.state === feedbackMachine && (
                    <ConditionLine className="md:hidden" machines={view.machines} action={active} quiet={noHint} />
                  )}
                </div>
              ))}

              {results && (
                <ModelResults
                  source={source}
                  bug={source === initial.source.replace(BUG_FROM, BUG_TO)}
                  onBug={(on) => edit(on ? initial.source.replace(BUG_FROM, BUG_TO) : initial.source)}
                  onLine={(line) => setFocus(line ? { kind: 'line', line } : null)}
                  onAction={(name) => setFocus(name ? { kind: 'action', name, from: 'diagram' } : null)}
                  onUnavailable={onUnavailable}
                  reports={recorded}
                />
              )}
              <div
                hidden={view.actions.length === 0 || results || bare}
                className="t-scroll grid min-h-0 flex-1 gap-x-6 overflow-auto px-3 py-3 text-[13px] max-md:hidden sm:grid-cols-2"
              >
                <section aria-label="Actions">
                  <h3 className="pb-1.5 text-[12px] text-(--muted)">Actions</h3>
                  <ul>
                    {view.actions.map((a) => (
                      <li key={a.name}>
                        <button
                          type="button"
                          className="t-mono -mx-1.5 flex w-[calc(100%+12px)] flex-col items-start rounded-md px-1.5 py-1 text-left data-[on]:bg-(--mark)"
                          data-on={active === a.name || undefined}
                          data-action-pin
                          aria-pressed={pinned === a.name}
                          onClick={() => pin(a.name)}
                          onPointerEnter={() => setFocus({ kind: 'action', name: a.name, from: 'diagram' })}
                          onPointerLeave={() =>
                            setFocus((cur) => (cur?.kind === 'action' && cur.name === a.name ? null : cur))
                          }
                          onFocus={() => setFocus({ kind: 'action', name: a.name, from: 'diagram' })}
                          onBlur={() => setFocus((cur) => (cur?.kind === 'action' && cur.name === a.name ? null : cur))}
                        >
                          <span className="font-semibold">{a.name}</span>
                          <RW label="reads" names={a.reads} />
                          <RW label="writes" names={a.writes} />
                        </button>
                      </li>
                    ))}
                  </ul>
                </section>
                <section aria-label="Properties" className="mt-3 sm:mt-0">
                  <h3 className="pb-1.5 text-[12px] text-(--muted)">Properties</h3>
                  <ul>
                    {view.properties.map((p) => (
                      <li key={p.name} className="t-mono flex flex-col py-1">
                        <span className="truncate" title={`${p.kind} ${p.name}`}>
                          <span className="text-(--muted)">{p.kind} </span>
                          {p.name}
                        </span>
                        <RW label="reads" names={p.reads} />
                      </li>
                    ))}
                  </ul>
                </section>
              </div>
            </div>
          </div>

          {/* Below md the last diagram's bottom rule already separates the two, so no top border there. */}
          <div hidden={diagramOnly} className="border-(--rule) md:border-t lg:order-1 lg:border-t-0 lg:border-r">
            <CodePane
              file={view.file}
              lines={lines}
              range={range}
              errorLines={new Set(errors.flatMap((d) => (d.line ? [d.line] : [])))}
              // Follow the diagram, but don't scroll the pane under the reader's own pointer.
              follow={shown !== null && !(shown.kind === 'action' && shown.from === 'source')}
              onHoverLine={(n) => {
                const name = n == null ? undefined : actionAt.get(n);
                setFocus(name ? { kind: 'action', name, from: 'source' } : null);
              }}
              edit={
                live
                  ? {
                      text: source,
                      onChange: edit,
                      onReset: source === initial.source ? undefined : () => edit(initial.source),
                    }
                  : null
              }
              engine={TALIA_LIVE && !diagramOnly ? { state: engineState, onWant: wantEngine } : null}
              className="h-[360px] lg:h-[540px]"
            />
          </div>
        </div>
        {children && <div className="t-model-output">{children}</div>}
      </div>
    </figure>
  );
}

function RW({ label, names }: { label: string; names: string[] }) {
  return (
    <span className="text-[12px] text-(--ink-2)">
      <span className="text-(--muted)">{label} </span>
      {names.length ? names.join(', ') : <span className="text-(--muted)">nothing</span>}
    </span>
  );
}

const LINE_H = 20; // .t-code line-height

export function CodePane({
  file,
  lines,
  range,
  errorLines,
  follow,
  onHoverLine,
  edit,
  engine = null,
  className = '',
}: {
  file: string;
  lines: string[];
  range: [number, number] | null;
  errorLines: Set<number>;
  follow: boolean;
  onHoverLine: (line: number | null) => void;
  edit: { text: string; onChange: (text: string) => void; onReset?: () => void } | null;
  /** The browser engine, while the source is not editable: the pane offers Edit, which asks for it. */
  engine?: { state: EngineState; onWant: () => void } | null;
  className?: string;
}) {
  const box = useRef<HTMLDivElement>(null);
  const body = useRef<HTMLDivElement>(null);
  const input = useRef<HTMLTextAreaElement>(null);
  // Set when the reader asked to edit here, so the editor takes the focus once the engine is ready.
  const asked = useRef(false);
  const want = () => {
    if (engine?.state !== 'idle') return;
    asked.current = true;
    engine.onWant();
  };
  const editable = edit !== null;
  useEffect(() => {
    if (editable && asked.current) {
      asked.current = false;
      input.current?.focus();
    }
  }, [editable]);
  const start = range?.[0];
  const longest = useMemo(() => Math.max(...lines.map((l) => l.length)), [lines]);

  useEffect(() => {
    const el = box.current;
    if (!el || start == null || !follow) return;
    const row = el.querySelector<HTMLElement>(`[data-line="${start}"]`);
    if (!row) return;
    const top = row.offsetTop - el.clientHeight / 3;
    if (row.offsetTop < el.scrollTop || row.offsetTop > el.scrollTop + el.clientHeight - 40)
      el.scrollTo({
        top: Math.max(0, top),
        behavior: matchMedia('(prefers-reduced-motion: reduce)').matches ? 'auto' : 'smooth',
      });
  }, [start, follow]);

  return (
    <div className={`flex min-h-0 flex-col ${className}`}>
      <div className="flex items-center justify-between border-b border-(--rule) px-3 py-2 text-[13px] text-(--muted)">
        <span className="t-mono">{file}</span>
        {edit?.onReset && (
          <button type="button" className="hover:text-(--ink)" onClick={edit.onReset}>
            Reset
          </button>
        )}
        {!edit && engine && (
          <span aria-live="polite">
            {engine.state === 'idle' && (
              <button type="button" className="hover:text-(--ink)" onClick={want}>
                Edit
              </button>
            )}
            {engine.state === 'loading' && 'Loading the checker…'}
            {engine.state === 'failed' && 'Editing needs WebAssembly, which this browser did not load.'}
          </span>
        )}
      </div>
      {/* biome-ignore lint/a11y/useSemanticElements: a scroll container inside the demo, not a page section */}
      <div
        ref={box}
        className="t-scroll t-mono t-code relative min-h-0 flex-1 overflow-auto py-2"
        role="region"
        // A scrollable region must be focusable to scroll by keyboard; once editable, the text area is that stop.
        tabIndex={edit ? -1 : 0}
        aria-label={`Source of ${file}`}
        // From the pointer's height rather than the element under it: the text area covers the lines when editing.
        onPointerMove={(e) => {
          const top = body.current?.getBoundingClientRect().top ?? 0;
          const n = Math.floor((e.clientY - top) / LINE_H) + 1;
          onHoverLine(n >= 1 && n <= lines.length ? n : null);
        }}
        onPointerLeave={() => onHoverLine(null)}
        // A click in the code asks to edit, as the Edit button does.
        onPointerDown={want}
      >
        <div ref={body} className="relative">
          {lines.map((text, i) => {
            const n = i + 1;
            const on = range && n >= range[0] && n <= range[1];
            return (
              <div
                key={n}
                data-line={n}
                className="t-code-line"
                data-active={on || undefined}
                data-error={errorLines.has(n) || undefined}
              >
                <span className="t-code-num t-num">{n}</span>
                <span className="t-code-text">{text ? tokens(text) : ' '}</span>
              </div>
            );
          })}
          {edit && (
            // The text area sits exactly on the text column: its own glyphs are transparent, so the highlighted lines
            // underneath show through and only the caret and selection come from it.
            <textarea
              ref={input}
              aria-label={`Edit ${file}; the model view redraws as you type`}
              className="t-code-input"
              // --k is 1 except on touch screens, where the text area is set larger and scaled down (see .t-code-input).
              style={{
                width: `max(${longest + 2}ch, calc((100% - 12px) / var(--k, 1) - 4.75ch))`,
                height: `calc(${lines.length * LINE_H}px / var(--k, 1))`,
              }}
              value={edit.text}
              wrap="off"
              spellCheck={false}
              autoCapitalize="off"
              autoComplete="off"
              autoCorrect="off"
              onChange={(e) => edit.onChange(e.target.value)}
              onKeyDown={(e) => {
                // Tab indents; Escape leaves the editor, so Tab can move focus on again.
                if (e.key === 'Escape') e.currentTarget.blur();
                if (e.key !== 'Tab' || e.shiftKey) return;
                e.preventDefault();
                const t = e.currentTarget;
                const { selectionStart: a, selectionEnd: b } = t;
                edit.onChange(`${t.value.slice(0, a)}  ${t.value.slice(b)}`);
                requestAnimationFrame(() => t.setSelectionRange(a + 2, a + 2));
              }}
            />
          )}
        </div>
      </div>
    </div>
  );
}
