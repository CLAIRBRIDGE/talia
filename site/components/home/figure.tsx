'use client';

import { type Ref, useEffect, useImperativeHandle, useMemo, useRef, useState } from 'react';
import { tokens } from '@/components/demo/parts';
import { MachineDiagram } from '@/components/machine-diagram';
import type { ActionCard, Machine, MachineEdge } from '@/lib/model-view';

/* one machine as a wide figure. The site's own diagram component draws it with the routes of Talia's layout
   engine, from the layouts in the record (lib/recorded). This file fits the drawing to the page's width on wide
   screens (home.css, .p-fit), keeps it scrollable on phones so labels stay legible, puts the handwritten note on it,
   and adds a workbench-style details strip and inspector for hovering or clicking states and actions. */

type Selection = { kind: 'action'; name: string } | { kind: 'node'; name: string } | null;

function fromLabel(e: MachineEdge): string {
  if (e.from === '*') return 'any state';
  return e.group ? e.group.join(', ') : e.from;
}

function actionSnippet(lines: string[], startLine: number): { from: number; lines: string[] } {
  const start = Math.max(0, startLine - 1);
  let depth = 0;
  let seenBrace = false;
  let end = start;
  for (let i = start; i < lines.length; i++) {
    const clean = lines[i].replace(/#.*$/, '');
    for (const ch of clean) {
      if (ch === '{') {
        depth++;
        seenBrace = true;
      } else if (ch === '}') {
        depth--;
      }
    }
    end = i;
    if (seenBrace && depth <= 0) break;
  }
  return { from: start + 1, lines: lines.slice(start, end + 1) };
}

/** `readFrom`: the state that the handwritten note points at when the machine names no initial state. */
export function WideFigure({
  machine,
  actions,
  layouts,
  source,
  readFrom,
  inspectOpen,
}: {
  machine: Machine;
  actions: ActionCard[];
  layouts: Record<string, string>;
  source: string;
  readFrom: string;
  inspectOpen: Ref<() => void>;
}) {
  const figure = useRef<HTMLDivElement>(null);
  const inspectorRef = useRef<HTMLDivElement>(null);
  const returnFocusRef = useRef<HTMLElement | SVGElement | null>(null);
  // Where the handwritten note points: the top of the state to read from, as shares of the drawing's width and height.
  const [start, setStart] = useState<{ left: number; top: number } | null>(null);
  const [openLabel, setOpenLabel] = useState<{ left: number; top: number } | null>(null);
  const [focus, setFocus] = useState<Selection>(null);
  const [pinned, setPinned] = useState<Selection>(null);

  const sourceLines = useMemo(() => source.replace(/\n$/, '').split('\n'), [source]);
  const actionByName = useMemo(() => new Map(actions.map((a) => [a.name, a])), [actions]);
  const pickerActions = useMemo(() => {
    const names = new Set<string>();
    for (const e of machine.edges) for (const a of e.actions) names.add(a.name);
    return [...names].sort((a, b) => a.localeCompare(b));
  }, [machine.edges]);

  const clearPinned = (restoreFocus = false) => {
    setPinned(null);
    setFocus(null);
    if (restoreFocus && returnFocusRef.current?.isConnected) {
      const target = returnFocusRef.current;
      returnFocusRef.current = null;
      requestAnimationFrame(() => target.focus());
    } else {
      returnFocusRef.current = null;
    }
  };

  const openInspector = (next: Exclude<Selection, null>, moveFocus: boolean) => {
    const activeEl = document.activeElement;
    if (
      (activeEl instanceof HTMLElement || activeEl instanceof SVGElement) &&
      !inspectorRef.current?.contains(activeEl)
    ) {
      returnFocusRef.current = activeEl;
    }
    setFocus(null);
    setPinned(next);
    if (moveFocus) {
      requestAnimationFrame(() => inspectorRef.current?.focus());
    }
  };

  useImperativeHandle(
    inspectOpen,
    () => () => {
      const activeEl = document.activeElement;
      if (activeEl instanceof HTMLElement || activeEl instanceof SVGElement) {
        returnFocusRef.current = activeEl;
      }
      setFocus(null);
      setPinned({ kind: 'action', name: 'active_open' });
      const action = figure.current?.querySelector<SVGGElement>('[data-action="active_open"]');
      action?.scrollIntoView({ block: 'nearest', inline: 'center' });
      requestAnimationFrame(() => inspectorRef.current?.focus());
    },
    [],
  );

  useEffect(() => {
    const svg = figure.current?.querySelector(':scope > svg');
    if (!svg) return;
    const first = machine.nodes.find((n) => n.initial)?.name ?? readFrom;
    const g = [...svg.querySelectorAll('g')].find((el) => el.querySelector(':scope > text')?.textContent === first);
    const rect = g?.querySelector('rect:not(.hit)');
    const [x0, y0, w, h] = (svg.getAttribute('viewBox') ?? '').split(' ').map(Number);
    if (!rect || !w || !h) return;
    const num = (name: string) => Number(rect.getAttribute(name));
    const label = svg.querySelector('[data-action="active_open"] text');
    if (label)
      setOpenLabel({
        left: (Number(label.getAttribute('x')) - x0) / w,
        top: (Number(label.getAttribute('y')) - y0) / h,
      });
    setStart({ left: (num('x') + num('width') / 2 - x0) / w, top: (num('y') - y0) / h });
  }, [machine, readFrom]);

  useEffect(() => {
    if (!pinned) return;
    const clearOnClick = (e: PointerEvent) => {
      if (!(e.target instanceof Element && e.target.closest('[data-action-pin]'))) {
        setPinned(null);
        setFocus(null);
        returnFocusRef.current = null;
      }
    };
    const clearOnEsc = (e: KeyboardEvent) => {
      if (e.key !== 'Escape') return;
      e.preventDefault();
      setPinned(null);
      setFocus(null);
      const target = returnFocusRef.current;
      returnFocusRef.current = null;
      if (target?.isConnected) requestAnimationFrame(() => target.focus());
    };
    document.addEventListener('pointerdown', clearOnClick);
    document.addEventListener('keydown', clearOnEsc);
    return () => {
      document.removeEventListener('pointerdown', clearOnClick);
      document.removeEventListener('keydown', clearOnEsc);
    };
  }, [pinned]);

  // Pinned selection stays authoritative across diagram, status strip, and inspector so hover never conflicts with it.
  const shown = pinned ?? focus;
  const togglePin = (next: Exclude<Selection, null>) => {
    if (pinned?.kind === next.kind && pinned.name === next.name) {
      clearPinned(true);
      return;
    }
    const viaKeyboard = document.activeElement instanceof Element && document.activeElement.matches(':focus-visible');
    openInspector(next, viaKeyboard);
  };

  const actionDetails = useMemo(() => {
    if (shown?.kind !== 'action') return null;
    const card = actionByName.get(shown.name);
    const edges = machine.edges.filter((e) => e.actions.some((a) => a.name === shown.name));
    const needs = [...new Set(edges.flatMap((e) => e.actions.find((a) => a.name === shown.name)?.needs ?? []))];
    const snippet = card ? actionSnippet(sourceLines, card.line) : null;
    return { name: shown.name, card, edges, needs, snippet };
  }, [shown, actionByName, machine.edges, sourceLines]);

  const nodeDetails = useMemo(() => {
    if (shown?.kind !== 'node') return null;
    const incoming = machine.edges.filter((e) => e.to === shown.name);
    const outgoing = machine.edges.filter((e) => (e.group ?? [e.from]).includes(shown.name));
    const node = machine.nodes.find((n) => n.name === shown.name);
    return { name: shown.name, initial: Boolean(node?.initial), incoming, outgoing };
  }, [shown, machine.edges, machine.nodes]);

  const pinnedAction = pinned?.kind === 'action' ? actionByName.get(pinned.name) : null;
  const pinnedActionEdges = useMemo(
    () => (pinned?.kind === 'action' ? machine.edges.filter((e) => e.actions.some((a) => a.name === pinned.name)) : []),
    [pinned, machine.edges],
  );
  const pinnedActionNeeds = useMemo(
    () =>
      pinned?.kind === 'action'
        ? [...new Set(pinnedActionEdges.flatMap((e) => e.actions.find((a) => a.name === pinned.name)?.needs ?? []))]
        : [],
    [pinned, pinnedActionEdges],
  );
  const pinnedSnippet = useMemo(
    () => (pinnedAction ? actionSnippet(sourceLines, pinnedAction.line) : null),
    [pinnedAction, sourceLines],
  );
  const pinnedNodeIncoming = useMemo(
    () => (pinned?.kind === 'node' ? machine.edges.filter((e) => e.to === pinned.name) : []),
    [pinned, machine.edges],
  );
  const pinnedNodeOutgoing = useMemo(
    () => (pinned?.kind === 'node' ? machine.edges.filter((e) => (e.group ?? [e.from]).includes(pinned.name)) : []),
    [pinned, machine.edges],
  );

  return (
    <>
      <div>
        {/* biome-ignore lint/a11y/useSemanticElements: scrollable diagram container, not a page section */}
        <div role="region" aria-label="TCP connection states diagram" className="overflow-x-auto pt-14 outline-none">
          <div
            className="p-fit relative min-w-[960px] lg:min-w-0"
            data-inspecting={shown ? true : undefined}
            ref={figure}
          >
            {start && (
              // A note by hand on the figure: where to begin to read it.
              <div
                aria-hidden
                className="p-start pointer-events-none absolute flex -translate-y-full flex-col items-start"
                style={{ left: `calc(${start.left * 100}% - 14px)`, top: `calc(${start.top * 100}% - 5px)` }}
              >
                <span className="-ml-3 -rotate-3 font-serif text-[17px] leading-none whitespace-nowrap text-(--ink-2) italic">
                  start reading here
                </span>
                <svg
                  aria-hidden="true"
                  width="44"
                  height="40"
                  viewBox="0 0 44 40"
                  fill="none"
                  className="mt-1 text-(--ink-2)"
                >
                  <path
                    d="M30 2 C 34 12, 26 22, 14 34 M14 34 L13 23 M14 34 L25 31"
                    stroke="currentColor"
                    strokeWidth="1.5"
                    strokeLinecap="round"
                    strokeLinejoin="round"
                  />
                </svg>
              </div>
            )}
            {openLabel && (
              <div
                aria-hidden
                className="p-annotation p-open font-serif italic"
                style={{ left: `${openLabel.left * 100}%`, top: `${openLabel.top * 100}%` }}
              >
                <svg width="68" height="40" viewBox="0 0 68 40" fill="none" aria-hidden="true">
                  <path
                    d="M65 3 Q20 1 3 36 L4 24 M3 36 L15 31"
                    stroke="currentColor"
                    strokeWidth="1.45"
                    strokeLinecap="round"
                  />
                </svg>
                <span>tcp.tal, line {actionByName.get('active_open')?.line}</span>
              </div>
            )}
            <MachineDiagram
              machine={machine}
              layouts={layouts}
              active={shown?.kind === 'action' ? shown.name : null}
              pinned={pinned?.kind === 'action' ? pinned.name : null}
              activeNode={shown?.kind === 'node' ? shown.name : null}
              pinnedNode={pinned?.kind === 'node' ? pinned.name : null}
              hint={null}
              onPin={(name) => togglePin({ kind: 'action', name })}
              onPinNode={(name) => togglePin({ kind: 'node', name })}
              onFocus={setFocus}
            />
          </div>
        </div>

        <p className="mt-1.5 font-sans text-[12px] text-(--muted) lg:hidden">
          Swipe to pan. Tap a state or action to inspect it.
        </p>

        {/* The inspector stays with its figure even when opened through the index. */}
        <div
          data-action-pin
          className="tcp-selection mt-2 flex flex-wrap items-center justify-between gap-x-4 gap-y-2 border-y border-(--rule) py-2 font-sans text-[13px] text-(--ink-2)"
        >
          <div className="flex min-w-0 flex-1 flex-wrap items-center gap-x-3 gap-y-2">
            <div aria-live="polite" className="flex min-w-0 flex-1 flex-wrap items-center gap-x-3 gap-y-1">
              {actionDetails ? (
                <>
                  <span className="t-mono rounded bg-(--mark) px-1.5 py-0.5 text-[12px] font-medium text-(--ink)">
                    {actionDetails.card?.env ? 'env action' : 'action'} {actionDetails.name}
                  </span>
                  <span className="t-mono text-[12.5px] text-(--ink)">
                    {actionDetails.edges
                      .slice(0, 3)
                      .map((e) => `${fromLabel(e)} → ${e.to}`)
                      .join(' · ')}
                    {actionDetails.edges.length > 3 ? ` · +${actionDetails.edges.length - 3} more` : ''}
                  </span>
                  {actionDetails.card && actionDetails.card.writes.length > 0 && (
                    <span className="text-(--muted)">
                      writes <code className="t-mono text-[12px]">{actionDetails.card.writes.join(', ')}</code>
                    </span>
                  )}
                  {actionDetails.card && (
                    <span className="t-mono text-[12px] text-(--muted)">tcp.tal:{actionDetails.card.line}</span>
                  )}
                </>
              ) : nodeDetails ? (
                <>
                  <span className="t-mono rounded bg-(--ink) px-1.5 py-0.5 text-[12px] font-medium text-(--on-ink)">
                    {nodeDetails.name}
                  </span>
                  <span className="text-(--muted)">
                    {nodeDetails.incoming.length} incoming · {nodeDetails.outgoing.length} outgoing
                    {nodeDetails.initial ? ' · initial state' : ''}
                  </span>
                </>
              ) : (
                <span className="text-(--muted)">
                  Select a state or action in the diagram (arrow keys, Enter) or picker to trace transitions and inspect{' '}
                  <code className="t-mono text-[12px]">tcp.tal</code> source.
                </span>
              )}
            </div>
          </div>

          <div className="ml-auto flex shrink-0 items-center gap-2 text-[12px] text-(--muted)">
            {pinned ? (
              <button
                type="button"
                onClick={() => clearPinned(true)}
                className="inline-flex min-h-11 cursor-pointer items-center rounded-md px-2.5 underline decoration-(--rule-strong) underline-offset-4 hover:text-(--ink) focus-visible:outline-2 focus-visible:outline-(--focus)"
              >
                Close (Esc)
              </button>
            ) : shown ? (
              <button
                type="button"
                onClick={() => openInspector(shown, true)}
                className="inline-flex min-h-11 cursor-pointer items-center rounded-md px-2.5 underline decoration-(--rule-strong) underline-offset-4 hover:text-(--ink) focus-visible:outline-2 focus-visible:outline-(--focus)"
              >
                Inspect
              </button>
            ) : null}
          </div>
        </div>

        {/* Workbench-style details panel when a state or action is selected (pinned). */}
        {pinned && (
          // biome-ignore lint/a11y/useSemanticElements: live details inspector with direct keyboard focus entry
          <div
            ref={inspectorRef}
            role="region"
            aria-labelledby="tcp-inspector-heading"
            tabIndex={-1}
            data-action-pin
            className="mt-3 rounded-lg border border-(--rule-strong) bg-(--surface) p-4 font-sans text-[13px] outline-none focus-visible:outline-2 focus-visible:outline-(--focus)"
          >
            {pinned.kind === 'action' ? (
              <div className="grid gap-6 lg:grid-cols-[minmax(0,24rem)_minmax(0,1fr)]">
                <div className="space-y-3">
                  <div className="flex items-baseline justify-between gap-2">
                    <h3 id="tcp-inspector-heading" className="t-mono text-[14px] font-semibold text-(--ink)">
                      {pinnedAction?.env ? 'env action ' : 'action '}
                      {pinned.name}
                    </h3>
                    {pinnedAction && (
                      <span className="t-mono text-[12px] text-(--muted)">tcp.tal:{pinnedAction.line}</span>
                    )}
                  </div>

                  <div>
                    <div className="text-[11px] font-medium tracking-wider text-(--muted) uppercase">Transitions</div>
                    <ul className="mt-1.5 space-y-1">
                      {pinnedActionEdges.map((e) => (
                        <li
                          key={`${e.from}->${e.to}`}
                          className="t-mono flex flex-wrap items-center gap-1.5 text-[12.5px]"
                        >
                          {e.from === '*' ? (
                            <span className="text-(--muted)">any state</span>
                          ) : (
                            <button
                              type="button"
                              onClick={() => setPinned({ kind: 'node', name: e.from })}
                              className="inline-flex cursor-pointer items-center underline decoration-(--rule-strong) underline-offset-3 hover:text-(--ink) max-lg:min-h-11 pointer-coarse:min-h-11"
                            >
                              {fromLabel(e)}
                            </button>
                          )}
                          <span className="text-(--muted)">→</span>
                          <button
                            type="button"
                            onClick={() => setPinned({ kind: 'node', name: e.to })}
                            className="inline-flex cursor-pointer items-center underline decoration-(--rule-strong) underline-offset-3 hover:text-(--ink) max-lg:min-h-11 pointer-coarse:min-h-11"
                          >
                            {e.to}
                          </button>
                        </li>
                      ))}
                    </ul>
                  </div>

                  {pinnedAction && (
                    <div className="grid grid-cols-2 gap-3 border-t border-(--rule) pt-3">
                      <div>
                        <div className="text-[11px] font-medium tracking-wider text-(--muted) uppercase">Reads</div>
                        <div className="t-mono mt-1 text-[12px] text-(--ink-2)">
                          {pinnedAction.reads.length ? pinnedAction.reads.join(', ') : 'none'}
                        </div>
                      </div>
                      <div>
                        <div className="text-[11px] font-medium tracking-wider text-(--muted) uppercase">Writes</div>
                        <div className="t-mono mt-1 text-[12px] text-(--ink-2)">
                          {pinnedAction.writes.length ? pinnedAction.writes.join(', ') : 'none'}
                        </div>
                      </div>
                    </div>
                  )}

                  {pinnedActionNeeds.length > 0 && (
                    <div className="border-t border-(--rule) pt-3">
                      <div className="text-[11px] font-medium tracking-wider text-(--muted) uppercase">Requires</div>
                      <ul className="t-mono mt-1 space-y-0.5 text-[12px] text-(--ink-2)">
                        {pinnedActionNeeds.map((cond) => (
                          <li key={cond}>{cond}</li>
                        ))}
                      </ul>
                    </div>
                  )}
                </div>

                {pinnedSnippet && (
                  <div className="min-w-0 border-t border-(--rule) pt-3 lg:border-t-0 lg:border-l lg:pt-0 lg:pl-6">
                    <div className="flex items-baseline justify-between">
                      <span className="text-[11px] font-medium tracking-wider text-(--muted) uppercase">Source</span>
                      <span className="t-mono text-[11.5px] text-(--muted)">
                        tcp.tal, lines {pinnedSnippet.from}–{pinnedSnippet.from + pinnedSnippet.lines.length - 1}
                      </span>
                    </div>
                    <pre className="t-mono mt-2 max-h-72 overflow-auto text-[12.5px] leading-[1.65]">
                      {pinnedSnippet.lines.map((line, i) => (
                        // biome-ignore lint/suspicious/noArrayIndexKey: fixed lines of a source excerpt
                        <div key={i} className="grid grid-cols-[3ch_1fr] gap-x-[2ch]">
                          <span aria-hidden className="t-num text-right text-(--muted) select-none">
                            {pinnedSnippet.from + i}
                          </span>
                          <span>{line === '' ? ' ' : tokens(line)}</span>
                        </div>
                      ))}
                    </pre>
                  </div>
                )}
              </div>
            ) : (
              <div className="space-y-3">
                <div className="flex flex-wrap items-baseline justify-between gap-2">
                  <h3 id="tcp-inspector-heading" className="t-mono text-[14px] font-semibold text-(--ink)">
                    State {pinned.name}
                  </h3>
                  <span className="text-[12px] text-(--muted)">Select any action to inspect its tcp.tal source</span>
                </div>
                <div className="grid gap-6 sm:grid-cols-2">
                  <div>
                    <div className="text-[11px] font-medium tracking-wider text-(--muted) uppercase">
                      Incoming ({pinnedNodeIncoming.length})
                    </div>
                    <ul className="mt-1.5 space-y-1.5">
                      {pinnedNodeIncoming.map((e) => (
                        <li
                          key={`in-${e.from}->${e.to}`}
                          className="t-mono flex flex-wrap items-center gap-1.5 text-[12.5px]"
                        >
                          <span className="text-(--muted)">{fromLabel(e)}</span>
                          <span className="text-(--muted)">→</span>
                          {e.actions.map((a) => (
                            <button
                              key={a.name}
                              type="button"
                              onClick={() => setPinned({ kind: 'action', name: a.name })}
                              className="inline-flex cursor-pointer items-center rounded bg-(--mark) px-2 py-0.5 text-[12px] text-(--ink) hover:underline max-lg:min-h-11 pointer-coarse:min-h-11"
                            >
                              {a.name}
                            </button>
                          ))}
                        </li>
                      ))}
                    </ul>
                  </div>

                  <div>
                    <div className="text-[11px] font-medium tracking-wider text-(--muted) uppercase">
                      Outgoing ({pinnedNodeOutgoing.length})
                    </div>
                    <ul className="mt-1.5 space-y-1.5">
                      {pinnedNodeOutgoing.map((e) => (
                        <li
                          key={`out-${e.from}->${e.to}`}
                          className="t-mono flex flex-wrap items-center gap-1.5 text-[12.5px]"
                        >
                          {e.actions.map((a) => (
                            <button
                              key={a.name}
                              type="button"
                              onClick={() => setPinned({ kind: 'action', name: a.name })}
                              className="inline-flex cursor-pointer items-center rounded bg-(--mark) px-2 py-0.5 text-[12px] text-(--ink) hover:underline max-lg:min-h-11 pointer-coarse:min-h-11"
                            >
                              {a.name}
                            </button>
                          ))}
                          <span className="text-(--muted)">→</span>
                          <button
                            type="button"
                            onClick={() => setPinned({ kind: 'node', name: e.to })}
                            className="inline-flex cursor-pointer items-center underline decoration-(--rule-strong) underline-offset-3 hover:text-(--ink) max-lg:min-h-11 pointer-coarse:min-h-11"
                          >
                            {e.to}
                          </button>
                        </li>
                      ))}
                    </ul>
                  </div>
                </div>
              </div>
            )}
          </div>
        )}
      </div>
      <figcaption className="machine-caption t-pretty mt-2 font-sans text-[13px] leading-[1.45] text-(--muted)">
        <div>
          <strong>Figure 2.</strong> TCP connection states drawn by <code className="t-mono text-[0.92em]">talia</code>{' '}
          from <code className="t-mono text-[0.92em]">tcp.tal</code>.
        </div>
        <details
          className="tcp-index"
          data-action-pin
          onKeyDown={(event) => {
            if (event.key === 'Escape') {
              event.currentTarget.open = false;
              event.currentTarget.querySelector('summary')?.focus();
            }
          }}
        >
          <summary>State and action index</summary>
          {(['node', 'action'] as const).map((kind) => {
            const names =
              kind === 'node' ? machine.nodes.map((n) => n.name).sort((a, b) => a.localeCompare(b)) : pickerActions;
            return (
              <fieldset key={kind}>
                <legend>
                  {kind === 'node' ? 'States' : 'Actions'} ({names.length})
                </legend>
                {names.map((name) => (
                  <button
                    type="button"
                    key={name}
                    onClick={(event) => {
                      const details = event.currentTarget.closest('details');
                      if (details) {
                        details.open = false;
                        details.querySelector('summary')?.focus({ preventScroll: true });
                      }
                      openInspector({ kind, name }, true);
                    }}
                  >
                    {name}
                  </button>
                ))}
              </fieldset>
            );
          })}
        </details>
      </figcaption>
    </>
  );
}
