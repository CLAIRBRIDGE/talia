'use client';

import { type KeyboardEvent, useEffect, useId, useMemo, useRef, useState } from 'react';
import {
  type Anchor,
  actionLines,
  type Box,
  DOT,
  type Drawn,
  type Engine,
  edgeKey,
  fromName,
  LABEL_H,
  type Layout,
  labelBoxes,
  labelLines,
  labelWidth,
  lineStart,
  loadEngine,
  PHONE_WIDTH,
  pathPoints,
  plan,
  STACK,
} from '@/lib/diagram-layout';
import { KNOBS } from '@/lib/diagram-route';
import type { Machine } from '@/lib/model-view';

/* One state machine as a diagram. From md the states run left to right; on a phone they run top to bottom, so the
   diagram fits the width instead of scrolling sideways. The arrows show the action names; an action's condition is in
   its spoken label and, on a phone, in the line under the diagram. The layout comes from lib/diagram-layout.ts: made
   at build time when the page hands it over (`layouts`), else by the engine in the browser. */

const HINT_CHAR = 6.8; // the serif italic at 15px, per character, roughly
const LABEL_CHAR = 7.2; // JetBrains Mono at 12px
const FRAME_NAME = 'any state';
const MISSING = new Error('no layout made ahead for this input');

/** A diagram that could not be drawn, and why: the engine refused the request or answered in another version (an old
    talia.wasm in a cache after a deploy, for example). The page shows the reason in the diagram's place. */
export type Refused = { refused: string };

/** The diagram for this machine and direction: from layouts made ahead if they cover it, else from the engine, once
    it has loaded. null while the engine loads; 'failed' when it cannot load in this browser; `Refused` when the
    engine's answer cannot be drawn. No error leaves this hook, so the rest of the page stays. */
export function useDrawn(
  m: Machine,
  vertical: boolean,
  layouts?: Record<string, string>,
): Drawn | null | 'failed' | Refused {
  const [engine, setEngine] = useState<Engine | null | 'failed'>(null);
  const drawn = useMemo(() => {
    const live = engine && engine !== 'failed' ? engine : null;
    try {
      return plan(m, vertical, (input) => {
        const ready = layouts?.[input];
        if (ready !== undefined) return ready;
        if (live) return live.run(input);
        throw MISSING;
      });
    } catch (e) {
      if (e !== MISSING) return { refused: e instanceof Error ? e.message : String(e) };
      return engine === 'failed' ? 'failed' : null;
    }
  }, [m, vertical, layouts, engine]);
  const waiting = drawn === null && engine === null;
  useEffect(() => {
    if (!waiting) return;
    let live = true;
    loadEngine().then(
      (e) => live && setEngine(e),
      () => live && setEngine('failed'),
    );
    return () => {
      live = false;
    };
  }, [waiting]);
  return drawn;
}

export function MachineDiagram({
  machine: full,
  active,
  pinned,
  activeNode,
  pinnedNode = null,
  hint,
  onPin,
  onPinNode,
  onFocus,
  vertical = false,
  interactive = true,
  layouts,
  className = '',
}: {
  machine: Machine;
  active: string | null;
  pinned: string | null;
  activeNode: string | null;
  pinnedNode?: string | null;
  /** null: this diagram never carries the note; true or false: it does, shown or faded out. */
  hint: boolean | null;
  onPin: (action: string) => void;
  onPinNode?: (node: string) => void;
  onFocus: (f: { kind: 'action'; name: string } | { kind: 'node'; name: string } | null) => void;
  vertical?: boolean;
  interactive?: boolean;
  /** Layouts recorded ahead (lib/recorded.ts), keyed by the engine input. */
  layouts?: Record<string, string>;
  className?: string;
}) {
  const D = useDrawn(full, vertical, layouts);
  const svgRef = useRef<SVGSVGElement>(null);
  const [rovingKey, setRovingKey] = useState<string | null>(null);
  // One page may draw the same machine more than once: the ids of the arrowheads are this instance's own.
  const own = useId().replace(/\W/g, '');
  const id = `m-${full.state}-${vertical ? 'v' : 'h'}-${own}`;
  const note = useMemo(
    () => (hint === null || !D || D === 'failed' || 'refused' in D ? null : hintPlace(D.machine, D.layout, vertical)),
    [hint, D, vertical],
  );
  const navKeys = useMemo(() => {
    if (!interactive || !D || D === 'failed' || 'refused' in D) return [];
    const keys: string[] = [];
    for (const e of D.machine.edges) {
      if (!D.layout.geom.get(edgeKey(e))) continue;
      for (const x of e.actions) keys.push(`action:${edgeKey(e)}:${x.name}`);
    }
    if (onPinNode) {
      for (const n of D.layout.nodes) keys.push(`node:${n.name}`);
    }
    return keys;
  }, [interactive, D, onPinNode]);
  const currentRoving = rovingKey && navKeys.includes(rovingKey) ? rovingKey : (navKeys[0] ?? null);

  const moveRoving = (ev: KeyboardEvent<SVGGElement>, key: string) => {
    const idx = navKeys.indexOf(key);
    if (idx < 0 || navKeys.length < 2) return false;
    let next = -1;
    if (ev.key === 'ArrowRight' || ev.key === 'ArrowDown') next = (idx + 1) % navKeys.length;
    else if (ev.key === 'ArrowLeft' || ev.key === 'ArrowUp') next = (idx - 1 + navKeys.length) % navKeys.length;
    else if (ev.key === 'Home') next = 0;
    else if (ev.key === 'End') next = navKeys.length - 1;
    if (next < 0) return false;
    ev.preventDefault();
    const targetKey = navKeys[next];
    setRovingKey(targetKey);
    const el = svgRef.current?.querySelector<SVGGElement>(`[data-nav-key="${CSS.escape(targetKey)}"]`);
    el?.focus();
    el?.scrollIntoView({ block: 'nearest', inline: 'nearest' });
    return true;
  };

  if (!D || D === 'failed' || 'refused' in D) {
    return (
      <p aria-live="polite" className={`px-2 py-6 text-[13px] text-(--muted) ${className}`}>
        {D === 'failed'
          ? 'The diagram could not load in this browser.'
          : D
            ? `The diagram could not be drawn: ${D.refused}. Reload the page to load the engine of this release.`
            : 'Drawing the diagram…'}
      </p>
    );
  }
  const { machine, layout: L } = D;
  const frame = L.frame;
  // The diagram keeps the note's room whether or not the note shows, so it never moves when the note goes.
  const width = note ? Math.max(L.width, note.right + 8) : L.width;

  return (
    // biome-ignore lint/a11y/useSemanticElements: an SVG diagram labelled as one group for screen readers
    <svg
      ref={svgRef}
      viewBox={`0 0 ${width} ${L.height}`}
      width={width}
      // Drawn at its own size on a phone, where shrinking took the 12px labels to 10.4px. A wide screen may shrink a
      // diagram by a tenth to avoid a scroll bar, and a wider one still scrolls.
      className={`mx-auto block h-auto select-none ${vertical ? '' : 'max-w-full'} ${className}`}
      style={vertical ? undefined : { minWidth: width * 0.9 }}
      role={interactive ? 'group' : 'img'}
      aria-label={`States of ${machine.label}: ${machine.nodes.map((n) => n.name).join(', ')}`}
    >
      <defs>
        {(['ink', 'muted'] as const).map((k) => (
          <marker
            key={k}
            id={`${id}-arrow-${k}`}
            viewBox="0 0 10 10"
            refX="8"
            refY="5"
            markerWidth="7"
            markerHeight="7"
            orient="auto-start-reverse"
          >
            <path d="M0,0 L10,5 L0,10 z" fill={`var(--${k})`} />
          </marker>
        ))}
      </defs>

      {/* The statechart frame: every state is inside it, and an arrow that starts on it starts from any state. Its
          name sits on its bottom edge, at the right, away from the side where the arrows start. A machine with one
          copy for each key has two copies of the frame behind it, like a stack of cards. */}
      {frame && (
        <g aria-hidden>
          {(machine.each ? [2, 1] : []).map((k) => (
            <rect
              key={k}
              x={frame.x0 + k * STACK}
              y={frame.y0 + k * STACK}
              width={frame.x1 - frame.x0}
              height={frame.y1 - frame.y0}
              rx={12}
              fill="var(--surface)"
              stroke="var(--rule-strong)"
              strokeWidth={1}
            />
          ))}
          <rect
            x={frame.x0}
            y={frame.y0}
            width={frame.x1 - frame.x0}
            height={frame.y1 - frame.y0}
            rx={12}
            fill={machine.each ? 'var(--surface)' : 'none'}
            stroke="var(--rule-strong)"
            strokeWidth={1.25}
          />
          {L.anyFrame && (
            <>
              <rect
                x={frame.x1 - 16 - FRAME_NAME.length * LABEL_CHAR - 8}
                y={frame.y1 - 8}
                width={FRAME_NAME.length * LABEL_CHAR + 8}
                height={16}
                fill="var(--surface)"
              />
              <text
                x={frame.x1 - 20}
                y={frame.y1 + 4}
                textAnchor="end"
                fontSize="12"
                className="t-mono"
                fill="var(--muted)"
              >
                {FRAME_NAME}
              </text>
            </>
          )}
        </g>
      )}

      {/* A frame around a few states: the arrow that starts on it starts from any of them. */}
      {L.groups.map((b) => (
        <rect
          key={`${b.x0},${b.y0}`}
          aria-hidden
          x={b.x0}
          y={b.y0}
          width={b.x1 - b.x0}
          height={b.y1 - b.y0}
          rx={10}
          fill="none"
          stroke="var(--rule-strong)"
          strokeWidth={1.25}
        />
      ))}

      {/* The start: a filled dot, and an arrow from it to each initial state. */}
      {L.dot && (
        <g aria-hidden>
          {L.starts.map((d) => (
            <path
              key={d}
              d={d}
              fill="none"
              stroke="var(--ink)"
              strokeWidth={KNOBS.weight}
              markerEnd={`url(#${id}-arrow-ink)`}
            />
          ))}
          {L.dotBox && (
            <rect
              x={L.dotBox.x0}
              y={L.dotBox.y0}
              width={L.dotBox.x1 - L.dotBox.x0}
              height={L.dotBox.y1 - L.dotBox.y0}
              rx={DOT / 2}
              fill="var(--ink)"
            />
          )}
        </g>
      )}

      {machine.edges.map((e) => {
        const g = L.geom.get(edgeKey(e));
        if (!g) return null;
        const touchesNode = activeNode !== null && ((e.group ?? [e.from]).includes(activeNode) || e.to === activeNode);
        const on = active !== null ? e.actions.some((x) => x.name === active) : touchesNode;
        const dim = (active !== null || activeNode !== null) && !on;
        const color = dim ? 'var(--muted)' : 'var(--ink)';
        return (
          <g key={edgeKey(e)}>
            <path
              d={g.d}
              fill="none"
              stroke={color}
              strokeWidth={on ? KNOBS.weight + 0.5 : KNOBS.weight}
              strokeDasharray={e.preserves ? '4 4' : undefined}
              markerEnd={`url(#${id}-arrow-${dim ? 'muted' : 'ink'})`}
            />
            {e.actions.map((x, i) => {
              const at = lineStart(e, i);
              const { x: lx, y: yy } = g.label(at);
              const lit = x.name === active;
              const w = labelWidth(x);
              const left = g.anchor === 'middle' ? lx - w / 2 : g.anchor === 'start' ? lx - 5 : lx - w + 5;
              const labelContent = (
                <>
                  <rect
                    x={left}
                    y={yy - 13}
                    width={w}
                    height={actionLines(x) * LABEL_H - 1}
                    rx={4}
                    fill={lit ? 'var(--mark)' : 'var(--surface)'}
                    stroke="transparent"
                    strokeWidth="2"
                  />
                  {labelLines(x).map((line, j) => {
                    const p = g.label(at + j);
                    return (
                      <text
                        key={p.y}
                        x={p.x}
                        y={p.y}
                        textAnchor={g.anchor}
                        fontSize={KNOBS.label}
                        className="t-mono"
                        fontWeight={lit ? 600 : 400}
                        fill={dim && !lit ? 'var(--muted)' : 'var(--ink-2)'}
                      >
                        {line}
                        {x.qualifier === 'all' && j === actionLines(x) - 1 && <tspan fill="var(--muted)"> ∀</tspan>}
                      </text>
                    );
                  })}
                  {/* A dotted underline, the usual cue that a word does something. Hidden while lit or static. */}
                  {interactive && !lit && (
                    <line
                      x1={left + 5}
                      x2={left + w - 5}
                      y1={yy + 3 + (actionLines(x) - 1) * LABEL_H}
                      y2={yy + 3 + (actionLines(x) - 1) * LABEL_H}
                      stroke="var(--muted)"
                      strokeWidth="1.2"
                      strokeDasharray="1 3"
                      strokeLinecap="round"
                    />
                  )}
                </>
              );
              if (!interactive) {
                return <g key={x.name}>{labelContent}</g>;
              }
              const navKey = `action:${edgeKey(e)}:${x.name}`;
              return (
                // A tap or click selects the action: its arrows, its label and its lines in the source stay lit.
                // biome-ignore lint/a11y/useSemanticElements: a label inside an SVG diagram; <button> cannot sit in SVG
                <g
                  key={x.name}
                  role="button"
                  tabIndex={navKey === currentRoving ? 0 : -1}
                  data-nav-key={navKey}
                  data-action-pin
                  data-action={x.name}
                  aria-pressed={pinned === x.name}
                  aria-label={`${x.name}: ${fromName(e)} to ${e.to}${x.qualifier === 'all' ? ', once every key is there' : ''}${
                    x.needs.length ? `, if ${x.needs.join(' and ')}` : ''
                  }${x.effects.length ? `; also writes ${x.effects.join(', ')}` : ''}.`}
                  className="cursor-pointer outline-none [&:focus-visible>rect:not(.hit)]:stroke-(--focus)"
                  onPointerEnter={() => onFocus({ kind: 'action', name: x.name })}
                  onPointerLeave={() => onFocus(null)}
                  onFocus={() => {
                    setRovingKey(navKey);
                    onFocus({ kind: 'action', name: x.name });
                  }}
                  onBlur={(ev) => {
                    if (!svgRef.current?.contains(ev.relatedTarget as Node | null)) onFocus(null);
                  }}
                  onClick={() => {
                    setRovingKey(navKey);
                    onPin(x.name);
                  }}
                  onKeyDown={(ev) => {
                    if (moveRoving(ev, navKey)) return;
                    if (ev.key !== 'Enter' && ev.key !== ' ') return;
                    ev.preventDefault();
                    onPin(x.name);
                  }}
                >
                  <rect
                    className="hit"
                    x={left - 5}
                    y={yy - 18}
                    width={Math.max(36, w + 10)}
                    height={Math.max(28, actionLines(x) * LABEL_H + 10)}
                    rx={6}
                    fill="transparent"
                  />
                  {labelContent}
                </g>
              );
            })}
          </g>
        );
      })}

      {L.nodes.map((n) => {
        const lit = activeNode === n.name;
        const touched =
          active !== null
            ? machine.edges.some(
                (e) =>
                  ((e.group ?? [e.from]).includes(n.name) || e.to === n.name) &&
                  e.actions.some((x) => x.name === active),
              )
            : activeNode !== null &&
              machine.edges.some(
                (e) =>
                  ((e.group ?? [e.from]).includes(activeNode) && e.to === n.name) ||
                  (e.to === activeNode && (e.group ?? [e.from]).includes(n.name)),
              );
        const { y } = n;
        const pinNode = interactive && onPinNode;
        const nodeContent = (
          <>
            <rect
              className="hit"
              x={n.x - 6}
              y={y - 6}
              width={n.w + 12}
              height={n.h + 12}
              rx={12}
              fill="transparent"
              strokeWidth="2"
            />
            <rect
              x={n.x}
              y={y}
              width={n.w}
              height={n.h}
              rx={7}
              fill={lit ? 'var(--ink)' : touched ? 'var(--mark)' : 'var(--surface)'}
              stroke={n.any ? 'var(--rule-strong)' : 'var(--ink)'}
              strokeDasharray={n.any ? '4 3' : undefined}
              strokeWidth={1.5}
            />
            <text
              x={n.x + n.w / 2}
              y={y + n.h / 2 + KNOBS.state * 0.35}
              textAnchor="middle"
              fontSize={KNOBS.state}
              fontWeight="600"
              className="t-mono"
              fill={lit ? 'var(--on-ink)' : n.any ? 'var(--muted)' : 'var(--ink)'}
            >
              {n.name}
            </text>
          </>
        );
        if (pinNode) {
          const navKey = `node:${n.name}`;
          return (
            // biome-ignore lint/a11y/useSemanticElements: a state node inside an SVG diagram; <button> cannot sit in SVG
            <g
              key={n.name}
              role="button"
              tabIndex={navKey === currentRoving ? 0 : -1}
              data-nav-key={navKey}
              data-action-pin
              data-state={n.name}
              aria-pressed={pinnedNode === n.name}
              aria-label={`${n.name}${n.initial ? ', initial state' : ' state'}.`}
              className="cursor-pointer outline-none [&:focus-visible>rect.hit]:stroke-(--focus)"
              onPointerEnter={() => onFocus({ kind: 'node', name: n.name })}
              onPointerLeave={() => onFocus(null)}
              onFocus={() => {
                setRovingKey(navKey);
                onFocus({ kind: 'node', name: n.name });
              }}
              onBlur={(ev) => {
                if (!svgRef.current?.contains(ev.relatedTarget as Node | null)) onFocus(null);
              }}
              onClick={() => {
                setRovingKey(navKey);
                onPinNode(n.name);
              }}
              onKeyDown={(ev) => {
                if (moveRoving(ev, navKey)) return;
                if (ev.key !== 'Enter' && ev.key !== ' ') return;
                ev.preventDefault();
                onPinNode(n.name);
              }}
            >
              {nodeContent}
            </g>
          );
        }
        return (
          // biome-ignore lint/a11y/noInteractiveElementToNoninteractiveRole: hover only highlights the source; to assistive tech it is a described picture, and the action list beside it carries the same content.
          <g
            key={n.name}
            role={interactive ? 'img' : undefined}
            aria-label={interactive ? `${n.name}${n.initial ? ', initial' : ''}.` : undefined}
            className={interactive ? 'outline-none [&:focus-visible>rect.hit]:stroke-(--focus)' : undefined}
            onPointerEnter={interactive ? () => onFocus({ kind: 'node', name: n.name }) : undefined}
            onPointerLeave={interactive ? () => onFocus(null) : undefined}
          >
            {nodeContent}
          </g>
        );
      })}

      {note && (
        <g
          aria-hidden
          className={`pointer-events-none transition-opacity duration-300 ease-out motion-reduce:transition-none ${hint ? 'opacity-100' : 'opacity-0'}`}
        >
          <text
            x={note.text.x}
            y={note.text.y}
            textAnchor={note.text.anchor}
            fontSize="15"
            className="font-serif italic"
            fill="var(--ink-2)"
          >
            {vertical ? 'tap an action' : 'select an action'}
          </text>
          <path
            d={note.arrow}
            fill="none"
            stroke="var(--ink-2)"
            strokeWidth="1.25"
            strokeLinecap="round"
            strokeLinejoin="round"
          />
        </g>
      )}
    </svg>
  );
}

/** On a phone: the selected action's condition, once per card under the diagrams, so a tap never moves the diagram.
    When `quiet` is set (e.g. a second compared diagram with `noHint`), the idle prompt is omitted until tapped. */
export function ConditionLine({
  machines,
  action,
  quiet = false,
  className = '',
}: {
  machines: Machine[];
  action: string | null;
  quiet?: boolean;
  className?: string;
}) {
  const arrows = action
    ? machines.flatMap((m) =>
        m.edges.filter((e) => e.actions.some((a) => a.name === action)).map((e) => ({ machine: m, edge: e })),
      )
    : [];
  if (arrows.length === 0 && quiet) return null;
  return (
    <div
      aria-live="polite"
      className={`min-h-[52px] border-b border-(--rule) px-3 py-2 text-[13px] leading-[18px] ${className}`}
    >
      {arrows.length === 0 ? (
        <p className="text-(--muted)">Select an action to see its condition.</p>
      ) : (
        arrows.map(({ machine, edge: e }) => {
          const guard = e.actions.find((x) => x.name === action)?.needs ?? [];
          return (
            <p key={`${machine.state}-${edgeKey(e)}`} className="t-mono text-[12px]">
              <span className="font-semibold text-(--ink)">{action}</span>
              <span className="text-(--ink-2)">
                : {fromName(e)} → {e.to}
              </span>
              {guard.length > 0 && <span className="text-(--muted)">, if {guard.join(' and ')}</span>}
            </p>
          );
        })
      )}
    </div>
  );
}

const overlaps = (a: Box, b: Box) => a.x0 < b.x1 && b.x0 < a.x1 && a.y0 < b.y1 && b.y0 < a.y1;

/** Where the handwritten note goes: beside one action label, with a hand-drawn curve from the words to it. The labels
    are tried from the top left; around each, a few spots are tried (above left, above right, right, left, below), and
    the first spot clear of every state, label and arrow wins. With no clear spot there is no note. */
function hintPlace(m: Machine, L: Layout, vertical: boolean) {
  const words = vertical ? 'tap an action' : 'select an action';
  const tw = words.length * HINT_CHAR;
  const labels: Box[] = [];
  const busy: Box[] = L.nodes.map((n) => ({ x0: n.x - 6, y0: n.y - 6, x1: n.x + n.w + 6, y1: n.y + n.h + 6 }));
  const points: { x: number; y: number }[] = [];
  for (const e of m.edges) {
    const g = L.geom.get(edgeKey(e));
    if (!g) continue;
    for (const box of labelBoxes(e, g)) {
      labels.push(box);
      busy.push({ x0: box.x0 - 4, y0: box.y0 - 4, x1: box.x1 + 4, y1: box.y1 + 4 });
    }
    points.push(...pathPoints(g.d));
  }
  // The start dot and its arrows.
  if (L.dot) busy.push({ x0: L.dot.x - 8, y0: L.dot.y - 8, x1: L.dot.x + 8, y1: L.dot.y + 8 });
  for (const d of L.starts) points.push(...pathPoints(d));
  // Points along the frames, and the big frame's name and the copies behind it.
  const edgeOf = (b: Box) => {
    for (let x = b.x0; x <= b.x1; x += 6) points.push({ x, y: b.y0 }, { x, y: b.y1 });
    for (let y = b.y0; y <= b.y1; y += 6) points.push({ x: b.x0, y }, { x: b.x1, y });
  };
  for (const b of L.groups) edgeOf(b);
  const fr = L.frame;
  if (fr) {
    edgeOf(fr);
    if (m.each) edgeOf({ x0: fr.x0 + 2 * STACK, y0: fr.y0 + 2 * STACK, x1: fr.x1 + 2 * STACK, y1: fr.y1 + 2 * STACK });
    if (L.anyFrame) {
      busy.push({ x0: fr.x1 - 24 - FRAME_NAME.length * LABEL_CHAR, y0: fr.y1 - 10, x1: fr.x1, y1: fr.y1 + 10 });
    }
  }
  // First inside the diagram; only if no spot is clear there, the note may widen it a little: on a phone up to the
  // phone's room, else by up to 160.
  const wide = vertical ? Math.max(L.width, PHONE_WIDTH) : L.width + 160;
  return place(L.width) ?? (wide > L.width ? place(wide) : null);

  function place(room: number) {
    const clear = (b: Box) =>
      b.x0 >= 4 &&
      b.y0 >= 4 &&
      b.x1 <= room - 4 &&
      b.y1 <= L.height - 4 &&
      !busy.some((o) => overlaps(o, b)) &&
      !points.some((q) => q.x > b.x0 - 4 && q.x < b.x1 + 4 && q.y > b.y0 - 4 && q.y < b.y1 + 4);
    const H = 16; // the words' box: 12 above the baseline, 4 below
    for (const l of [...labels].sort((a, b) => a.y0 - b.y0 || a.x0 - b.x0)) {
      const spots: { box: Box; to: { x: number; y: number } }[] = [
        {
          box: { x0: l.x0 - 14 - tw, y0: l.y0 - 14 - H, x1: l.x0 - 14, y1: l.y0 - 14 },
          to: { x: l.x0 + 2, y: l.y0 - 3 },
        },
        {
          box: { x0: l.x1 + 14, y0: l.y0 - 14 - H, x1: l.x1 + 14 + tw, y1: l.y0 - 14 },
          to: { x: l.x1 - 2, y: l.y0 - 3 },
        },
        {
          box: { x0: l.x1 + 30, y0: l.y0 - 2, x1: l.x1 + 30 + tw, y1: l.y0 - 2 + H },
          to: { x: l.x1 + 4, y: l.y0 + 6 },
        },
        {
          box: { x0: l.x0 - 30 - tw, y0: l.y0 - 2, x1: l.x0 - 30, y1: l.y0 - 2 + H },
          to: { x: l.x0 - 4, y: l.y0 + 6 },
        },
        {
          box: { x0: l.x0 - 14 - tw, y0: l.y1 + 14, x1: l.x0 - 14, y1: l.y1 + 14 + H },
          to: { x: l.x0 + 2, y: l.y1 + 3 },
        },
        {
          box: { x0: l.x1 + 14, y0: l.y1 + 14, x1: l.x1 + 14 + tw, y1: l.y1 + 14 + H },
          to: { x: l.x1 - 2, y: l.y1 + 3 },
        },
      ];
      const spot = spots.find((s) => clear(s.box));
      if (!spot) continue;
      const { box, to } = spot;
      // The curve starts at the words' nearest corner, bows away from the straight line, and ends in a two-stroke
      // arrowhead along its last direction.
      const from = { x: to.x < box.x0 ? box.x0 - 3 : box.x1 + 3, y: to.y < box.y0 ? box.y0 : box.y1 - 6 };
      if (to.x >= box.x0 && to.x <= box.x1) from.x = (box.x0 + box.x1) / 2;
      const c = { x: (from.x + to.x) / 2 + (to.y - from.y) / 4, y: (from.y + to.y) / 2 - (to.x - from.x) / 4 };
      const ang = Math.atan2(to.y - c.y, to.x - c.x);
      const head = (turn: number) => `${to.x - 7 * Math.cos(ang + turn)},${to.y - 7 * Math.sin(ang + turn)}`;
      const arrow = `M${from.x},${from.y} Q${c.x},${c.y} ${to.x},${to.y} M${head(0.5)} L${to.x},${to.y} L${head(-0.5)}`;
      const anchor: Anchor = 'start';
      return { text: { x: box.x0, y: box.y0 + 12, anchor }, arrow, right: box.x1 };
    }
    return null;
  }
}
