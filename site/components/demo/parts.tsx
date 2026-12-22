'use client';

import { Check, ChevronDown, Copy, OctagonAlert, Target } from 'lucide-react';
import Link from 'next/link';
import { type ReactNode, useEffect, useLayoutEffect, useMemo, useRef, useState } from 'react';
import {
  type GEdge,
  INSTALL,
  keyOf,
  type Scenario,
  type Step,
  scenarios,
  type Trace,
  type Verdict,
} from '@/lib/demo/model';
import grammar from '../../../editor/textmate/talia.tmLanguage.json';

/* State shared by every variant: which model, which trace, which step. */
export function useHero() {
  const [id, setId] = useState<Scenario['id']>('correct');
  const scenario = scenarios[id];
  const [custom, setCustom] = useState<Trace | null>(null);
  const trace = custom ?? scenario.trace;
  const [active, setActive] = useState(scenario.trace.steps.length - 1);
  return {
    scenario,
    trace,
    active,
    setActive,
    setScenario(next: Scenario['id']) {
      setId(next);
      setCustom(null);
      setActive(scenarios[next].trace.steps.length - 1);
    },
    showTrace(t: Trace | null) {
      setCustom(t);
      setActive((t ?? scenario.trace).steps.length - 1);
    },
  };
}
export type Hero = ReturnType<typeof useHero>;

/* ---------- Source ---------- */

// The keywords come from the docs grammar (editor/textmate in the Talia repo, which a test ties to the parser), so the
// demo and the docs agree. Each pattern is `\b(a|b|…)\b`.
// The other roles mirror the grammar's primed, constant, constructor and number rules.
const KEYWORDS = grammar.repository.keyword.patterns.map((p) => p.match.slice(3, -3)).join('|');
const TOKEN = `(\\b(?:${KEYWORDS})\\b)|(\\b[a-z_]\\w*')|(\\b(?:True|False)\\b|(?<![A-Za-z_])\\d+\\b)|(\\b[A-Z]\\w*\\b)|(<=>|=>|&&|\\|\\||!(?!=))|(\\b[a-z_]\\w*(?=\\())`;
const ROLE = ['t-tok-kw', 't-tok-primed', 't-tok-num', 't-tok-type', 't-tok-op', 't-tok-call'];

export function tokens(line: string): ReactNode[] {
  const out: ReactNode[] = [];
  const comment = line.indexOf('#');
  const code = comment >= 0 ? line.slice(0, comment) : line;
  const re = new RegExp(TOKEN, 'g');
  let last = 0;
  let m: RegExpExecArray | null = re.exec(code);
  while (m) {
    if (m.index > last) out.push(code.slice(last, m.index));
    out.push(
      <span key={m.index} className={ROLE[m.slice(1).findIndex(Boolean)]}>
        {m[0]}
      </span>,
    );
    last = m.index + m[0].length;
    m = re.exec(code);
  }
  if (last < code.length) out.push(code.slice(last));
  if (comment >= 0)
    out.push(
      <span key="c" className="t-tok-comment">
        {line.slice(comment)}
      </span>,
    );
  return out;
}

/** Lines of the declaration that starts at `line`, through its closing brace. */
export function blockRange(lines: string[], line: number | null): [number, number] | null {
  if (line == null) return null;
  for (let i = line; i < lines.length; i++) if (lines[i] === '}') return [line, i + 1];
  return [line, line];
}

export function SourcePane({
  scenario,
  activeLine,
  className = '',
  label = true,
}: {
  scenario: Scenario;
  activeLine: number | null;
  className?: string;
  label?: boolean;
}) {
  const lines = useMemo(() => scenario.source.replace(/\n$/, '').split('\n'), [scenario.source]);
  const range = blockRange(lines, activeLine);
  const vRange = blockRange(lines, scenario.violationLine);
  const box = useRef<HTMLDivElement>(null);

  const start = range?.[0];
  const scrollToStart = useRef(() => {});
  scrollToStart.current = () => {
    const el = box.current;
    if (!el || start == null) return;
    const row = el.querySelector<HTMLElement>(`[data-line="${start}"]`);
    if (!row) return;
    const top = row.offsetTop - el.clientHeight / 3;
    el.scrollTop = Math.max(0, top);
  };
  // biome-ignore lint/correctness/useExhaustiveDependencies: scroll again when the model changes, even if the line is the same
  useEffect(() => scrollToStart.current(), [start, scenario.id]);

  // A pane collapsed on a phone (display: none) can't scroll, so when it is opened, scroll to the active block then.
  // Only on that hidden-to-shown change, so a resize never undoes the reader's own scrolling.
  useEffect(() => {
    const el = box.current;
    if (!el) return;
    let shown = el.clientHeight > 0;
    const ro = new ResizeObserver(() => {
      const now = el.clientHeight > 0;
      if (now && !shown) scrollToStart.current();
      shown = now;
    });
    ro.observe(el);
    return () => ro.disconnect();
  }, []);

  return (
    <div className={`flex min-h-0 flex-col ${className}`}>
      {label && (
        <div className="flex items-center justify-between border-b border-(--rule) px-3 py-2 text-[13px] text-(--muted)">
          <span className="t-mono">{scenario.file}</span>
          {scenario.changedLine && <span className="text-(--violation)">line {scenario.changedLine} changed</span>}
        </div>
      )}
      {/* A scrollable region has to be focusable, or keyboard users can't scroll it. */}
      {/* biome-ignore lint/a11y/useSemanticElements: a scroll container inside the demo, not a page section */}
      <div
        ref={box}
        className="t-scroll t-mono t-code relative min-h-0 flex-1 overflow-auto py-2"
        role="region"
        // biome-ignore lint/a11y/noNoninteractiveTabindex: a scrollable region must be focusable to scroll by keyboard
        tabIndex={0}
        aria-label={`Source of ${scenario.file}`}
      >
        {lines.map((text, i) => {
          const n = i + 1;
          const on = range && n >= range[0] && n <= range[1];
          const bad = vRange && n >= vRange[0] && n <= vRange[1];
          return (
            <div
              key={n}
              data-line={n}
              className="t-code-line"
              data-active={on || undefined}
              data-violation={(!on && bad) || undefined}
              data-changed={n === scenario.changedLine || undefined}
            >
              <span className="t-code-num t-num">{n}</span>
              <span className="t-code-text">{text ? tokens(text) : ' '}</span>
            </div>
          );
        })}
      </div>
    </div>
  );
}

/* ---------- State graph ---------- */

const CELL = 100;
const PAD_L = 100;
const PAD_R = 56;
const PAD_T = 56;
const PAD_B = 100;
const R = 28;

/** Viewbox units per rendered pixel, so labels stay legible at any width. */
function useScale(width: number) {
  const ref = useRef<SVGSVGElement>(null);
  const [k, setK] = useState(0.6);
  useLayoutEffect(() => {
    const el = ref.current;
    if (!el) return;
    const ro = new ResizeObserver(() => setK(el.clientWidth / width || 0.6));
    ro.observe(el);
    return () => ro.disconnect();
  }, [width]);
  // At least px/k units, so the text is never drawn under `px` pixels; `max` only limits how far it grows on a wide
  // screen (it used to cap the minimum too, which drew 11px step numbers at 9.9px on a phone).
  return { ref, f: (px: number, max = 40) => Math.max(px / k, Math.min(max, px)) };
}

function pos(big: number, small: number) {
  return { x: PAD_L + big * CELL + CELL / 2, y: PAD_T + (3 - small) * CELL + CELL / 2 };
}

function curve(a: { x: number; y: number }, b: { x: number; y: number }, r = R) {
  const mx = (a.x + b.x) / 2;
  const my = (a.y + b.y) / 2;
  const dx = b.x - a.x;
  const dy = b.y - a.y;
  const len = Math.hypot(dx, dy);
  const off = Math.min(0.2 * len, 70);
  const c = { x: mx - (dy / len) * off, y: my + (dx / len) * off };
  const trim = (p: { x: number; y: number }, by: number) => {
    const ux = c.x - p.x;
    const uy = c.y - p.y;
    const l = Math.hypot(ux, uy);
    return { x: p.x + (ux / l) * by, y: p.y + (uy / l) * by };
  };
  const s = trim(a, r);
  const e = trim(b, r + 4);
  const mid = { x: 0.25 * a.x + 0.5 * c.x + 0.25 * b.x, y: 0.25 * a.y + 0.5 * c.y + 0.25 * b.y };
  return { d: `M${s.x},${s.y} Q${c.x},${c.y} ${e.x},${e.y}`, mid };
}

export function StateGraph({
  scenario,
  trace,
  active,
  onSelectState,
  selected,
  className = '',
}: {
  scenario: Scenario;
  trace: Trace;
  active: number;
  onSelectState?: (id: string) => void;
  selected?: string | null;
  className?: string;
}) {
  const cols = scenario.maxBig + 1;
  const W = PAD_L + cols * CELL + PAD_R;
  const H = PAD_T + 4 * CELL + PAD_B;
  const reach = new Map(scenario.nodes.map((n) => [n.id, n]));
  const pathIds = trace.steps.map((s) => keyOf(s.state));
  const upTo = new Set(pathIds.slice(0, active + 1));
  const current = pathIds[active];
  const goal = trace.kind === 'witness' || scenario.id === 'correct';
  const { ref, f } = useScale(W);
  const r = Math.min(42, Math.max(R, f(13) * 1.45));

  const label = `State graph of ${scenario.file}: ${scenario.states} reachable states. ${
    trace.kind === 'counterexample' ? 'Counterexample' : 'Trace'
  } of ${trace.steps.length - 1} steps; step ${active} is ${trace.steps[active].action}.`;

  return (
    // biome-ignore lint/a11y/useSemanticElements: an SVG diagram labelled as one group for screen readers
    <svg
      ref={ref}
      viewBox={`0 0 ${W} ${H}`}
      className={`block h-auto w-full select-none ${className}`}
      role="group"
      aria-label={label}
    >
      <defs>
        {(['ink', 'violation'] as const).map((k) => (
          <marker
            key={k}
            id={`arrow-${k}`}
            viewBox="0 0 10 10"
            refX="6"
            refY="5"
            markerWidth="7"
            markerHeight="7"
            orient="auto-start-reverse"
          >
            <path d="M0,0 L10,5 L0,10 z" fill={`var(--${k})`} />
          </marker>
        ))}
      </defs>

      {/* Axes */}
      {Array.from({ length: cols }, (_, b) => (
        <text
          // biome-ignore lint/suspicious/noArrayIndexKey: the index is the jug amount, a stable key
          key={`bx${b}`}
          x={pos(b, 0).x}
          y={PAD_T + 4 * CELL + 46}
          textAnchor="middle"
          className="t-mono t-num"
          fontSize={f(12)}
          fill={b > 5 ? 'var(--violation)' : 'var(--muted)'}
        >
          {b}
        </text>
      ))}
      {[0, 1, 2, 3].map((s) => (
        <text
          key={`sy${s}`}
          x={PAD_L - 40}
          y={pos(0, s).y + 5}
          textAnchor="end"
          className="t-mono t-num"
          fontSize={f(12)}
          fill="var(--muted)"
        >
          {s}
        </text>
      ))}
      <text x={PAD_L + (cols * CELL) / 2} y={H - 16} textAnchor="middle" fontSize={f(12, 24)} fill="var(--muted)">
        big jug (holds 5)
      </text>
      <text
        x={22}
        y={PAD_T + 2 * CELL}
        textAnchor="middle"
        fontSize={f(12, 24)}
        fill="var(--muted)"
        transform={`rotate(-90 22 ${PAD_T + 2 * CELL})`}
      >
        small jug (holds 3)
      </text>
      {scenario.maxBig > 5 && (
        <rect
          x={PAD_L + 6 * CELL + 6}
          y={PAD_T + 4}
          width={CELL - 12}
          height={4 * CELL - 8}
          rx="10"
          fill="var(--violation-soft)"
        />
      )}

      {/* Every explored transition, faint */}
      <g fill="none" stroke="var(--faint-edge)" strokeWidth="1" strokeOpacity="0.55">
        {scenario.edges.map((e: GEdge) => {
          const a = reach.get(e.from);
          const b = reach.get(e.to);
          if (!a || !b) return null;
          return <path key={`${e.from}>${e.to}`} d={curve(pos(a.big, a.small), pos(b.big, b.small), r).d} />;
        })}
      </g>

      {/* Unreached grid points */}
      {Array.from({ length: cols * 4 }, (_, i) => {
        const b = i % cols;
        const s = Math.floor(i / cols);
        if (reach.has(`${b},${s}`)) return null;
        const p = pos(b, s);
        // biome-ignore lint/suspicious/noArrayIndexKey: the index is a fixed grid position
        return <circle key={`u${i}`} cx={p.x} cy={p.y} r="3" fill="var(--rule-strong)" />;
      })}

      {/* Trace path */}
      {trace.steps.slice(1).map((st, i) => {
        const a = trace.steps[i].state;
        const b = st.state;
        const k = i + 1;
        const { d, mid } = curve(pos(a.big, a.small), pos(b.big, b.small), r);
        const isActive = k === active;
        const done = k <= active;
        const bad = b.big > 5 || b.small > 3;
        const color = bad && done ? 'var(--violation)' : 'var(--ink)';
        return (
          <g key={`p${k}`} opacity={done ? 1 : 0.35}>
            {isActive && <path d={d} fill="none" stroke="var(--mark)" strokeWidth="12" strokeLinecap="round" />}
            <path
              d={d}
              fill="none"
              stroke={color}
              strokeWidth={isActive ? 2.5 : 1.75}
              strokeDasharray={done ? undefined : '5 5'}
              markerEnd={`url(#arrow-${bad && done ? 'violation' : 'ink'})`}
            />
            <circle cx={mid.x} cy={mid.y} r={f(9, 20)} fill="var(--surface)" stroke={color} strokeWidth="1.25" />
            <text
              x={mid.x}
              y={mid.y + f(11, 22) * 0.36}
              textAnchor="middle"
              fontSize={f(11, 22)}
              fontWeight="600"
              className="t-mono t-num"
              fill={color}
            >
              {k}
            </text>
          </g>
        );
      })}

      {/* States */}
      {scenario.nodes.map((n) => {
        const p = pos(n.big, n.small);
        const bad = n.big > 5;
        const isCurrent = n.id === current;
        const onPath = upTo.has(n.id);
        const isGoal = goal && n.big === 4;
        const isSel = selected === n.id;
        const stroke = bad ? 'var(--violation)' : onPath ? 'var(--ink)' : 'var(--rule-strong)';
        const fill = isCurrent
          ? bad
            ? 'var(--violation)'
            : 'var(--ink)'
          : bad
            ? 'var(--violation-soft)'
            : 'var(--surface)';
        const text = isCurrent ? 'var(--on-ink)' : bad ? 'var(--violation)' : onPath ? 'var(--ink)' : 'var(--ink-2)';
        const name = `big ${n.big}, small ${n.small}${n.initial ? ', initial state' : ''}${bad ? ', violates within_capacity' : ''}`;
        const body = (
          <>
            {isGoal && (
              <circle
                cx={p.x}
                cy={p.y}
                r={r + 6}
                fill="none"
                stroke="var(--ink-2)"
                strokeWidth="1"
                strokeDasharray="3 3"
              />
            )}
            {isSel && <circle cx={p.x} cy={p.y} r={r + 9} fill="none" stroke="var(--ink)" strokeWidth="2" />}
            {n.initial && <circle cx={p.x} cy={p.y} r={r + 4} fill="none" stroke={stroke} strokeWidth="1" />}
            <circle cx={p.x} cy={p.y} r={r} fill={fill} stroke={stroke} strokeWidth={onPath || bad ? 1.75 : 1.25} />
            <text
              x={p.x}
              y={p.y + f(13, 34) * 0.36}
              textAnchor="middle"
              fontSize={f(13, 34)}
              fontWeight="600"
              className="t-mono t-num"
              fill={text}
            >
              {n.big},{n.small}
            </text>
          </>
        );
        if (!onSelectState)
          return (
            <g key={n.id}>
              <title>{name}</title>
              {body}
            </g>
          );
        return (
          // biome-ignore lint/a11y/useSemanticElements: SVG has no button element
          <g
            key={n.id}
            role="button"
            tabIndex={0}
            aria-label={`Show a path to ${name}`}
            aria-pressed={isSel}
            className="cursor-pointer outline-none [&:focus-visible>circle.hit]:stroke-(--focus)"
            onClick={() => onSelectState(n.id)}
            onKeyDown={(e) => {
              if (e.key === 'Enter' || e.key === ' ') {
                e.preventDefault();
                onSelectState(n.id);
              }
            }}
          >
            <circle className="hit" cx={p.x} cy={p.y} r={48} fill="transparent" strokeWidth="2" />
            {body}
          </g>
        );
      })}
    </svg>
  );
}

/* ---------- Verdicts and trace ---------- */

export function VerdictTag({ verdict, children }: { verdict: Verdict; children?: ReactNode }) {
  const map = {
    holds: { Icon: Check, text: 'holds', cls: 'text-(--holds) bg-(--holds-soft)' },
    violated: { Icon: OctagonAlert, text: 'violated', cls: 'text-(--violation) bg-(--violation-soft)' },
    reached: { Icon: Target, text: 'reached', cls: 'text-(--ink) bg-(--sunk)' },
  }[verdict];
  return (
    <span
      className={`inline-flex items-center gap-1.5 rounded-md px-2 py-0.5 text-[13px] font-medium whitespace-nowrap ${map.cls}`}
    >
      <map.Icon aria-hidden size={14} strokeWidth={2.25} />
      {children ?? map.text}
    </span>
  );
}

export function traceTitle(trace: Trace, scenario: Scenario) {
  const n = trace.steps.length - 1;
  if (trace.kind === 'witness') return { verdict: 'reached' as const, text: `four_gallons reached in ${n} steps` };
  if (trace.kind === 'counterexample')
    return { verdict: 'violated' as const, text: `within_capacity violated at step ${n}` };
  const [b, s] = trace.property.split(',');
  void scenario;
  return { verdict: null, text: `Shortest path to big ${b}, small ${s}: ${n} steps` };
}

function changeText(st: Step) {
  return st.changes.map((c) => (c.before == null ? `${c.path} = ${c.after}` : `${c.path} ${c.before} → ${c.after}`));
}

export function TraceList({
  trace,
  active,
  onStep,
  dense = false,
}: {
  trace: Trace;
  active: number;
  onStep: (i: number) => void;
  dense?: boolean;
}) {
  return (
    <ol className="flex flex-col">
      {trace.steps.map((st, i) => {
        const bad = st.state.big > 5;
        return (
          <li key={st.index}>
            <button
              type="button"
              className={`t-row grid w-full grid-cols-[2ch_1fr] gap-x-3 rounded-md px-2 text-left ${dense ? 'py-1.5' : 'py-2'} min-h-11`}
              aria-current={i === active ? 'step' : undefined}
              onClick={() => onStep(i)}
            >
              <span className="t-mono t-num text-[13px] text-(--muted) pt-px">{i}</span>
              <span className="flex min-w-0 flex-col gap-0.5">
                <span className="flex items-baseline justify-between gap-2">
                  <span className="t-mono truncate text-[13px] font-semibold">{st.action}</span>
                  {st.line != null && <span className="t-mono t-num text-[12px] text-(--muted)">:{st.line}</span>}
                </span>
                <span className={`t-mono t-num text-[12px] ${bad ? 'text-(--violation)' : 'text-(--ink-2)'}`}>
                  {changeText(st).join('   ')}
                  {bad && (
                    <span className="ml-2 inline-flex items-center gap-1 align-[-2px]">
                      <OctagonAlert aria-hidden size={12} /> big &gt; 5
                    </span>
                  )}
                </span>
              </span>
            </button>
          </li>
        );
      })}
    </ol>
  );
}

/* ---------- Chrome around the hero ---------- */

export function ModelToggle({ hero, className = '' }: { hero: Hero; className?: string }) {
  return (
    // biome-ignore lint/a11y/useSemanticElements: a segmented control; a fieldset would bring its own border and legend
    <div className={`t-tabs ${className}`} role="group" aria-label="Model">
      <button type="button" aria-pressed={hero.scenario.id === 'correct'} onClick={() => hero.setScenario('correct')}>
        As written
      </button>
      <button type="button" aria-pressed={hero.scenario.id === 'fault'} onClick={() => hero.setScenario('fault')}>
        With a bug
      </button>
    </div>
  );
}

/** Opens or closes one collapsed pane of a demo on narrow screens. The pane stays mounted while closed (hidden with
    CSS), so its scroll position and selection survive. */
export function PaneToggle({
  open,
  controls,
  onToggle,
  children,
}: {
  open: boolean;
  controls: string;
  onToggle: () => void;
  children: ReactNode;
}) {
  return (
    <button
      type="button"
      aria-expanded={open}
      aria-controls={controls}
      onClick={onToggle}
      className="t-icon-btn flex min-h-11 items-center gap-1.5 rounded-lg px-3 text-[13px] font-medium text-(--ink-2)"
    >
      {children}
      <ChevronDown
        aria-hidden
        size={14}
        className={`text-(--muted) transition-transform duration-150 ease-out motion-reduce:transition-none ${open ? 'rotate-180' : ''}`}
      />
    </button>
  );
}

export function InstallCommand({
  className = '',
  text = INSTALL,
  label = 'install command',
}: {
  className?: string;
  text?: string;
  label?: string;
}) {
  const [status, setStatus] = useState<'idle' | 'copied' | 'selected'>('idle');
  const command = useRef<HTMLSpanElement>(null);
  useEffect(() => {
    if (status === 'idle') return;
    const t = setTimeout(() => setStatus('idle'), 1500);
    return () => clearTimeout(t);
  }, [status]);
  return (
    <div className={`flex min-h-11 items-center gap-1 rounded-lg border border-(--rule-strong) pl-3 ${className}`}>
      <code className="t-mono min-w-0 flex-1 py-2 text-[13px] leading-[1.45] whitespace-pre-wrap [overflow-wrap:anywhere]">
        <span className="text-(--muted) select-none">$ </span>
        <span ref={command}>{text}</span>
      </code>
      <button
        type="button"
        className="t-icon-btn grid size-11 shrink-0 place-items-center rounded-lg text-(--muted)"
        aria-label={status === 'copied' ? 'Copied' : `Copy ${label}`}
        onClick={() => {
          const selectByHand = () => {
            const range = document.createRange();
            if (command.current) range.selectNodeContents(command.current);
            getSelection()?.removeAllRanges();
            getSelection()?.addRange(range);
            setStatus('selected');
          };
          if (!navigator.clipboard) return selectByHand();
          navigator.clipboard.writeText(text).then(() => setStatus('copied'), selectByHand);
        }}
      >
        {status === 'copied' ? <Check aria-hidden size={16} /> : <Copy aria-hidden size={16} />}
      </button>
      <span className="sr-only" aria-live="polite">
        {status === 'copied' ? `${label} copied` : status === 'selected' ? 'Command selected. Copy it manually.' : ''}
      </span>
    </div>
  );
}

export function TutorialLink() {
  return (
    <Link href="/docs/learn/tutorial" className="t-btn t-btn-primary">
      Read the tutorial
    </Link>
  );
}

export function CountLine({ scenario }: { scenario: Scenario }) {
  return (
    <span className="t-mono t-num text-[12px] text-(--muted)">
      {scenario.states} states, {scenario.transitions} transitions
    </span>
  );
}
