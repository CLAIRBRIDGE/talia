'use client';

import { RotateCcw } from 'lucide-react';
import { AnimatePresence, motion, useReducedMotion } from 'motion/react';
import { useEffect, useState } from 'react';

/* "Why model a system at all" (docs/learn/why-talia.mdx): two buyers, one ticket left. Each buyer takes two steps:
   check that a ticket is left, then buy (a buyer whose check saw no ticket is refused). Two steps each give 6 orders.
   The two orders a tester tries (all of A, then all of B, and the reverse) sell once; the 4 orders where both check
   before either buys sell the last ticket twice.
   The tree is drawn by hand from that rule: a picture of the idea for a general reader, not checker output.

   Renders the completed final frame immediately on load so readers never see an empty box; the Replay button runs the
   step-by-step build (about 6 s). With reduced motion, the Replay button is hidden. Phones get the same tree turned
   top-to-bottom. */

const LEAVES: readonly string[] = ['aabb', 'abab', 'abba', 'baab', 'baba', 'bbaa'];
const TESTS = ['aabb', 'bbaa'];
const BAD_RUN = 'abab';

const prefixes = Array.from(new Set(LEAVES.flatMap((l) => [1, 2, 3, 4].map((n) => l.slice(0, n)))));
const isBad = (leaf: string) => leaf[0] !== leaf[1];

/** The step that leads to the node `p`: which buyer, and whether it is their first step (check) or second (buy). */
function stepLabel(p: string) {
  const who = p[p.length - 1];
  const nth = p.split('').filter((c) => c === who).length;
  if (nth === 1) return `${who.toUpperCase()} checks`;
  // A buyer whose check came after the other buyer bought saw no ticket left, so this step refuses them.
  const other = who === 'a' ? 'b' : 'a';
  const otherBought = p.lastIndexOf(other) > p.indexOf(other) && p.indexOf(other) >= 0;
  const otherBuyAt = otherBought ? p.lastIndexOf(other) : -1;
  return otherBuyAt >= 0 && otherBuyAt < p.indexOf(who)
    ? `${who.toUpperCase()}: sold out`
    : `${who.toUpperCase()} buys`;
}

/** Leaf rows under a prefix, averaged: the node sits in the middle of its leaves. */
function cross(p: string) {
  const rows = LEAVES.map((l, i) => (l.startsWith(p) ? i : -1)).filter((i) => i >= 0);
  return rows.reduce((a, b) => a + b, 0) / rows.length;
}

type Layout = {
  width: number;
  height: number;
  at: (p: string) => { x: number; y: number };
  edge: (a: { x: number; y: number }, b: { x: number; y: number }) => string;
  label: (
    pt: { x: number; y: number },
    p: string,
  ) => { x: number; y: number; anchor: 'middle' | 'start' | 'end'; pill: boolean };
  result: (pt: { x: number; y: number }) => { x: number; y: number; anchor: 'middle' | 'start' };
};

const WIDE: Layout = {
  width: 680,
  height: 322,
  at: (p) => ({ x: 56 + p.length * 112, y: 36 + cross(p) * 50 }),
  edge: (a, b) => `M${a.x} ${a.y} C${a.x + 56} ${a.y} ${b.x - 56} ${b.y} ${b.x} ${b.y}`,
  label: (pt) => ({ x: pt.x, y: pt.y - 11, anchor: 'middle', pill: false }),
  result: (pt) => ({ x: pt.x + 16, y: pt.y + 4, anchor: 'start' }),
};

const TALL: Layout = {
  width: 340,
  height: 332,
  at: (p) => ({ x: 30 + cross(p) * 56, y: 32 + p.length * 58 }),
  edge: (a, b) => `M${a.x} ${a.y} C${a.x} ${a.y + 29} ${b.x} ${b.y - 29} ${b.x} ${b.y}`,
  label: (pt, p) => {
    if (p === 'a') return { x: pt.x - 10, y: pt.y - 8, anchor: 'end', pill: false };
    if (p === 'b') return { x: pt.x + 10, y: pt.y - 8, anchor: 'start', pill: false };
    return { x: pt.x, y: pt.y - 17, anchor: 'middle', pill: true };
  },
  result: (pt) => ({ x: pt.x, y: pt.y + 22, anchor: 'middle' }),
};

/* When each part appears, in ms from the start. Your two tests first, both at the same time;
   then every other order; then the results; then the run that breaks the rule. */
function edgeAt(p: string) {
  if (TESTS.some((t) => t.startsWith(p))) return 500 + (p.length - 1) * 280;
  return 2400 + (p.length - 1) * 260 + cross(p) * 25;
}
const resultAt = (leaf: string) => (TESTS.includes(leaf) ? edgeAt(leaf) + 350 : 3800 + LEAVES.indexOf(leaf) * 110);
const CAPTIONS = [
  { at: 0, text: 'Your tests try the orders you thought of.' },
  { at: 2200, text: 'The checker tries every order.' },
  { at: 4500, text: 'Four of the six orders sell the last ticket twice.' },
];
const RUN_STEPS = [
  'A checks and sees 1 ticket left.',
  'B checks and sees 1 ticket left.',
  'A buys the ticket.',
  'B buys the same ticket.',
];
const HIGHLIGHT_AT = 4900;
const RUN_AT = 5300;
const END = RUN_AT + 400;

const EASE = [0.32, 0.72, 0, 1] as const;

export function WhyModelFigure() {
  const reduced = useReducedMotion();
  // 0 = completed final frame immediately on load; > 0 = Replay animation run.
  const [take, setTake] = useState(0);
  const [caption, setCaption] = useState(CAPTIONS.length - 1);
  const [done, setDone] = useState(true);
  const [tall, setTall] = useState(false);

  useEffect(() => {
    const mq = window.matchMedia('(max-width: 639px)');
    const update = () => setTall(mq.matches);
    update();
    mq.addEventListener('change', update);
    return () => mq.removeEventListener('change', update);
  }, []);

  // Read the motion setting only after mount so SSR and initial client render match.
  const [noMotion, setNoMotion] = useState(false);
  useEffect(() => setNoMotion(reduced === true), [reduced]);

  const still = noMotion || take === 0;
  const playing = !still;

  // The caption and the replay button follow the same clock as the drawing. `take` restarts both.
  // biome-ignore lint/correctness/useExhaustiveDependencies: take re-runs the clock on purpose.
  useEffect(() => {
    if (!playing) {
      setCaption(CAPTIONS.length - 1);
      setDone(true);
      return;
    }
    setCaption(0);
    setDone(false);
    const timers = [
      ...CAPTIONS.slice(1).map((c, i) => setTimeout(() => setCaption(i + 1), c.at)),
      setTimeout(() => setDone(true), END),
    ];
    return () => timers.forEach(clearTimeout);
  }, [playing, take]);

  const layout = tall ? TALL : WIDE;
  const root = layout.at('');
  const captionIndex = still ? CAPTIONS.length - 1 : caption;
  const showRun = still || done;

  /** Motion props for a part that appears at `at` ms during a Replay run. */
  const appear = (at: number, from: Record<string, number>, to: Record<string, number>, duration = 0.3) => ({
    initial: still ? false : from,
    animate: to,
    transition: { delay: still ? 0 : at / 1000, duration: still ? 0 : duration, ease: EASE },
  });

  return (
    <figure className="t-why-model not-prose relative my-8">
      <div className="flex min-h-[2rem] items-start justify-between gap-4 sm:min-h-6 sm:items-center">
        <div aria-live="polite" className="relative flex-1 text-[14.5px] leading-snug text-(--ink-2)">
          <AnimatePresence mode="wait" initial={false}>
            <motion.p
              key={captionIndex}
              initial={still ? false : { opacity: 0, y: 4 }}
              animate={{ opacity: 1, y: 0 }}
              exit={{ opacity: 0, y: -4 }}
              transition={{ duration: still ? 0 : 0.2, ease: EASE }}
            >
              {CAPTIONS[captionIndex].text}
            </motion.p>
          </AnimatePresence>
        </div>
        {!noMotion && (
          <button
            type="button"
            onClick={() => setTake((t) => t + 1)}
            disabled={!done}
            aria-label="Replay the animation"
            className="t-why-model-replay inline-flex shrink-0 cursor-pointer items-center gap-1.5 text-[13px] text-(--muted) transition-opacity duration-150 disabled:pointer-events-none disabled:opacity-0"
          >
            <RotateCcw size={14} strokeWidth={1.75} aria-hidden />
            Replay
          </button>
        )}
      </div>

      <div className="mt-3 flex flex-col gap-4">
        <svg
          key={`${take}-${tall}`}
          viewBox={`0 0 ${layout.width} ${layout.height}`}
          className="w-full"
          role="img"
          aria-label="A tree of the six orders in which two buyers can check and buy the last ticket. The two orders a test tries sell it once. The four orders where both buyers check before either buys sell it twice."
        >
          {/* The run that breaks the rule, under the lines: a highlighter stroke along its path. */}
          {[...BAD_RUN].map((_, i) => {
            const p = BAD_RUN.slice(0, i + 1);
            const a = layout.at(BAD_RUN.slice(0, i));
            const b = layout.at(p);
            return (
              <motion.path
                key={`mark-${p}`}
                d={layout.edge(a, b)}
                fill="none"
                stroke="var(--mark)"
                strokeWidth={10}
                strokeLinecap="round"
                {...appear(HIGHLIGHT_AT + i * 90, { pathLength: 0, opacity: 0 }, { pathLength: 1, opacity: 1 }, 0.25)}
              />
            );
          })}

          {prefixes.map((p) => {
            const a = layout.at(p.slice(0, -1));
            const b = layout.at(p);
            const test = TESTS.some((t) => t.startsWith(p));
            return (
              <motion.path
                key={`edge-${p}`}
                d={layout.edge(a, b)}
                fill="none"
                stroke={test ? 'var(--ink)' : 'var(--muted)'}
                strokeWidth={test ? 1.5 : 1.25}
                {...appear(edgeAt(p), { pathLength: 0, opacity: 0 }, { pathLength: 1, opacity: 1 })}
              />
            );
          })}

          {/* Start: one ticket left. */}
          <circle cx={root.x} cy={root.y} r={4} fill="var(--ink)" />
          <text
            x={root.x}
            y={root.y - 12}
            textAnchor="middle"
            className="t-why-model-label"
            fill="var(--ink)"
            fontWeight={500}
          >
            1 ticket left
          </text>

          {prefixes.map((p) => {
            const pt = layout.at(p);
            const lb = layout.label(pt, p);
            const onRun = BAD_RUN.startsWith(p);
            const text = stepLabel(p);
            // Solid paper pill on vertical phone edges so lines break cleanly behind the whole phrase, spaces included.
            const pillW = text.length * 5.6 + 8;
            return (
              <motion.g key={`node-${p}`} {...appear(edgeAt(p) + 180, { opacity: 0 }, { opacity: 1 }, 0.2)}>
                <circle cx={pt.x} cy={pt.y} r={3} fill="var(--paper)" stroke="var(--ink)" strokeWidth={1.25} />
                {lb.pill && (
                  <rect x={lb.x - pillW / 2} y={lb.y - 9.5} width={pillW} height={13} rx={3} fill="var(--paper)" />
                )}
                <text
                  x={lb.x}
                  y={lb.y}
                  textAnchor={lb.anchor}
                  className="t-why-model-label"
                  fill={onRun ? 'var(--ink)' : 'var(--muted)'}
                >
                  {text}
                </text>
              </motion.g>
            );
          })}

          {LEAVES.map((leaf) => {
            const r = layout.result(layout.at(leaf));
            const bad = isBad(leaf);
            return (
              <motion.text
                key={`result-${leaf}`}
                x={r.x}
                y={r.y}
                textAnchor={r.anchor}
                className="t-why-model-label"
                fill={bad ? 'var(--violation)' : 'var(--holds)'}
                fontWeight={500}
                {...appear(resultAt(leaf), { opacity: 0 }, { opacity: 1 }, 0.2)}
              >
                {tall ? (bad ? '✗ twice' : '✓ once') : bad ? '✗ sold twice' : '✓ sold once'}
              </motion.text>
            );
          })}
        </svg>

        <motion.div
          className="text-[13.5px] leading-6 text-(--ink-2)"
          initial={still ? false : { opacity: 0, y: 6 }}
          animate={showRun ? { opacity: 1, y: 0 } : { opacity: 0, y: 6 }}
          transition={{ duration: still ? 0 : 0.25, ease: EASE }}
          aria-hidden={!showRun}
        >
          <p className="t-why-model-run-title font-medium text-(--ink)">The highlighted order</p>
          <ol className="mt-1.5 grid grid-cols-1 gap-x-6 gap-y-1 sm:grid-cols-2">
            {RUN_STEPS.map((step, i) => (
              <li key={step} className="flex gap-2.5">
                <span className="w-3 shrink-0 font-mono text-[12px] text-(--muted) tabular-nums">{i + 1}</span>
                <span>{step}</span>
              </li>
            ))}
          </ol>
        </motion.div>
      </div>
    </figure>
  );
}
