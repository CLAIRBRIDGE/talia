'use client';

import { useId, useState } from 'react';

/* The grid of components/docs/ticket-states.tsx, which builds its data from the recorded check of a ticket model:
   buyer 1's stage on the rows and buyer 2's on the columns, so a step of buyer 1 moves down or up and a step of
   buyer 2 moves across. Refused sits next to Browsing, so every step goes to a neighbouring cell. The corner where
   both buyers hold the ticket is drawn in every model: in the race it is a state, and in the fixes it stays empty. */

export type Stage = 'Refused' | 'Browsing' | 'Checked' | 'Bought';
export type State = readonly [Stage, Stage];
export type TraceStep = { action: string; changes: string[]; state: State };
export type TicketData = {
  stages: Stage[];
  states: number;
  counts: string;
  verdict: { good: boolean; text: string };
  edges: [State, State][];
  trace: TraceStep[];
};

const BOTH_BOUGHT: State = ['Bought', 'Bought'];

const CELL = 66;
const LEFT = 86;
const TOP = 56;
const R = 9;

const same = (a: State, b: State) => a[0] === b[0] && a[1] === b[1];

export function TicketGrid({ stages, states, counts, verdict, edges, trace }: TicketData) {
  const [active, setActive] = useState(trace.length - 1);
  const descId = useId();
  const shown = trace.slice(0, active + 1);

  const at = (s: State) => ({
    x: LEFT + stages.indexOf(s[1]) * CELL + CELL / 2,
    y: TOP + stages.indexOf(s[0]) * CELL + CELL / 2,
  });
  const reachable = (s: State) => same(s, ['Browsing', 'Browsing']) || edges.some(([, to]) => same(to, s));
  const reachablePairs: State[] = [];
  for (const a of stages) {
    for (const b of stages) {
      const s: State = [a, b];
      if (reachable(s)) reachablePairs.push(s);
    }
  }
  const onPath = (a: State, b: State) =>
    shown.some((st, i) => i > 0 && same(shown[i - 1].state, a) && same(st.state, b));
  const W = LEFT + stages.length * CELL + 12;
  const H = TOP + stages.length * CELL + 8;
  const start = at(['Browsing', 'Browsing']);
  const selected = trace[active] ?? null;

  return (
    <div className="@container">
      <div className="flex flex-wrap items-center justify-between gap-x-3 gap-y-1 border-b border-(--rule) px-3 py-2 text-[13px] text-(--muted)">
        <span>Every reachable state</span>
        <span>{counts}</span>
      </div>
      <div
        className={`grid grid-cols-[minmax(0,1fr)] ${trace.length > 0 ? '@[620px]:grid-cols-[minmax(0,1.1fr)_minmax(0,1fr)]' : ''}`}
      >
        <div className="self-center px-2 py-3">
          <svg
            viewBox={`0 0 ${W} ${H}`}
            className="mx-auto block h-auto w-full"
            style={{ maxWidth: W }}
            role="img"
            aria-describedby={descId}
            aria-label={`Grid of the ${states} reachable states, with buyer 1 on the rows and buyer 2 on the columns. The state where both buyers bought the ticket is ${reachable(BOTH_BOUGHT) ? 'reachable' : 'empty'}.`}
          >
            <text
              x={LEFT + (stages.length * CELL) / 2}
              y={15}
              textAnchor="middle"
              className="fill-(--muted) text-[13px]"
            >
              Buyer 2
            </text>
            <text x={0} y={TOP - 12} className="fill-(--muted) text-[13px]">
              Buyer 1
            </text>
            {stages.map((s, i) => (
              <g key={s} className="t-mono fill-(--ink-2) text-[14px]">
                <text x={LEFT + i * CELL + CELL / 2} y={TOP - 12} textAnchor="middle">
                  {s}
                </text>
                <text x={0} y={TOP + i * CELL + CELL / 2 + 5}>
                  {s}
                </text>
              </g>
            ))}

            {stages.flatMap((a) =>
              stages.map((b) => {
                const s: State = [a, b];
                const p = at(s);
                return reachable(s) || same(s, BOTH_BOUGHT) ? null : (
                  <circle key={`${a}-${b}`} cx={p.x} cy={p.y} r={1.5} className="fill-(--rule-strong)" />
                );
              }),
            )}

            <circle cx={start.x - 24} cy={start.y - 24} r={3} className="fill-(--ink)" />
            <Arrow from={{ x: start.x - 24, y: start.y - 24 }} to={start} lit />

            {edges.map(([a, b]) => (
              <Arrow key={`${a}-${b}`} from={at(a)} to={at(b)} lit={onPath(a, b)} />
            ))}

            {stages.flatMap((a) =>
              stages.map((b) => {
                const s: State = [a, b];
                if (!reachable(s)) return null;
                const p = at(s);
                const bad = same(s, BOTH_BOUGHT);
                const passed = shown.some((st) => same(st.state, s));
                return (
                  <g key={`${a}-${b}`}>
                    <title>{`Buyer 1 ${a}, buyer 2 ${b}`}</title>
                    <circle
                      cx={p.x}
                      cy={p.y}
                      r={R}
                      className={
                        bad
                          ? passed
                            ? 'fill-(--violation) stroke-(--violation)'
                            : 'fill-(--surface) stroke-(--violation)'
                          : passed
                            ? 'fill-(--ink) stroke-(--ink)'
                            : 'fill-(--surface) stroke-(--ink-2)'
                      }
                      strokeWidth={1.5}
                    />
                    {bad && (
                      <path
                        d={`M${p.x - 4},${p.y - 4}L${p.x + 4},${p.y + 4}M${p.x + 4},${p.y - 4}L${p.x - 4},${p.y + 4}`}
                        strokeWidth={1.75}
                        strokeLinecap="round"
                        className={passed ? 'stroke-(--surface)' : 'stroke-(--violation)'}
                      />
                    )}
                  </g>
                );
              }),
            )}

            {!reachable(BOTH_BOUGHT) && (
              <circle
                cx={at(BOTH_BOUGHT).x}
                cy={at(BOTH_BOUGHT).y}
                r={R}
                strokeDasharray="2 3"
                strokeWidth={1.25}
                className="fill-none stroke-(--muted)"
              />
            )}
          </svg>
          <div id={descId} className="sr-only">
            Reachable (Buyer 1, Buyer 2) pairs:{' '}
            {reachablePairs
              .map(([a, b]) => {
                const flags: string[] = [];
                if (same([a, b], ['Browsing', 'Browsing'])) flags.push('initial');
                if (same([a, b], BOTH_BOUGHT)) flags.push('violation');
                return `(${a}, ${b})${flags.length ? ` [${flags.join(', ')}]` : ''}`;
              })
              .join(', ')}
            . {!reachable(BOTH_BOUGHT) ? 'The violation state (Bought, Bought) is unreachable.' : ''}
          </div>
          {selected && (
            <p aria-live="polite" className="sr-only">
              Selected step {active} of {trace.length - 1}: {selected.action}. State: Buyer 1 {selected.state[0]}, Buyer
              2 {selected.state[1]}.{!verdict.good && active === trace.length - 1 ? ' Invariant violated.' : ''}
            </p>
          )}
        </div>

        <div
          className={`flex min-w-0 flex-col ${trace.length > 0 ? 'border-t border-(--rule) @[620px]:border-t-0 @[620px]:border-l' : 'order-first'}`}
        >
          <p
            className={`t-mono border-b border-(--rule) px-3 py-2.5 text-[13px] leading-snug ${verdict.good ? 'text-(--holds)' : 'text-(--violation)'}`}
          >
            {verdict.good ? '✓' : '✗'} {verdict.text}
          </p>
          {trace.length > 0 && (
            <ol className="flex flex-col p-1">
              {trace.map((st, i) => (
                <li key={st.action}>
                  <button
                    type="button"
                    className="t-row grid min-h-11 w-full grid-cols-[2ch_1fr] gap-x-2 rounded-md px-2 py-1.5 text-left"
                    aria-current={i === active ? 'step' : undefined}
                    data-violation={i === trace.length - 1 || undefined}
                    onClick={() => setActive(i)}
                  >
                    <span className="t-mono t-num pt-px text-[13px] leading-snug text-(--muted)">{i}</span>
                    <span className="flex min-w-0 flex-col gap-0.5">
                      <span className="t-mono text-[13px] leading-snug font-semibold">
                        {st.action}
                        {/* The step that breaks the invariant carries the verdict's own mark: colour alone does not
                            say it. */}
                        {!verdict.good && i === trace.length - 1 && (
                          <span className="text-(--violation)">
                            {' '}
                            <span aria-hidden>✗</span>
                            <span className="sr-only">violation</span>
                          </span>
                        )}
                      </span>
                      {st.changes.map((c) => (
                        <span
                          key={c}
                          className={`t-mono t-num text-[12px] leading-snug ${i === trace.length - 1 ? 'text-(--violation)' : 'text-(--ink-2)'}`}
                        >
                          {c}
                        </span>
                      ))}
                    </span>
                  </button>
                </li>
              ))}
            </ol>
          )}
        </div>
      </div>
    </div>
  );
}

function Arrow({ from, to, lit }: { from: { x: number; y: number }; to: { x: number; y: number }; lit: boolean }) {
  const a = Math.atan2(to.y - from.y, to.x - from.x);
  const ux = Math.cos(a);
  const uy = Math.sin(a);
  const x1 = from.x + ux * (R + 2);
  const y1 = from.y + uy * (R + 2);
  const tip = { x: to.x - ux * (R + 2), y: to.y - uy * (R + 2) };
  const size = lit ? 7 : 6;
  const base = { x: tip.x - ux * size, y: tip.y - uy * size };
  const wing = size * 0.55;
  return (
    <g className={lit ? 'fill-(--ink) stroke-(--ink)' : 'fill-(--muted) stroke-(--muted)'}>
      <line x1={x1} y1={y1} x2={base.x} y2={base.y} strokeWidth={lit ? 2 : 1} />
      <polygon
        points={`${tip.x},${tip.y} ${base.x - uy * wing},${base.y + ux * wing} ${base.x + uy * wing},${base.y - ux * wing}`}
        stroke="none"
      />
    </g>
  );
}
