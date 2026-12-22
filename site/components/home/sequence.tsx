import type { ReactNode } from 'react';
import type { HandshakeChart } from '@/lib/home-handshake';

/* One run of a model as a chart of messages between lanes, drawn along the page: time goes from left to right. The
   lanes, the states and the messages are the workbench's derivation (lib/home-handshake.ts); this file only draws
   them. The workbench draws its chart from top to bottom; this one is turned for a wide page. It does not draw the
   notes of a step (a change that is neither a state of a lane nor a message), and it draws no arrow for a message
   that nobody receives before the run ends. */

const W = 1340;
const LEFT = 86; // the first column
const TOP = 96; // the first lane
const LANE = 132; // between two lanes
const PILL_H = 34;
const CHAR = 8.4; // JetBrains Mono at 14px

export function SequenceChart({ chart: { sequence, labels } }: { chart: HandshakeChart }) {
  const { lanes, rows, messages } = sequence;
  const laneY = (lane: number) => TOP + lane * LANE;
  const step = (W - LEFT - 70) / (labels.length - 1);
  const colX = (i: number) => LEFT + i * step;
  const pills = [
    ...lanes.map((lane, i) => ({ col: 0, lane: i, text: lane.first })),
    ...rows.flatMap((r) => r.states.map((s) => ({ col: r.row, lane: s.lane, text: s.value }))),
  ];
  // The drawing ends at its ink, so the page sets the space around it as for the other figures.
  const INK_TOP = 10;
  const H = TOP + (lanes.length - 1) * LANE + PILL_H / 2 + 2;
  const arrows: ReactNode[] = [];
  for (const m of messages) {
    if (m.toRow === null) continue;
    // Out of the sender a little after its step, along the middle between the two lanes, into the receiver a little
    // before its step.
    const [y0, y1] = [laneY(m.from), laneY(m.to)];
    const down = Math.sign(y1 - y0);
    const [x0, x1] = [colX(m.fromRow) + 22, colX(m.toRow) - 22];
    const mid = (y0 + y1) / 2;
    const c = 8;
    const d = [
      `M${x0},${y0 + down * (PILL_H / 2 + 2)}`,
      `L${x0},${mid - down * c}`,
      `L${x0 + c},${mid}`,
      `L${x1 - c},${mid}`,
      `L${x1},${mid + down * c}`,
      `L${x1},${y1 - down * (PILL_H / 2 + 4)}`,
    ].join(' ');
    const w = m.label.length * CHAR + 14;
    arrows.push(
      <g key={`${m.fromRow}-${m.from}-${m.label}`}>
        <path
          d={d}
          fill="none"
          stroke="var(--ink)"
          strokeWidth={1.5}
          strokeLinejoin="round"
          markerEnd="url(#seq-arrow)"
        />
        <rect x={(x0 + x1) / 2 - w / 2} y={mid - 11} width={w} height={22} fill="var(--paper)" />
        <text x={(x0 + x1) / 2} y={mid + 5} textAnchor="middle" fontSize="14" className="t-mono" fill="var(--ink)">
          {m.label}
        </text>
      </g>,
    );
  }

  const exchange = messages
    .filter((m) => m.toRow !== null)
    .map((m) => `${lanes[m.from]?.id ?? m.from} sends ${m.label} to ${lanes[m.to]?.id ?? m.to}`)
    .join(', ');
  const summary = `TCP handshake in ${labels.length - 1} steps between ${lanes.map((l) => l.id).join(' and ')}${
    exchange ? `: ${exchange}` : ''
  }.`;

  return (
    // biome-ignore lint/a11y/useSemanticElements: scrollable sequence chart container, not a page section
    <div
      role="region"
      // biome-ignore lint/a11y/noNoninteractiveTabindex: keyboard-scrollable sequence chart on narrow viewports
      tabIndex={0}
      aria-label="TCP handshake sequence chart"
      className="overflow-x-auto outline-none focus-visible:outline-2 focus-visible:outline-(--focus)"
    >
      <svg
        viewBox={`0 ${INK_TOP} ${W} ${H - INK_TOP}`}
        className="block h-auto min-w-[760px] w-full select-none sm:min-w-0"
        role="img"
        aria-label={summary}
      >
        <defs>
          <marker id="seq-arrow" viewBox="0 0 10 10" refX="6" refY="5" markerWidth="7" markerHeight="7" orient="auto">
            <path d="M0,0 L10,5 L0,10 z" fill="var(--ink)" />
          </marker>
        </defs>
        {labels.map((label, i) => (
          // biome-ignore lint/suspicious/noArrayIndexKey: the steps of a fixed run
          <g key={i} className={label === 'syn_sent(A, B)' ? 'p-fourth' : undefined}>
            <text x={colX(i)} y={22} textAnchor="middle" fontSize="12" className="t-mono t-num" fill="var(--muted)">
              {i}
            </text>
            <text x={colX(i)} y={42} textAnchor="middle" fontSize="13" className="t-mono" fill="var(--ink-2)">
              {label}
            </text>
          </g>
        ))}
        {lanes.map((lane, i) => (
          <g key={`${lane.variable}-${lane.id}`}>
            <path d={`M${colX(0)},${laneY(i)} H${W - 24}`} stroke="var(--rule-strong)" strokeWidth={1.25} />
            <text x={8} y={laneY(i) + 6} fontSize="17" fontWeight={600} className="t-mono" fill="var(--ink)">
              {lane.id}
            </text>
          </g>
        ))}
        {arrows}
        {pills.map((p) => {
          const w = p.text.length * CHAR + 26;
          return (
            <g key={`${p.col}-${p.lane}`} className={p.lane === 0 && p.text === 'Established' ? 'p-fourth' : undefined}>
              <rect
                x={colX(p.col) - w / 2}
                y={laneY(p.lane) - PILL_H / 2}
                width={w}
                height={PILL_H}
                rx={7}
                fill="var(--surface)"
                stroke="var(--ink)"
                strokeWidth={1.5}
              />
              <text
                x={colX(p.col)}
                y={laneY(p.lane) + 5}
                textAnchor="middle"
                fontSize="14"
                fontWeight={600}
                className="t-mono"
                fill="var(--ink)"
              >
                {p.text}
              </text>
            </g>
          );
        })}
      </svg>
    </div>
  );
}
