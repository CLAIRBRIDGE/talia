import { actionLink, joinLinks, nodeLink, stepLink, varLink } from '../hover';
import { buildSequence, type Sequence } from '../sequence';
import {
  type AppState,
  currentIndex,
  currentJob,
  currentPath,
  type PathFields,
  type PathStep,
  pathFails,
  type StepFields,
  sequenceView,
  stepFails,
} from '../store';
import type { Value } from '../types';
import type { CanvasContent } from './Machines';

const LANE_W = 300;
const ROW = 46;
const NOTE = 14;
const TOP = 70;
const PILL_H = 22;
const STEP_X = 36;
/** The width of one character of the 11px and 12px monospace labels. */
const CHAR_11 = 6.7;
const CHAR_12 = 7.3;

const cache = new WeakMap<PathStep[], Sequence | null>();

/** The chart of the path on show, or null when the model has fewer than two lanes or nothing is on show. */
export function sequenceOf(s: PathFields & Pick<AppState, 'model'>): Sequence | null {
  const path = currentPath(s);
  if (!s.model || path.length < 2) return null;
  if (cache.has(path)) return cache.get(path) as Sequence | null;
  const initial = new Map<string, Value>();
  if (s.walk) {
    const first = s.walk.states.get(s.walk.history[0]?.id as string);
    for (const item of first?.values ?? []) initial.set(item.name, item.value);
  } else {
    for (const change of currentJob(s)?.trace?.steps[0]?.changes ?? [])
      initial.set(change.path, change.after);
  }
  const machines = s.model.machines.filter((machine) => !machine.trivial);
  const sequence = buildSequence(
    machines,
    initial,
    path
      .slice(1)
      .map((step) => ({ label: step.label, action: step.action, args: step.args, changes: step.changes })),
    s.model.actions,
    s.model.state,
  );
  cache.set(path, sequence);
  return sequence;
}

const pillWidth = (text: string) => Math.max(56, text.length * CHAR_12 + 18);

function Pill({
  x,
  y,
  text,
  first,
  hover,
}: {
  x: number;
  y: number;
  text: string;
  first?: boolean;
  hover?: string;
}) {
  const w = pillWidth(text);
  return (
    <g className={`sq-state${first ? ' first' : ''}`} data-links={hover}>
      <rect x={x - w / 2} y={y - PILL_H / 2} width={w} height={PILL_H} rx={6} />
      <text x={x} y={y + 4}>
        {text}
      </text>
    </g>
  );
}

/** The chart, when the person added it and the path on show has lanes. */
export function sequenceContent(s: StepFields & Pick<AppState, 'model' | 'views'>): CanvasContent {
  const id = sequenceView(s);
  const sequence = id ? sequenceOf(s) : null;
  if (!sequence) return { box: null };
  const { lanes, rows, messages } = sequence;
  const path = currentPath(s);
  const active = currentIndex(s, path);
  const end = s.walk ? null : currentJob(s)?.trace?.end;
  const deadlock = pathFails(s) && currentJob(s)?.actual === 'Deadlock';

  // The labels of the first lane, and of a step no lane takes, sit left of it: the margin makes room for the longest.
  const leftText = Math.max(
    0,
    ...rows
      .filter((row) => row.actor === null || row.actor === 0)
      .flatMap((row) => [row.label.length * CHAR_11, ...row.notes.map((note) => note.length * CHAR_11)]),
  );
  const left = Math.max(120, STEP_X + 24 + leftText + 50 - LANE_W / 2);
  const lastLane = lanes.length - 1;
  const rightText = Math.max(
    0,
    ...rows
      .filter((row) => row.actor === lastLane)
      .flatMap((row) => [row.label.length * CHAR_11, ...row.notes.map((note) => note.length * CHAR_11)]),
  );
  const width = left + lanes.length * LANE_W + Math.max(40, rightText + 60 - LANE_W / 2);
  const x = (lane: number) => left + lane * LANE_W + LANE_W / 2;

  // A row is taller for each note past the first, so notes never run into the next step.
  const tops: number[] = [TOP - ROW / 2];
  const heights = [ROW, ...rows.map((row) => ROW + Math.max(0, row.notes.length - 1) * NOTE)];
  for (let i = 1; i < heights.length; i++) tops.push((tops[i - 1] as number) + (heights[i - 1] as number));
  const y = (row: number) => (tops[row] as number) + ROW / 2;
  const endY = (tops[rows.length] as number) + (heights[rows.length] as number);

  // Messages still in a list at the end land below the last step, one under another for each lane.
  const flightTop = endY + (end ? 40 : 22);
  const waiting = new Map<number, number>();
  const arrivals = messages.map((message) => {
    if (message.toRow !== null) return y(message.toRow) - 6;
    const k = waiting.get(message.to) ?? 0;
    waiting.set(message.to, k + 1);
    return flightTop + k * 22;
  });
  const flights = Math.max(0, ...waiting.values());
  const bottom = flights ? flightTop + flights * 22 + 12 : endY;
  const height = bottom + (deadlock ? 40 : 12);

  const band = (row: number, label: string) => {
    const on = row === active;
    return (
      <g
        key={`row:${row}`}
        className={`sq-row${on ? ' on' : ''}${stepFails(s, row) ? ' bad' : ''}`}
        data-step={row}
        data-links={stepLink(row)}
        tabIndex={0}
        role="button"
        aria-current={on ? 'step' : undefined}
        aria-label={`Step ${row}: ${label}`}
      >
        <rect className="sq-band" x={0} y={tops[row]} width={width} height={heights[row]} rx={6} />
        <text className="sq-no" x={STEP_X} y={y(row) + 4}>
          {row}
        </text>
      </g>
    );
  };

  const body = (
    <g className="sequence">
      <defs>
        <marker
          id="sq-head"
          viewBox="0 0 10 10"
          refX={9}
          refY={5}
          markerWidth={8}
          markerHeight={8}
          orient="auto-start-reverse"
        >
          <path className="sq-head" d="M0,1 L10,5 L0,9 z" />
        </marker>
      </defs>
      {band(0, 'Initial state')}
      {rows.map((row) => band(row.row, row.label))}
      {lanes.map((lane, i) => (
        <g key={`lane:${lane.variable}:${lane.id}`} data-links={varLink(lane.variable)}>
          <text className="sq-lane" x={x(i)} y={22}>
            {lane.id}
          </text>
          {lane.keyed && (
            <text className="sq-sub" x={x(i)} y={40}>
              {`${lane.variable}[${lane.id}]`}
            </text>
          )}
          <line className="sq-line" x1={x(i)} x2={x(i)} y1={TOP - ROW / 2} y2={bottom} />
          <Pill x={x(i)} y={y(0)} text={lane.first} first hover={nodeLink(lane.variable, lane.first)} />
        </g>
      ))}
      {messages.map((message, i) => {
        const right = message.to >= message.from;
        const x1 = x(message.from) + (right ? 6 : -6);
        const y1 = y(message.fromRow) + 6;
        const x2 = x(message.to) + (right ? -6 : 6);
        const y2 = arrivals[i] as number;
        const angle = (Math.atan2(y2 - y1, x2 - x1) * 180) / Math.PI;
        const turn = Math.abs(angle) > 90 ? angle + 180 : angle;
        const t = message.toRow === null ? 0.3 : 0.5;
        const mx = x1 + (x2 - x1) * t;
        const my = y1 + (y2 - y1) * t - 6;
        return (
          <g key={`msg:${i}`}>
            <line
              className={`sq-msg${message.toRow === null ? ' flight' : ''}`}
              x1={x1}
              y1={y1}
              x2={x2}
              y2={y2}
              markerEnd="url(#sq-head)"
            />
            <text
              className="sq-label"
              x={mx}
              y={my}
              textAnchor="middle"
              transform={`rotate(${turn} ${mx} ${my})`}
            >
              {message.label}
            </text>
          </g>
        );
      })}
      {[...waiting].map(([lane, n]) => (
        <text
          key={`waiting:${lane}`}
          className="sq-sub"
          x={x(lane) + (lane === 0 ? -14 : 14)}
          y={flightTop + n * 22 + 4}
          textAnchor={lane === 0 ? 'end' : 'start'}
        >
          not received
        </text>
      ))}
      {rows.map((row) => {
        // A step that no lane takes is written in the margin after its number, beside no lane.
        const lane = row.actor ?? 0;
        const free = row.actor === null;
        const cx = free ? STEP_X + 24 : x(lane);
        const out = free ? 1 : lane === 0 ? -1 : 1;
        const anchor = out < 0 ? 'end' : 'start';
        const own = free ? undefined : row.states.find((item) => item.lane === lane);
        const edge = own ? pillWidth(own.value) / 2 + 8 : free ? 0 : 8;
        const cy = y(row.row);
        const pillLink = (lane: number, value: string) =>
          nodeLink((lanes[lane] as (typeof lanes)[number]).variable, value);
        const action = path[row.row]?.action;
        return (
          <g key={`step:${row.row}`} className="sq-step">
            {own && <Pill x={cx} y={cy} text={own.value} hover={pillLink(own.lane, own.value)} />}
            {!own && row.actor !== null && <circle className="sq-tick" cx={cx} cy={cy} r={3.5} />}
            {row.states
              .filter((item) => item !== own)
              .map((item) => (
                <Pill
                  key={`pill:${item.lane}`}
                  x={x(item.lane)}
                  y={cy}
                  text={item.value}
                  hover={pillLink(item.lane, item.value)}
                />
              ))}
            <text
              className="sq-act"
              x={cx + out * edge}
              y={cy + 4}
              textAnchor={anchor}
              data-links={joinLinks(action && actionLink(action))}
              data-passive=""
            >
              {row.label}
            </text>
            {row.notes.map((note, k) => (
              <text
                key={`note:${k}`}
                className="sq-note"
                x={cx + out * edge}
                y={cy + 18 + k * NOTE}
                textAnchor={anchor}
              >
                {note}
              </text>
            ))}
          </g>
        );
      })}
      {end && (
        <g
          className="sq-row"
          data-step={end.step}
          tabIndex={0}
          role="button"
          aria-label={`Back to step ${end.step}`}
        >
          <text className="sq-loop" x={STEP_X + 14} y={endY + 22}>
            {end.kind === 'loop' ? `↺ Back to step ${end.step}` : `↺ Repeats step ${end.step} forever`}
          </text>
        </g>
      )}
      {deadlock && (
        <>
          <line className="sq-end-rule" x1={STEP_X + 14} x2={width} y1={endY} y2={endY} />
          <text className="sq-end" x={STEP_X + 14} y={bottom + 24}>
            {`Deadlock: no action can run after step ${rows.length}.`}
          </text>
        </>
      )}
    </g>
  );
  return {
    box: { w: width + 32, h: height },
    body: (
      <>
        {body}
        <g
          className="sg-pick"
          data-remove-view={id}
          tabIndex={0}
          role="button"
          aria-label="Remove the sequence chart"
        >
          <title>Remove this chart</title>
          <rect x={width} y={-4} width={28} height={28} rx={5} />
          <path d={`M${width + 9.5},5.5l9,9m0,-9l-9,9`} className="sg-caret" />
        </g>
      </>
    ),
  };
}
