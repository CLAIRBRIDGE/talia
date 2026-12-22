import { base } from '../grid';
import { actionLink, joinLinks, nodeLink, stepLink, varLink } from '../hover';
import {
  type AppState,
  currentIndex,
  currentJob,
  currentPath,
  pathFails,
  type StepFields,
  stepFails,
  viewId,
} from '../store';
import type { CanvasContent } from './Machines';

/** A column is wide enough for the longest value that lasts one step, within these bounds. */
const MIN_COL = 64;
const MAX_COL = 160;
const ROW = 30;
/** The width of one character of the 11px and 12px monospace labels. */
const CHAR_11 = 6.7;
const CHAR_12 = 7.3;
/** The longest action label above a column, in characters. */
const LABEL_CHARS = 28;
/** A label set at 45 degrees takes this share of its length across and up. */
const SLANT = Math.SQRT1_2;

const cut = (text: string, chars: number) =>
  text.length <= chars ? text : chars < 2 ? '' : `${text.slice(0, chars - 1)}…`;

/** Each variable of the path on show as a row along the steps, one bar for each run of the same value. */
export function timelineContent(s: StepFields & Pick<AppState, 'model' | 'views'>): CanvasContent {
  const id = viewId(s, 'timeline');
  const path = currentPath(s);
  if (!id || path.length < 2) return { box: null };
  const active = currentIndex(s, path);
  const end = s.walk ? null : currentJob(s)?.trace?.end;
  const deadlock = pathFails(s) && currentJob(s)?.actual === 'Deadlock';
  const machines = new Set(s.model?.machines.filter((item) => !item.trivial).map((item) => item.state));

  const keys: string[] = [];
  const seen = new Set<string>();
  for (const step of path) {
    for (const key of Object.keys(step.flat)) {
      if (!seen.has(key)) {
        seen.add(key);
        keys.push(key);
      }
    }
  }
  const rows = keys.map((key) => {
    const runs: { start: number; length: number; value: string }[] = [];
    path.forEach((step, i) => {
      const value = step.flat[key] ?? '';
      const last = runs[runs.length - 1];
      if (last && last.value === value) last.length += 1;
      else runs.push({ start: i, length: 1, value });
    });
    return { key, runs };
  });

  const single = rows.flatMap((row) =>
    row.runs.filter((run) => run.length === 1).map((run) => run.value.length),
  );
  const COL = Math.min(MAX_COL, Math.max(MIN_COL, Math.max(0, ...single) * CHAR_12 + 22));
  const labels = path.map((step) => cut(step.label, LABEL_CHARS));
  const left = Math.max(...keys.map((key) => key.length)) * CHAR_12 + 28;
  const x = (step: number) => left + step * COL;
  const head = Math.max(...labels.map((label) => label.length)) * CHAR_11 * SLANT + 34;
  const numberY = head + 4;
  const top = head + 16;
  const bottom = top + rows.length * ROW;
  const after = (end ? 34 : 0) + (deadlock ? 34 : 0);
  const height = bottom + after + 12;
  // A slanted label leans right, so the last ones may reach past the last column.
  const reach = Math.max(
    ...labels.map((label, i) => x(i) + COL / 2 + label.length * CHAR_11 * SLANT + 8),
    x(path.length),
  );
  const width = reach;

  const body = (
    <g className="timeline">
      {path.map((step, i) => {
        const on = i === active;
        const cx = x(i) + COL / 2;
        return (
          <g
            key={`col:${i}`}
            className={`sq-row${on ? ' on' : ''}${stepFails(s, i) ? ' bad' : ''}`}
            data-step={i}
            data-links={stepLink(i)}
            tabIndex={0}
            role="button"
            aria-current={on ? 'step' : undefined}
            aria-label={`Step ${i}: ${step.label}`}
          >
            <rect
              className="sq-band"
              x={x(i) + 1}
              y={numberY - 14}
              width={COL - 2}
              height={bottom - numberY + 18}
              rx={6}
            />
            <text
              className="tl-act"
              x={cx - 4}
              y={head - 14}
              transform={`rotate(-45 ${cx - 4} ${head - 14})`}
              data-links={joinLinks(step.action && actionLink(step.action))}
              data-passive=""
            >
              {labels[i]}
            </text>
            <text className="tl-no" x={cx} y={numberY}>
              {i}
            </text>
          </g>
        );
      })}
      {rows.map((row, r) => {
        const y = top + r * ROW;
        const still = row.runs.length === 1;
        const variable = base(row.key);
        return (
          <g
            key={`var:${row.key}`}
            className={`tl-var${still ? ' still' : ''}`}
            data-links={varLink(variable)}
          >
            <text className="tl-key" x={left - 14} y={y + ROW / 2 + 4}>
              {row.key}
            </text>
            {row.runs.map((run) => {
              const rx = x(run.start) + 3;
              const w = run.length * COL - 6;
              const text = cut(run.value, Math.floor((w - 12) / CHAR_12));
              return (
                <g
                  key={`run:${run.start}`}
                  className={`tl-run${run.start === 0 ? ' first' : ''}`}
                  data-step={run.start}
                  data-links={run.value && machines.has(variable) ? nodeLink(variable, run.value) : undefined}
                >
                  <title>{`${row.key} = ${run.value} from step ${run.start}`}</title>
                  <rect x={rx} y={y + 4} width={w} height={ROW - 8} rx={5} />
                  <text x={rx + 7} y={y + ROW / 2 + 4}>
                    {text}
                  </text>
                </g>
              );
            })}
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
          <text className="sq-loop" x={left} y={bottom + 26}>
            {end.kind === 'loop' ? `↺ Back to step ${end.step}` : `↺ Repeats step ${end.step} forever`}
          </text>
        </g>
      )}
      {deadlock && (
        <text className="sq-end" x={left} y={bottom + (end ? 60 : 26)}>
          {`Deadlock: no action can run after step ${path.length - 1}.`}
        </text>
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
          aria-label="Remove the timeline"
        >
          <title>Remove this timeline</title>
          <rect x={width} y={-4} width={28} height={28} rx={5} />
          <path d={`M${width + 9.5},5.5l9,9m0,-9l-9,9`} className="sg-caret" />
        </g>
      </>
    ),
  };
}
