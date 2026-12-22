'use client';

import { useId, useMemo, useState } from 'react';
import {
  axisCandidates,
  buildGrid,
  chooseAxes,
  type FlatGraph,
  flatGraph,
  type Link,
  show,
  type TraceInput,
  traceGraph,
  traceStates,
} from '@/lib/state-grid';
import type { CheckGraph } from '@/lib/talia-wasm';

/* The state grid (lib/state-grid.ts) drawn: cells, steps between cells, and one trace as a path. Clicking a trace step
   draws the path up to that step. The axes can be changed, and the note under the grid says what they hide. */

const CELL = 64;
const LEFT = 92;
const TOP = 56;
const R = 9;
type Point = { x: number; y: number };

const clip = (s: string) => (s.length > 9 ? `${s.slice(0, 8)}…` : s);
const stepName = (a: TraceInput['steps'][number]['action']) =>
  a.arguments?.length ? `${a.name}(${a.arguments.map((x) => show(x.value)).join(', ')})` : a.name;

export function StateGrid({
  graph,
  trace,
  failed = true,
}: {
  graph?: CheckGraph | null;
  trace?: TraceInput | null;
  failed?: boolean;
}) {
  // Without a graph (a large model) the grid is the trace alone, so an empty cell says nothing about reachability.
  const traceOnly = !graph;
  const flat = useMemo<FlatGraph>(
    () => (graph ? flatGraph(graph) : traceGraph(trace ?? { steps: [] })),
    [graph, trace],
  );
  const candidates = useMemo(() => axisCandidates(flat), [flat]);
  const auto = useMemo(() => chooseAxes(flat), [flat]);
  const [picked, setPicked] = useState<{ x?: string; y?: string }>({});
  const x = picked.x ?? auto?.x;
  const y = picked.y ?? auto?.y;
  const grid = useMemo(() => (x && y ? buildGrid(flat, x, y) : null), [flat, x, y]);
  const steps = trace?.steps ?? [];
  const after = useMemo(() => (trace ? traceStates(trace) : []), [trace]);
  const [activeStep, setActive] = useState<number | null>(null);
  const active = activeStep ?? steps.length - 1;
  const id = useId();
  const [hovered, setHovered] = useState<string | null>(null);
  const [allSteps, setAllSteps] = useState(false);

  const stepList = steps.length > 0 && (
    <ol className="flex min-w-0 flex-col border-t border-(--rule) p-1 md:border-t-0 md:border-l">
      {steps.map((st, i) => (
        // biome-ignore lint/suspicious/noArrayIndexKey: a trace can repeat an action, and it never reorders
        <li key={i}>
          <button
            type="button"
            className="t-row grid min-h-11 w-full grid-cols-[2ch_1fr] gap-x-2 rounded-md px-2 py-1.5 text-left"
            aria-current={i === active ? 'step' : undefined}
            onClick={() => setActive(i)}
          >
            <span className="t-mono t-num pt-px text-[13px] leading-snug text-(--muted)">{i}</span>
            <span className="flex min-w-0 flex-col gap-0.5">
              <span className="t-mono text-[13px] leading-snug font-semibold">{stepName(st.action)}</span>
              {st.changes.map((c) => (
                <span key={c.path} className="t-mono t-num truncate text-[12px] leading-snug text-(--ink-2)">
                  {c.path}: {c.before == null ? show(c.after) : `${show(c.before)} → ${show(c.after)}`}
                </span>
              ))}
            </span>
          </button>
        </li>
      ))}
    </ol>
  );

  // No pair of values fits: the steps alone.
  if (!grid) return <div>{stepList}</div>;

  const W = LEFT + grid.cols.length * CELL + 8;
  const H = TOP + grid.rows.length * CELL + 8;
  const at = (col: number, row: number): Point => ({
    x: LEFT + col * CELL + CELL / 2,
    y: TOP + row * CELL + CELL / 2,
  });
  const path = after.slice(0, active + 1).map((f) => grid.cellOf(f));
  const onPath = new Set(path);
  const litLinks = new Set(path.flatMap((k, i) => (i > 0 && path[i - 1] !== k ? [`${path[i - 1]}>${k}`] : [])));
  const last = path[path.length - 1];
  const bad = failed && steps.length > 0 ? grid.cellOf(after[after.length - 1]) : null;
  const start = grid.cells.find((c) => c.initial);
  const taken = new Set(grid.cells.map((c) => c.key));
  // A dense model's arrows hide each other, so it starts with the trace only; a cell shows its own steps on hover.
  const dense = grid.links.length > grid.cells.length * 2.5;
  const drawn = grid.links.filter(
    (l) =>
      !dense || allSteps || litLinks.has(`${l.from.key}>${l.to.key}`) || l.from.key === hovered || l.to.key === hovered,
  );

  return (
    <div>
      <div className="flex flex-wrap items-center justify-between gap-x-4 gap-y-1 border-b border-(--rule) px-3 py-2 text-[13px] text-(--muted)">
        <span>{traceOnly ? 'One path to the failure' : 'Every reachable state'}</span>
        <span className="flex items-center gap-3">
          <AxisSelect
            id={`${id}-y`}
            label="Rows"
            value={grid.y}
            options={candidates}
            onChange={(v) => setPicked((p) => ({ ...p, y: v, x }))}
          />
          <AxisSelect
            id={`${id}-x`}
            label="Columns"
            value={grid.x}
            options={candidates}
            onChange={(v) => setPicked((p) => ({ ...p, x: v, y }))}
          />
        </span>
      </div>
      <div
        className={`grid grid-cols-[minmax(0,1fr)] ${steps.length ? 'md:grid-cols-[minmax(0,1.2fr)_minmax(0,1fr)]' : ''}`}
      >
        <div className="self-center px-2 py-3">
          <svg
            viewBox={`0 0 ${W} ${H}`}
            className="mx-auto block h-auto w-full"
            style={{ maxWidth: W }}
            role="img"
            aria-label={`Grid of ${flat.states.length} reachable states, with ${grid.y} on the rows and ${grid.x} on the columns.`}
          >
            <text
              x={LEFT + (grid.cols.length * CELL) / 2}
              y={14}
              textAnchor="middle"
              className="t-mono fill-(--muted) text-[12px]"
            >
              {grid.x}
            </text>
            <text x={0} y={TOP - 12} className="t-mono fill-(--muted) text-[12px]">
              {grid.y}
            </text>
            {grid.cols.map((v, i) => (
              <text
                key={v}
                x={at(i, 0).x}
                y={TOP - 12}
                textAnchor="middle"
                className="t-mono fill-(--ink-2) text-[12px]"
              >
                <title>{v}</title>
                {clip(v)}
              </text>
            ))}
            {grid.rows.map((v, i) => (
              <text key={v} x={0} y={at(0, i).y + 4} className="t-mono fill-(--ink-2) text-[12px]">
                <title>{v}</title>
                {clip(v)}
              </text>
            ))}

            {grid.rows.flatMap((r, row) =>
              grid.cols.map((c, col) =>
                traceOnly || taken.has(`${r}|${c}`) ? null : (
                  <circle
                    key={`${r}|${c}`}
                    cx={at(col, row).x}
                    cy={at(col, row).y}
                    r={1.5}
                    className="fill-(--rule-strong)"
                  />
                ),
              ),
            )}

            {start && (
              <>
                <circle
                  cx={at(start.col, start.row).x - 24}
                  cy={at(start.col, start.row).y - 24}
                  r={3}
                  className="fill-(--ink)"
                />
                <Arrow
                  from={{ x: at(start.col, start.row).x - 24, y: at(start.col, start.row).y - 24 }}
                  to={at(start.col, start.row)}
                  lit
                  bend={0}
                />
              </>
            )}

            {drawn.map((l) => (
              <Arrow
                key={`${l.from.key}>${l.to.key}`}
                from={at(l.from.col, l.from.row)}
                to={at(l.to.col, l.to.row)}
                lit={litLinks.has(`${l.from.key}>${l.to.key}`)}
                bend={l.blocked ? clearBend(l) : l.back ? 7 : 0}
                title={`${l.actions.join(', ')}${l.count > 1 ? `: ${l.count} steps` : ''}`}
              />
            ))}

            {grid.cells.map((c) => {
              const p = at(c.col, c.row);
              const isBad = c.key === bad;
              const passed = onPath.has(c.key);
              const lit = isBad && last === c.key;
              return (
                // biome-ignore lint/a11y/noStaticElementInteractions: a preview only; the checkbox shows the same arrows from the keyboard
                <g
                  key={c.key}
                  onPointerEnter={() => setHovered(c.key)}
                  onPointerLeave={() => setHovered(null)}
                  onClick={() => setHovered((h) => (h === c.key ? null : c.key))}
                >
                  <title>{`${grid.y} = ${grid.rows[c.row]}, ${grid.x} = ${grid.cols[c.col]}: ${c.states.length} ${c.states.length === 1 ? 'state' : 'states'}`}</title>
                  <circle
                    cx={p.x}
                    cy={p.y}
                    r={c.states.length > 1 ? R + 2 : R}
                    strokeWidth={1.5}
                    className={
                      isBad
                        ? lit
                          ? 'fill-(--violation) stroke-(--violation)'
                          : 'fill-(--surface) stroke-(--violation)'
                        : passed
                          ? 'fill-(--ink) stroke-(--ink)'
                          : 'fill-(--surface) stroke-(--ink-2)'
                    }
                  />
                  {c.states.length > 1 ? (
                    <text
                      x={p.x}
                      y={p.y + 4}
                      textAnchor="middle"
                      className={`t-mono text-[11px] ${isBad && lit ? 'fill-(--surface)' : passed ? 'fill-(--surface)' : 'fill-(--ink-2)'}`}
                    >
                      {c.states.length}
                    </text>
                  ) : (
                    isBad && (
                      <path
                        d={`M${p.x - 4},${p.y - 4}L${p.x + 4},${p.y + 4}M${p.x + 4},${p.y - 4}L${p.x - 4},${p.y + 4}`}
                        strokeWidth={1.75}
                        strokeLinecap="round"
                        className={lit ? 'stroke-(--surface)' : 'stroke-(--violation)'}
                      />
                    )
                  )}
                </g>
              );
            })}
          </svg>
          {dense && (
            <label className="flex items-center gap-1.5 px-2 pt-2 text-[12px] text-(--muted)">
              <input type="checkbox" checked={allSteps} onChange={(e) => setAllSteps(e.target.checked)} />
              Show all {grid.links.length} arrows. Otherwise hover or tap a cell to see its steps.
            </label>
          )}
          {!traceOnly && (grid.sharedStates > 0 || grid.stepsInside > 0) && (
            <p className="px-2 pt-2 text-[12px] leading-snug text-(--muted)">
              {grid.sharedStates > 0 &&
                `${flat.states.length} states in ${grid.cells.length} cells. A number is how many states share that cell.`}
              {grid.stepsInside > 0 && ` ${grid.stepsInside} of ${flat.edges.length} steps stay inside a cell.`}
            </p>
          )}
        </div>
        {stepList}
      </div>
    </div>
  );
}

/** How far a long arrow must bow to clear the cells it passes: a curve's offset one cell along is
    2 * t * (1 - t) * bend, with t = 1 / span, and it must stay clear of a cell's radius. */
function clearBend(l: Link) {
  const span = Math.max(Math.abs(l.to.col - l.from.col), Math.abs(l.to.row - l.from.row));
  return (((R + 6) / 2) * span * span) / (span - 1);
}

function AxisSelect({
  id,
  label,
  value,
  options,
  onChange,
}: {
  id: string;
  label: string;
  value: string;
  options: string[];
  onChange: (v: string) => void;
}) {
  return (
    <label htmlFor={id} className="flex items-center gap-1.5">
      {label}
      <select
        id={id}
        value={value}
        onChange={(e) => onChange(e.target.value)}
        className="t-mono rounded border border-(--rule) bg-(--surface) px-1 py-0.5 text-[12px] text-(--ink)"
      >
        {options.map((o) => (
          <option key={o} value={o}>
            {o}
          </option>
        ))}
      </select>
    </label>
  );
}

function Arrow({ from, to, lit, bend, title }: { from: Point; to: Point; lit: boolean; bend: number; title?: string }) {
  const len = Math.hypot(to.x - from.x, to.y - from.y) || 1;
  const nx = -(to.y - from.y) / len;
  const ny = (to.x - from.x) / len;
  const c = { x: (from.x + to.x) / 2 + nx * bend, y: (from.y + to.y) / 2 + ny * bend };
  const aim = (a: Point, b: Point, off: number) => {
    const d = Math.hypot(b.x - a.x, b.y - a.y) || 1;
    return { x: a.x + ((b.x - a.x) / d) * off, y: a.y + ((b.y - a.y) / d) * off };
  };
  const s = aim(from, c, R + 2);
  const tip = aim(to, c, R + 2);
  const size = lit ? 7 : 6;
  const base = aim(tip, c, size);
  const ux = (tip.x - base.x) / size;
  const uy = (tip.y - base.y) / size;
  const wing = size * 0.55;
  return (
    <g className={lit ? 'fill-(--ink) stroke-(--ink)' : 'fill-(--muted) stroke-(--muted)'}>
      {title && <title>{title}</title>}
      <path d={`M${s.x},${s.y} Q${c.x},${c.y} ${base.x},${base.y}`} fill="none" strokeWidth={lit ? 2 : 1} />
      <polygon
        points={`${tip.x},${tip.y} ${base.x - uy * wing},${base.y + ux * wing} ${base.x + uy * wing},${base.y - ux * wing}`}
        stroke="none"
      />
    </g>
  );
}
