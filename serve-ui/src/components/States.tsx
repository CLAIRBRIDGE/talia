import { count } from '../format';
import { base, byAnother, GRID, type Grid } from '../grid';
import { actionLink, joinLinks, nodeLink, stepLink, varLink } from '../hover';
import {
  type AppState,
  currentFacets,
  currentGrid,
  currentIndex,
  currentPath,
  currentReport,
  type FacetFields,
  goodResult,
  gridSource,
  type PathStep,
  pathFails,
  type ReportFields,
  reportCounts,
  type StepFields,
  setAllArrows,
  setFacet,
  stepFails,
} from '../store';
import type { CanvasContent } from './Machines';

type Point = { x: number; y: number };

const GRIDS_IN_ROW = 2;
const GRID_GAP = 56;
const STEP_CHAR = 6.6;
const AXIS_CHAR = 7.2;
/** From the end of one axis name to the start of the next on the same line: its caret, its box and a gap. */
const AXIS_ROOM = 40;
/** Arrows that name their step: the current one and the two before it. The panel lists the whole path. */
const NAMED_STEPS = 3;

function Arrow({
  from,
  to,
  lit,
  other,
  bend,
  selected,
  title,
  hover,
}: {
  from: Point;
  to: Point;
  lit: boolean;
  other?: boolean;
  bend: number;
  selected?: boolean;
  title?: string;
  hover?: string;
}) {
  const r = GRID.r + 2;
  const length = Math.hypot(to.x - from.x, to.y - from.y) || 1;
  const control = {
    x: (from.x + to.x) / 2 - ((to.y - from.y) / length) * bend,
    y: (from.y + to.y) / 2 + ((to.x - from.x) / length) * bend,
  };
  const aim = (a: Point, b: Point, off: number) => {
    const d = Math.hypot(b.x - a.x, b.y - a.y) || 1;
    return { x: a.x + ((b.x - a.x) / d) * off, y: a.y + ((b.y - a.y) / d) * off };
  };
  const start = aim(from, control, r);
  const tip = aim(to, control, r);
  const size = lit ? 7 : 6;
  const foot = aim(tip, control, size);
  const ux = (tip.x - foot.x) / size;
  const uy = (tip.y - foot.y) / size;
  const wing = size * 0.55;
  return (
    <g
      className={`sg-link${lit ? ' lit' : ''}${other ? ' other' : ''}${selected ? ' sel' : ''}`}
      data-links={hover}
    >
      {title !== undefined && <title>{title}</title>}
      <path
        d={`M${start.x},${start.y} Q${control.x},${control.y} ${foot.x},${foot.y}`}
        fill="none"
        strokeWidth={lit ? 2 : 1}
      />
      <polygon
        points={`${tip.x},${tip.y} ${foot.x - uy * wing},${foot.y + ux * wing} ${foot.x + uy * wing},${foot.y - ux * wing}`}
        stroke="none"
      />
    </g>
  );
}

/** The name of an axis. It opens a menu of the other values to put on that axis. */
function AxisName({
  x,
  y,
  text,
  label,
  pick,
}: {
  x: number;
  y: number;
  text: string;
  label: string;
  pick: string | null;
}) {
  // The axis is a value such as `stage[1]`: it lights with its variable, `stage`.
  const hover = varLink(base(text));
  if (!pick) {
    return (
      <text x={x} y={y} className="sg-axis" data-links={hover}>
        {text}
      </text>
    );
  }
  const width = text.length * AXIS_CHAR;
  return (
    <g
      className="sg-pick"
      data-axis={pick}
      data-links={hover}
      tabIndex={0}
      role="button"
      aria-haspopup="listbox"
      aria-label={`${label}: ${text}`}
    >
      <title>{`Change ${label.toLowerCase()}`}</title>
      <rect x={x - 6} y={y - 14} width={width + 26} height={20} rx={4} />
      <text x={x} y={y} className="sg-axis">
        {text}
      </text>
      <path d={`M${x + width + 5},${y - 6}l3.5,3.5l3.5,-3.5`} className="sg-caret" />
    </g>
  );
}

type Spot = { x: number; y: number; left: number; right: number; anchor: 'start' | 'end' | 'middle' };

/** The places for a step's name beside its arrow, in the free band between two rows, best first. Two arrows between one
    pair of cells have their names at different heights. */
function labelSpots(from: Point, to: Point, bend: number, right: number, text: string): Spot[] {
  const width = text.length * STEP_CHAR;
  const dx = to.x - from.x;
  const dy = to.y - from.y;
  const side = -dy / (Math.hypot(dx, dy) || 1);
  const t = dy ? GRID.cell / 2 / Math.abs(dy) : 0.5;
  // The arrow's curve at t: its control point is `bend` away from the straight line.
  const x = from.x + dx * t + 2 * t * (1 - t) * bend * side;
  if (!dy || Math.abs(side) <= 0.5) {
    // A name can be wider than its arrow: it starts past the circle the arrow leaves, clear of arrows into that circle.
    const clear = dy
      ? x
      : dx < 0
        ? Math.min(x, from.x - GRID.r - width / 2)
        : Math.max(x, from.x + GRID.r + width / 2);
    const mid = Math.min(Math.max(clear, GRID.left + width / 2), right - width / 2);
    const above = from.y - GRID.r - 6 - bend / 2;
    const below = from.y + GRID.r + 14 + bend / 2;
    const heights = dy
      ? [from.y + Math.sign(dy) * (GRID.cell / 2) + 4]
      : dx > 0
        ? [below, above]
        : [above, below];
    return heights.map((y) => ({
      x: mid,
      y,
      left: mid - width / 2,
      right: mid + width / 2,
      anchor: 'middle',
    }));
  }
  const y = from.y + (Math.sign(dy) * GRID.cell) / 2 + 4 + (dx ? 0 : Math.sign(dy) * 7);
  const onRight: Spot = { x: x + 8, y, left: x + 8, right: x + 8 + width, anchor: 'start' };
  const onLeft: Spot = { x: x - 8, y, left: x - 8 - width, right: x - 8, anchor: 'end' };
  // A straight arrow has its name on the right first, so that the name does not change sides during a walk.
  return dx >= 0 ? [onRight, onLeft] : [onLeft, onRight];
}

/** Picks a place for each step's name, oldest step first: not on another name, not outside the grid, not on a circle,
    and on as few arrows as possible. */
function placeLabels(
  labels: { key: string; spots: Spot[] }[],
  segments: [Point, Point][],
  circles: Point[],
  right: number,
) {
  const placed = new Map<string, Spot>();
  const cost = (spot: Spot) => {
    const top = spot.y - 9;
    const bottom = spot.y + 3;
    const inside = (p: Point) => p.x >= spot.left && p.x <= spot.right && p.y >= top && p.y <= bottom;
    const onSegment = ([a, b]: [Point, Point]) =>
      Array.from({ length: 17 }, (_, i) => i / 16).some((t) =>
        inside({ x: a.x + (b.x - a.x) * t, y: a.y + (b.y - a.y) * t }),
      );
    const onLabel = (other: Spot) =>
      spot.left < other.right && other.left < spot.right && top < other.y + 3 && other.y - 9 < bottom;
    return (
      [...placed.values()].filter(onLabel).length * 100 +
      (spot.left < GRID.left || spot.right > right ? 50 : 0) +
      circles.filter(
        (c) =>
          c.x > spot.left - GRID.r &&
          c.x < spot.right + GRID.r &&
          c.y > top - GRID.r &&
          c.y < bottom + GRID.r,
      ).length *
        10 +
      segments.filter(onSegment).length
    );
  };
  for (const { key, spots } of labels) {
    placed.set(
      key,
      spots.reduce((a, b) => (cost(b) < cost(a) ? b : a)),
    );
  }
  return placed;
}

/** How many states a cell holds. The cross keeps it apart from a step number, and the cell's title has the exact count. */
const statesLabel = (states: number) => `×${states < 1000 ? states : `${Math.round(states / 1000)}k`}`;

const clip = (text: string) => (text.length > 9 ? `${text.slice(0, 8)}…` : text);

function whyNoGrid(s: ReportFields & Pick<AppState, 'scenarios' | 'scenario'>): string {
  const report = currentReport(s);
  if (
    report?.graph_omitted === 'too_many_states' &&
    report.jobs?.length &&
    report.jobs.every((j) => j.matched)
  ) {
    const states = reportCounts(report)?.states;
    return `All checks ${goodResult(report)} in ${states == null ? 'all' : count(states)} states.`;
  }
  if (report?.graph_omitted) return 'This run has no state graph, and the selected check has no trace.';
  if (report && s.reportId !== 'preview' && s.scenarios.length > 1 && !s.scenario) {
    return 'Pick one scenario and run it to draw its states.';
  }
  return 'Run a check to draw every reachable state.';
}

/** One grid and whether it has too many arrows to draw them all. The current state moves on every grid. */
export function drawGrid(
  s: StepFields & Pick<AppState, 'model' | 'selection' | 'allArrows'>,
  grid: Grid,
  facet: number,
  traceOnly: boolean,
  pickable: boolean,
) {
  const path = currentPath(s);
  const active = currentIndex(s, path);
  const cellAt = path.map((item) => grid.cellOf(item.flat));
  const walked = cellAt.slice(0, active + 1);
  const moves = walked.flatMap((key, i) =>
    i > 0 && walked[i - 1] !== key
      ? [
          {
            key,
            step: i,
            link: `${walked[i - 1]}>${key}`,
            other: byAnother(
              grid,
              (path[i - 1] as PathStep).flat,
              (path[i] as PathStep).flat,
              (path[i] as PathStep).args,
            ),
          },
        ]
      : [],
  );
  // A cell or arrow is lit when this grid's own key got there. A step of a different key only passes through.
  const lit = new Set(moves.filter((move) => !move.other).map((move) => move.link));
  const passedBy = new Set(moves.filter((move) => !lit.has(move.link)).map((move) => move.link));
  // A cell takes its look and its number from the last step that arrived there. A step that does not move on this grid
  // does not arrive: it says nothing about this grid.
  const arrivals = new Map([
    ...walked.slice(0, 1).map((key) => [key, { step: 0, other: false }] as const),
    ...moves.map((move) => [move.key, { step: move.step, other: move.other }] as const),
  ]);
  const stepOn = new Map<string, { text: string; step: number }>(
    walked.flatMap((key, i) =>
      i > 0 && i > active - NAMED_STEPS && walked[i - 1] !== key
        ? [[`${walked[i - 1]}>${key}`, { text: (path[i] as PathStep).label, step: i }] as const]
        : [],
    ),
  );
  // Hover tokens: each cell holds the steps of the whole path that are in it, and each arrow the steps that go along it.
  const stepsAt = new Map<string, string[]>();
  const stepsInto = new Map<string, string[]>();
  const addStep = (into: Map<string, string[]>, key: string, step: number) =>
    into.set(key, [...(into.get(key) ?? []), stepLink(step)]);
  cellAt.forEach((key, i) => {
    addStep(stepsAt, key, i);
    if (i > 0 && cellAt[i - 1] !== key) addStep(stepsInto, `${cellAt[i - 1]}>${key}`, i);
  });
  const machines = new Set(s.model?.machines.filter((item) => !item.trivial).map((item) => item.state));
  /** The machine state a cell shows on an axis, when that axis is a machine's value. */
  const nodeOn = (axis: string, value: string) =>
    machines.has(base(axis)) ? nodeLink(base(axis), value) : null;
  const bendOf = (link: Grid['links'][number]) =>
    link.blocked ? (((GRID.r + 6) / 2) * link.span * link.span) / (link.span - 1) : link.back ? 7 : 0;
  const failed = path.find((_, index) => stepFails(s, index));
  // Both axis names share the top line: rows at the left, columns centred over the columns but never on the rows' name.
  const columnsAt = Math.max(
    GRID.left + (grid.cols.length * GRID.cell) / 2 - (grid.x.length * AXIS_CHAR) / 2,
    grid.y.length * AXIS_CHAR + AXIS_ROOM,
  );
  const width =
    Math.max(GRID.left + grid.cols.length * GRID.cell, columnsAt + grid.x.length * AXIS_CHAR + 20) + 8;
  const bad = failed ? grid.cellOf(failed.flat) : null;
  const sel = s.selection;
  const at = (col: number, row: number) => ({
    x: GRID.left + col * GRID.cell + GRID.cell / 2,
    y: GRID.top + row * GRID.cell + GRID.cell / 2,
  });
  const taken = new Set(grid.cells.map((cell) => cell.key));
  const dense = grid.links.length > grid.cells.length * 2.5;
  const selectedCell = sel?.kind === 'cell' && sel.facet === facet ? sel.key : null;
  const selectedAction = sel?.kind === 'action' ? sel.name : null;
  const links = grid.links.filter(
    (link) =>
      !dense ||
      s.allArrows ||
      lit.has(link.key) ||
      passedBy.has(link.key) ||
      link.from.key === selectedCell ||
      link.to.key === selectedCell ||
      (selectedAction !== null && link.actions.includes(selectedAction)),
  );
  const gridRight = GRID.left + grid.cols.length * GRID.cell;
  const startOf = (p: Point): Point => ({ x: p.x - 24, y: p.y - 24 });
  const spots = placeLabels(
    [...stepOn.entries()].flatMap(([key, { text }]) => {
      const link = links.find((item) => item.key === key);
      if (!link) return [];
      const from = at(link.from.col, link.from.row);
      const to = at(link.to.col, link.to.row);
      return [{ key, spots: labelSpots(from, to, bendOf(link), gridRight, text) }];
    }),
    [
      ...links.map((link): [Point, Point] => [
        at(link.from.col, link.from.row),
        at(link.to.col, link.to.row),
      ]),
      ...grid.cells
        .filter((cell) => cell.initial)
        .map((cell): [Point, Point] => {
          const p = at(cell.col, cell.row);
          return [startOf(p), p];
        }),
    ],
    grid.cells.map((cell) => at(cell.col, cell.row)),
    gridRight,
  );
  const nodeMatches = (cell: { row: number; col: number }) =>
    sel?.kind === 'node' &&
    ((base(grid.y) === sel.diagram && grid.rows[cell.row] === sel.name) ||
      (base(grid.x) === sel.diagram && grid.cols[cell.col] === sel.name));

  const body = (
    <>
      <AxisName x={columnsAt} y={14} text={grid.x} label="Columns" pick={pickable ? `${facet}:x` : null} />
      <AxisName x={0} y={14} text={grid.y} label="Rows" pick={pickable ? `${facet}:y` : null} />
      {facet > 0 && (
        <g
          className="sg-pick"
          data-remove-view={facet}
          tabIndex={0}
          role="button"
          aria-label={`Remove the grid of ${grid.y} and ${grid.x}`}
        >
          <title>Remove this grid</title>
          <rect x={width} y={-4} width={28} height={28} rx={5} />
          <path d={`M${width + 9.5},5.5l9,9m0,-9l-9,9`} className="sg-caret" />
        </g>
      )}
      {grid.cols.map((value, col) => (
        <text key={value} x={at(col, 0).x} y={GRID.top - 12} textAnchor="middle" className="sg-value">
          <title>{value}</title>
          {clip(value)}
        </text>
      ))}
      {grid.rows.map((value, row) => (
        <text key={value} x={0} y={at(0, row).y + 4} className="sg-value">
          <title>{value}</title>
          {clip(value)}
        </text>
      ))}
      {!traceOnly &&
        grid.rows.flatMap((rowValue, row) =>
          grid.cols.map((colValue, col) =>
            taken.has(`${rowValue}|${colValue}`) ? null : (
              <circle
                key={`${rowValue}|${colValue}`}
                cx={at(col, row).x}
                cy={at(col, row).y}
                r={1.5}
                className="sg-empty"
              />
            ),
          ),
        )}
      {grid.cells
        .filter((cell) => cell.initial)
        .map((cell) => {
          const p = at(cell.col, cell.row);
          const from = startOf(p);
          return (
            <g key={cell.key}>
              <circle cx={from.x} cy={from.y} r={3} className="sg-start" />
              <Arrow
                from={from}
                to={p}
                lit
                bend={0}
                hover={cell.key === cellAt[0] ? stepLink(0) : undefined}
              />
            </g>
          );
        })}
      {links.map((link) => (
        <Arrow
          key={link.key}
          from={at(link.from.col, link.from.row)}
          to={at(link.to.col, link.to.row)}
          lit={lit.has(link.key)}
          other={passedBy.has(link.key)}
          bend={bendOf(link)}
          selected={selectedAction !== null && link.actions.includes(selectedAction)}
          title={link.actions.join(', ')}
          hover={joinLinks(...(stepsInto.get(link.key) ?? []), ...link.actions.map(actionLink))}
        />
      ))}
      {grid.cells.map((cell) => {
        const p = at(cell.col, cell.row);
        const isBad = cell.key === bad;
        const arrival = arrivals.get(cell.key);
        const passed = arrival !== undefined;
        const on = passed && (isBad || !arrival.other);
        const here = walked[walked.length - 1] === cell.key;
        const step = arrival?.step ?? -1;
        // A filled cell shows its step, an open cell how many states it holds. The failing cell keeps its cross.
        const label = passed ? (isBad ? '' : String(step)) : cell.count > 1 ? statesLabel(cell.count) : '';
        const text = `${grid.y} = ${grid.rows[cell.row]}, ${grid.x} = ${grid.cols[cell.col]}: ${cell.count} ${cell.count === 1 ? 'state' : 'states'}${passed ? `, step ${step}` : ''}${passed && !on ? `, done by ${(path[step] as PathStep).label}` : ''}`;
        return (
          <g
            key={cell.key}
            data-sel={`cell:${facet}:${cell.key}`}
            data-links={joinLinks(
              ...(stepsAt.get(cell.key) ?? []),
              nodeOn(grid.y, grid.rows[cell.row] as string),
              nodeOn(grid.x, grid.cols[cell.col] as string),
            )}
            tabIndex={0}
            role="button"
            aria-label={text}
          >
            <title>{text}</title>
            <circle
              cx={p.x}
              cy={p.y}
              r={passed || cell.count > 1 ? GRID.r + 2 : GRID.r}
              className={`sg-cell${isBad ? ' bad' : ''}${on ? ' on' : ''}${selectedCell === cell.key || nodeMatches(cell) ? ' sel' : ''}`}
            />
            {label && (
              <text
                x={p.x}
                y={p.y + 4}
                textAnchor="middle"
                className={`sg-count${on ? ' on' : ''}${label.length > 2 ? ' small' : ''}`}
              >
                {label}
              </text>
            )}
            {!label && isBad && (
              <path
                d={`M${p.x - 4},${p.y - 4}L${p.x + 4},${p.y + 4}M${p.x + 4},${p.y - 4}L${p.x - 4},${p.y + 4}`}
                className={`sg-x${passed && here ? ' on' : ''}`}
              />
            )}
          </g>
        );
      })}
      {[...stepOn].map(([key, { text, step }]) => {
        const spot = spots.get(key);
        return (
          spot && (
            <text
              key={key}
              x={spot.x}
              y={spot.y}
              textAnchor={spot.anchor}
              className={`sg-step${passedBy.has(key) ? ' other' : ''}`}
              data-links={stepLink(step)}
            >
              {text}
            </text>
          )
        );
      })}
    </>
  );

  return {
    body,
    dense,
    // An added grid has its remove button to the right of the grid, where no axis name can reach it.
    box: { w: width + (facet > 0 ? 32 : 0), h: GRID.top + grid.rows.length * GRID.cell + 8 },
  };
}

/** What the grids read from the state. */
type StatesFields = FacetFields &
  StepFields &
  Pick<AppState, 'model' | 'scenarios' | 'scenario' | 'selection' | 'allArrows'>;

export function statesContent(s: StatesFields): CanvasContent {
  const source = gridSource(s);
  if (!source) return { box: null, message: whyNoGrid(s) };
  const { candidates: options, axes, traceOnly, setAxes } = source;
  if (source.loading) return { box: null, message: 'Loading the grid…' };
  if (source.failed)
    return { box: null, message: 'The server could not send this grid. Run the check again.' };
  if (!axes && s.walk) return { box: null, message: 'Take more steps to draw a grid, or run a check.' };
  const grid = currentGrid(s);
  if (!axes || !grid) {
    return {
      box: null,
      message: traceOnly
        ? 'This trace changes fewer than two values with 2 to 8 distinct values, so it has no grid. The step list has its steps.'
        : 'No two values have between 2 and 8 distinct values, so this model has no grid.',
    };
  }

  const axisOptions = options.map((option) => ({ value: option, text: option }));
  const facets = currentFacets(s);
  const pickable = options.length > 2 || !traceOnly;
  const drawings = facets.map(({ grid, facet }) => ({
    facet,
    grid,
    ...drawGrid(s, grid, facet, traceOnly, pickable),
  }));
  const pick = (grid: Grid, facet: number, key: 'x' | 'y', next: string) => {
    const shown = { x: grid.x, y: grid.y };
    const other = key === 'x' ? 'y' : 'x';
    const chosen = { ...shown, [key]: next };
    if (chosen[other] === next) chosen[other] = shown[key];
    if (facet) setFacet(facet, chosen);
    else setAxes(chosen);
  };
  const dense = drawings.filter((item) => item.dense);
  const axisMenu = (facet: number, key: 'x' | 'y') => {
    const item = drawings.find((drawing) => drawing.facet === facet);
    return item
      ? {
          label: key === 'y' ? 'Rows' : 'Columns',
          options: axisOptions,
          value: item.grid[key],
          onChange: (next: string) => pick(item.grid, facet, key, next),
        }
      : null;
  };
  const top = (traceOnly || dense.length > 0) && (
    <>
      {traceOnly && (
        <span>{s.walk ? 'The steps you took' : pathFails(s) ? 'One path to the failure' : 'One path'}</span>
      )}
      {dense.length > 0 && (
        <label>
          <input
            type="checkbox"
            name="all-arrows"
            checked={s.allArrows}
            onChange={(event) => setAllArrows(event.currentTarget.checked)}
          />{' '}
          All {drawings.length === 1 ? `${(dense[0] as (typeof dense)[0]).grid.links.length} ` : ''}grid
          arrows
        </label>
      )}
    </>
  );
  // Two grids to a row, top-aligned.
  let y = 0;
  let w = 0;
  const placed = [];
  for (let i = 0; i < drawings.length; i += GRIDS_IN_ROW) {
    const row = drawings.slice(i, i + GRIDS_IN_ROW);
    let x = 0;
    for (const item of row) {
      placed.push(
        <g key={item.facet} transform={`translate(${x} ${y})`}>
          {item.body}
        </g>,
      );
      x += item.box.w + GRID_GAP;
    }
    w = Math.max(w, x - GRID_GAP);
    y += Math.max(...row.map((item) => item.box.h)) + GRID_GAP;
  }
  return { box: { w, h: y - GRID_GAP }, body: placed, top, axisMenu };
}
