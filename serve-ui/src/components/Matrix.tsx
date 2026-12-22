import { base } from '../grid';
import { actionLink, varLink } from '../hover';
import { type AppState, currentJob, currentPath, currentReport, type PathFields, viewId } from '../store';
import type { CanvasContent } from './Machines';

const COL = 30;
const ROW = 26;
const GROUP = 34;
/** The width of one character of the 12px monospace labels. */
const CHAR_12 = 7.3;
/** A name set at 45 degrees takes this share of its length across and up. */
const SLANT = Math.SQRT1_2;

type Line = {
  name: string;
  reads: string[];
  writes: string[];
  pick: [string, string] | null;
  on: boolean;
  hover?: string;
};

/** What the matrix reads from the state. */
type MatrixFields = PathFields & Pick<AppState, 'model' | 'views' | 'selection'>;

/** The state variables in the order the model gives them, or else in the order the actions use them. */
function variablesOf(s: MatrixFields): string[] {
  const names: string[] = [];
  const add = (name: string) => {
    if (!names.includes(name)) names.push(name);
  };
  for (const key of Object.keys(currentPath(s)[0]?.flat ?? {})) add(base(key));
  for (const action of s.model?.actions ?? []) {
    for (const name of [...action.reads, ...action.writes]) add(name);
  }
  for (const property of s.model?.properties ?? []) property.reads.forEach(add);
  return names;
}

/** Which state variables each action and each check reads and writes. */
export function matrixContent(s: MatrixFields): CanvasContent {
  const id = viewId(s, 'matrix');
  if (!id || !s.model) return { box: null };
  const variables = variablesOf(s);
  const jobs = currentReport(s)?.jobs ?? [];
  const job = currentJob(s);
  const selected = s.selection?.kind === 'action' ? s.selection.name : null;
  const groups: { title: string; lines: Line[] }[] = [
    {
      title: 'Actions',
      lines: s.model.actions.map((action) => ({
        name: action.name,
        reads: action.reads,
        writes: action.writes,
        pick: ['action', action.name] as [string, string],
        on: action.name === selected,
        hover: actionLink(action.name),
      })),
    },
    {
      title: 'Checks',
      lines: s.model.properties.map((property) => {
        const index = jobs.findIndex((item) => item.property === property.name);
        return {
          name: property.name,
          reads: property.reads,
          writes: [],
          pick: index < 0 ? null : (['job', String(index)] as [string, string]),
          on: job?.property === property.name,
        };
      }),
    },
  ].filter((group) => group.lines.length);

  const names = groups.flatMap((group) => group.lines.map((line) => line.name));
  const left = Math.max(...names.map((name) => name.length), 8) * CHAR_12 + 28;
  const head = Math.max(...variables.map((name) => name.length)) * CHAR_12 * SLANT + 20;
  const x = (column: number) => left + column * COL + COL / 2;
  const right = x(variables.length - 1) + COL / 2;
  // A slanted name leans right, so the last ones may reach past the last column.
  const width = Math.max(right + 8, ...variables.map((name, i) => x(i) + name.length * CHAR_12 * SLANT + 8));

  let y = head + 8;
  const placed = groups.map((group) => {
    const at = y;
    y += GROUP + group.lines.length * ROW;
    return { ...group, at };
  });
  const bottom = y;
  const height = bottom + 40;

  const mark = (line: Line, name: string, cx: number, cy: number) => {
    const reads = line.reads.includes(name);
    const writes = line.writes.includes(name);
    if (!reads && !writes) return null;
    const what = reads && writes ? 'reads and writes' : writes ? 'writes' : 'reads';
    return (
      <g key={`m:${name}`} className={`mx-mark${writes ? ' writes' : ''}`}>
        <title>{`${line.name} ${what} ${name}`}</title>
        {writes && <circle className="mx-dot" cx={cx} cy={cy} r={4.5} />}
        {reads && <circle className="mx-ring" cx={cx} cy={cy} r={writes ? 8 : 5} />}
      </g>
    );
  };

  const body = (
    <g className="matrix">
      {variables.map((name, i) => (
        <g key={`v:${name}`} data-links={varLink(name)}>
          <line className="mx-col" x1={x(i)} x2={x(i)} y1={head + 8} y2={bottom} />
          <text className="mx-var" x={x(i) - 4} y={head} transform={`rotate(-45 ${x(i) - 4} ${head})`}>
            {name}
          </text>
        </g>
      ))}
      {placed.map((group) => (
        <g key={group.title}>
          <text className="mx-group" x={0} y={group.at + GROUP - 10}>
            {group.title}
          </text>
          {group.lines.map((line, r) => {
            const top = group.at + GROUP + r * ROW;
            const cy = top + ROW / 2;
            const pick = line.pick ? { [`data-pick-${line.pick[0]}`]: line.pick[1] } : {};
            return (
              <g
                key={line.name}
                className={`sq-row mx-row${line.on ? ' on' : ''}${line.pick ? '' : ' plain'}`}
                {...pick}
                data-links={line.hover}
                tabIndex={line.pick ? 0 : undefined}
                role={line.pick ? 'button' : undefined}
                aria-label={line.pick ? `Show ${line.name}` : undefined}
              >
                <rect className="sq-band" x={-8} y={top} width={right + 8} height={ROW} rx={6} />
                <text className="mx-name" x={left - 14} y={cy + 4}>
                  {line.name}
                </text>
                {variables.map((name, i) => mark(line, name, x(i), cy))}
              </g>
            );
          })}
        </g>
      ))}
      <g className="mx-key" transform={`translate(0 ${bottom + 26})`}>
        <circle className="mx-dot" cx={5} cy={-4} r={4.5} />
        <text x={16} y={0}>
          writes
        </text>
        <circle className="mx-ring" cx={80} cy={-4} r={5} />
        <text x={92} y={0}>
          reads
        </text>
        <circle className="mx-dot" cx={150} cy={-4} r={4.5} />
        <circle className="mx-ring" cx={150} cy={-4} r={8} />
        <text x={165} y={0}>
          reads and writes
        </text>
      </g>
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
          aria-label="Remove the matrix"
        >
          <title>Remove this matrix</title>
          <rect x={width} y={-4} width={28} height={28} rx={5} />
          <path d={`M${width + 9.5},5.5l9,9m0,-9l-9,9`} className="sg-caret" />
        </g>
      </>
    ),
  };
}
