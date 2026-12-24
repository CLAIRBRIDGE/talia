import { type ReactNode, useState } from 'react';
import type { Box } from '../camera';
import { wrap } from '../diagram-route';
import { base } from '../grid';
import { actionLink, varLink } from '../hover';
import { dependencies, positionDependencies } from '../dependencies';
import { inspect, subjectLink, subjectOf, checkLink } from '../inspection';
import { DependenciesView, OverviewButton } from './Dependencies';
import { opensOverview, overviewVariables } from '../overview';
import { type CanvasFields, currentIndex, currentPath, currentRun, type PathStep, viewId } from '../store';
import type { Model } from '../types';
import type { CanvasContent } from './Machines';

const ROW = 20;
const HEAD = 40;
const SECTION = 36;
const ACTION = 58;
const GAP = 44;
const LINE = 16;
const checkLines = (name: string) => wrap(name, 26);
const widthOf = (names: string[]) => Math.max(0, ...names.map((name) => name.length)) * 8;

type Kind = 'input' | 'read' | 'write' | 'action' | 'property';
type Item = {
  kind: Kind;
  name: string;
  id: string;
  x: number;
  y: number;
  w: number;
  h: number;
  lines: string[];
  meta?: string;
};
type Link = { from: Item; to: Item; check: boolean };
const identity = (kind: Kind, name: string) =>
  kind === 'action' ? actionLink(name) : kind === 'property' ? checkLink(name) : varLink(name);

/** Reads and writes mirror one another. A variable appearing on both sides has one
    identity, but distinct ports so a read-modify-write is visible in both directions. */
function layout(model: Model) {
  const { inputs, reads, writes } = overviewVariables(model);
  const left = Math.max(140, widthOf([...inputs, ...reads]) + 22);
  const center = Math.max(
    232,
    widthOf(model.actions.map((a) => a.name)) + 36,
    widthOf(model.properties.flatMap((p) => checkLines(p.name))) + 86,
  );
  const right = Math.max(140, widthOf(writes) + 22);
  const middle = left + GAP;
  const end = middle + center + GAP;
  const items: Item[] = [];
  const headings: { label: string; count: number; x: number; y: number }[] = [];
  const links: Link[] = [];
  function column(kind: Kind, label: string, names: string[], x: number, y: number, w: number, step = ROW) {
    const rows = new Map<string, Item>();
    if (names.length) headings.push({ label, count: names.length, x, y: y + 20 });
    let top = y + SECTION;
    names.forEach((name) => {
      const lines = kind === 'property' ? checkLines(name) : [name];
      const h = step + (lines.length - 1) * LINE;
      const row = { kind, name, id: identity(kind, name), x, y: top + h / 2, w, h, lines };
      top += h;
      rows.set(name, row);
      items.push(row);
    });
    return rows;
  }
  const init = column('input', 'Inputs · init', inputs, 0, HEAD, left);
  const readTop = HEAD + (inputs.length ? SECTION + inputs.length * ROW + 12 : 0);
  const before = column('read', 'State read', reads, 0, readTop, left);
  const after = column('write', 'State written', writes, end, HEAD, right);
  const actions = column(
    'action',
    'Actions',
    model.actions.map((a) => a.name),
    middle,
    HEAD,
    center,
    ACTION,
  );
  const checkTop = HEAD + (actions.size ? SECTION + actions.size * ACTION + 16 : 0);
  const checks = column(
    'property',
    'Checks',
    model.properties.map((p) => p.name),
    middle,
    checkTop,
    center,
    ROW + 4,
  );
  for (const a of model.actions) {
    const action = actions.get(a.name);
    if (!action) continue;
    action.meta = `${a.reads.length} read · ${a.writes.length} written`;
    for (const name of a.reads) {
      const from = before.get(name) ?? init.get(name);
      if (from) links.push({ from, to: action, check: false });
    }
    for (const name of a.writes) {
      const to = after.get(name);
      if (to) links.push({ from: action, to, check: false });
    }
  }
  for (const p of model.properties) {
    const check = checks.get(p.name);
    if (!check) continue;
    check.meta = p.kind;
    for (const name of p.reads) {
      const input = init.get(name);
      const state = after.get(name);
      if (input) links.push({ from: input, to: check, check: true });
      if (state) links.push({ from: check, to: state, check: true });
    }
  }
  const box = {
    w: end + right,
    h:
      Math.max(
        readTop + SECTION + reads.length * ROW,
        checkTop + SECTION + [...checks.values()].reduce((sum, c) => sum + c.h, 0),
        HEAD + SECTION + writes.length * ROW,
      ) + 8,
  };
  return { box, items, headings, links };
}

type Diagram = ReturnType<typeof layout>;

function Overview({
  diagram,
  step,
  selected,
  focused,
}: {
  diagram: Diagram;
  step?: PathStep;
  selected?: string;
  focused: boolean;
}) {
  const [hover, setHover] = useState<string | null>(null);
  const focus = hover ?? selected;
  const { items, headings, links } = diagram;
  const changed = new Set(step?.action ? step.changes.map((c) => base(c.path)) : []);
  const related = new Set<Item>();
  let readers = 0;
  let writers = 0;
  let guards = 0;
  const paths = links.flatMap(({ from, to, check }) => {
    const match = from.id === focus || to.id === focus;
    if (match) {
      if (check) guards++;
      else if (to.kind === 'action') readers++;
      else writers++;
      related.add(from);
      related.add(to);
    }
    if (focus ? !match : check) return [];
    const x = from.x + from.w;
    const mid = x + GAP / 2;
    return (
      <path
        key={`${from.kind}:${from.id}:${to.kind}:${to.id}`}
        className={check ? 'ov-guard' : undefined}
        d={`M${x} ${from.y} C${mid} ${from.y} ${mid} ${to.y} ${to.x} ${to.y}`}
      />
    );
  });
  const hint = focus?.startsWith('var:')
    ? `${readers} reader${readers === 1 ? '' : 's'} · ${writers} writer${writers === 1 ? '' : 's'} · ${guards} check${guards === 1 ? '' : 's'}`
    : selected
      ? 'Click again or press Esc to release'
      : 'Hover to follow connections · Click to pin';
  return (
    <g className="overview">
      <text className="ov-title" y={17}>
        System overview
      </text>
      <text className="ov-hint" x={166} y={16}>
        {hint}
      </text>
      {focused && <OverviewButton x={diagram.box.w - 142} label="Focus" />}
      <g className={`ov-links${focus ? ' focused' : ''}`}>{paths}</g>
      {headings.map(({ label, count, x, y }) => (
        <text key={label} x={x + 8} y={y} className="ov-heading">
          {label}
          <tspan dx={8}>{count}</tspan>
        </text>
      ))}
      {!items.length && (
        <text className="ov-hint" y={HEAD + 24}>
          No actions, state or checks in this model.
        </text>
      )}
      {items.map((item) => {
        const { kind, name, id, x, y, w, meta } = item;
        const action = kind === 'action';
        const property = kind === 'property';
        const toggle = () => {
          setHover(null);
          inspect({ kind: action ? 'action' : property ? 'property' : 'variable', name });
        };
        const live = action ? step?.action === name : kind === 'write' && changed.has(name);
        const muted = focus && focus !== id && !related.has(item);
        const h = action ? ACTION - 8 : item.h;
        const role = { action: 'Action', property: meta, read: 'Read', write: 'Write', input: 'Input' }[kind];
        return (
          // biome-ignore lint/a11y/useSemanticElements: an SVG group cannot be an HTML button
          <g
            key={`${kind}:${name}`}
            transform={`translate(${x} ${y})`}
            className={`ov-item ${kind}`}
            data-links={id}
            data-ov={kind}
            data-live={live || undefined}
            data-dim={muted || undefined}
            data-focus={focus === id || undefined}
            role="button"
            tabIndex={0}
            aria-pressed={selected === id}
            aria-label={`${role} ${name}`}
            onPointerEnter={(e) => {
              if (e.pointerType !== 'touch' && !e.buttons) setHover(id);
            }}
            onPointerLeave={() => setHover(null)}
            onFocus={(e) => {
              if (e.target.matches(':focus-visible')) setHover(id);
            }}
            onBlur={() => setHover(null)}
            onClick={() => toggle()}
            onKeyDown={(e) => {
              if (e.key === 'Enter' || e.key === ' ') {
                e.preventDefault();
                toggle();
              }
            }}
          >
            <rect className="ov-band" y={-h / 2} width={w} height={h} rx={action ? 8 : 4} />
            {!(action || property) && <circle cx={kind === 'write' ? 0 : w} r={3.2} />}
            <text
              x={action ? 14 : kind === 'write' ? 12 : 8}
              y={action ? -3 : 4 - ((item.lines.length - 1) * LINE) / 2}
            >
              {item.lines.length === 1
                ? name
                : item.lines.map((line, i) => (
                    <tspan key={item.lines.slice(0, i + 1).join('')} x={8} dy={i ? LINE : 0}>
                      {line}
                    </tspan>
                  ))}
            </text>
            {meta && (
              <text
                className="ov-meta"
                x={action ? 14 : w - 8}
                y={action ? 14 : 4}
                textAnchor={action ? 'start' : 'end'}
              >
                {meta}
              </text>
            )}
          </g>
        );
      })}
    </g>
  );
}

export function overviewContent(s: CanvasFields, phone: boolean): CanvasContent {
  const id = viewId(s, 'overview');
  if (!id || !s.model) return { box: null };
  const path = currentPath(s);
  const index = currentIndex(s, path);
  const run = currentRun(s);
  const step = !s.walk && run && run.gen !== s.gen ? undefined : path[index];
  const subject = subjectOf(s);
  const view = s.views[id - 1];
  const focused =
    opensOverview(s.model) &&
    s.model.properties.length + s.model.actions.length + overviewVariables(s.model).writes.length > 12;
  let box: Box;
  let content: ReactNode;
  if (focused && view?.kind === 'overview' && !view.full) {
    const data = dependencies(s.model, subject, step, path[index - 1]?.flat);
    const positions = positionDependencies(data, phone);
    box = positions.box;
    const selected = subject && subjectLink(subject);
    content = (
      <DependenciesView
        key={selected ?? 'system'}
        data={data}
        layout={positions}
        selected={selected}
        step={step ? index : -1}
      />
    );
  } else {
    const diagram = layout(s.model);
    box = diagram.box;
    content = (
      <Overview
        key={s.gen}
        diagram={diagram}
        step={step}
        selected={s.selection && subject ? subjectLink(subject) : undefined}
        focused={focused}
      />
    );
  }
  return {
    box,
    body: (
      <>
        {content}
        {/* biome-ignore lint/a11y/useSemanticElements: an SVG group cannot be an HTML button */}
        <g
          className="sg-pick"
          transform={`translate(${box.w - 28} 0)`}
          data-remove-view={id}
          tabIndex={0}
          role="button"
          aria-label="Remove system overview"
        >
          <title>Remove system overview</title>
          <rect width={28} height={28} rx={5} />
          <path d="M9.5 9.5l9 9m0-9l-9 9" className="sg-caret" />
        </g>
      </>
    ),
  };
}
