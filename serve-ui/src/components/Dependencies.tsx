import { useState } from 'react';
import type { Dependencies, positionDependencies } from '../dependencies';
import { inspect, subjectLink } from '../inspection';
import { toggleOverviewMap } from '../store';

function focusAfterSwitch(selector: string) {
  requestAnimationFrame(() =>
    (
      document.querySelector<SVGElement>(selector) ?? document.querySelector<SVGElement>('.ov-control')
    )?.focus({ preventScroll: true }),
  );
}

export function OverviewButton({ x, label }: { x: number; label: string }) {
  return (
    // biome-ignore lint/a11y/useSemanticElements: a canvas control is an SVG group
    <g
      role="button"
      className="ov-control"
      aria-label={label}
      tabIndex={0}
      transform={`translate(${x} 0)`}
      onClick={toggleOverviewMap}
      onKeyDown={(e) => {
        if (e.key === 'Enter' || e.key === ' ') {
          e.preventDefault();
          toggleOverviewMap();
          focusAfterSwitch('.ov-control');
        }
      }}
    >
      <rect className="ov-control-bg" width={98} height={30} rx={6} />
      <text x={49} y={20} textAnchor="middle">
        {label}
      </text>
    </g>
  );
}

type Layout = ReturnType<typeof positionDependencies>;
type Props = { data: Dependencies; layout: Layout; selected?: string; step: number };

export function DependenciesView({ data, layout, selected, step }: Props) {
  const [hover, setHover] = useState<string | null>(null);
  const { headings, positions, columns, width, box } = layout;
  const related = new Set<string>();
  const incoming = new Set(data.edges.map((e) => e.to));
  const outgoing = new Set(data.edges.map((e) => e.from));
  const paths = data.edges.map(({ from, to, check }) => {
    const a = positions.get(from);
    const b = positions.get(to);
    if (!a || !b) return null;
    const match = hover === subjectLink(from) || hover === subjectLink(to);
    if (match) {
      related.add(a.key);
      related.add(b.key);
    }
    const x = a.x + width,
      mid = (x + b.x) / 2;
    return (
      <path
        key={a.key + '-' + b.key}
        className={check ? 'ov-guard' : undefined}
        data-related={match || undefined}
        data-live={(from.kind === 'action' && from.live && to.live) || undefined}
        d={`M${x} ${a.y} C${mid} ${a.y} ${mid} ${b.y} ${b.x} ${b.y}`}
      />
    );
  });
  return (
    <g className="overview dependencies">
      <text className="ov-title" y={21}>
        System overview
      </text>
      <text className="ov-hint" y={49}>
        {data.summary}
        {step >= 0 ? ` · Values at step ${step}` : ''}
      </text>
      <OverviewButton x={box.w - 142} label="Full map" />
      <g className="ov-links" data-hover={hover ? true : undefined}>
        {paths}
      </g>
      {headings.map((h) => (
        <text className="ov-heading" key={h.x + h.label} x={h.x + 9} y={h.y}>
          {h.label}
        </text>
      ))}
      {columns.map((col) =>
        col.rows.map((row) => {
          const pos = positions.get(row);
          if (!pos) return null;
          const id = subjectLink(row);
          const note = col.compact ? undefined : row.note;
          const lines = pos.lines;
          const labelY = 4 - (lines.length - 1) * 8 - (note ? 8 : 0);
          const choose = () => {
            setHover(null);
            if (row.group) {
              const writers = data.edges.filter((e) => e.to === row).map((e) => e.from);
              const [writer] = writers;
              if (writer && writers.length === 1) inspect({ kind: 'action', name: writer.name });
              else toggleOverviewMap();
            } else inspect({ kind: row.kind, name: row.name });
          };
          return (
            // biome-ignore lint/a11y/useSemanticElements: interactive nodes in the SVG share canvas coordinates
            <g
              key={pos.key}
              role="button"
              tabIndex={0}
              aria-label={
                row.group
                  ? `Show all ${row.group.length} outputs including ${row.name}`
                  : `${row.kind} ${row.name}`
              }
              aria-pressed={selected === id}
              transform={`translate(${pos.x} ${pos.y})`}
              className={`ov-item ${row.kind}`}
              data-links={id}
              data-live={row.live || undefined}
              data-focus={hover === id || undefined}
              data-dim={(hover && hover !== id && !related.has(pos.key)) || undefined}
              onPointerEnter={(e) => {
                if (e.pointerType !== 'touch' && !e.buttons) setHover(id);
              }}
              onPointerLeave={() => setHover(null)}
              onFocus={(e) => {
                if (e.target.matches(':focus-visible')) setHover(id);
              }}
              onBlur={() => setHover(null)}
              onClick={choose}
              onKeyDown={(e) => {
                if (e.key === 'Enter' || e.key === ' ') {
                  e.preventDefault();
                  choose();
                  focusAfterSwitch('.dependencies [aria-pressed="true"]');
                }
              }}
            >
              <title>{row.group?.join(', ') ?? row.name + (row.note ? ' · ' + row.note : '')}</title>
              <rect className="ov-band" y={-pos.h / 2} width={width} height={pos.h} rx={7} />
              {incoming.has(row) && <circle r={3.2} />}
              {outgoing.has(row) && <circle cx={width} r={3.2} />}
              <text y={labelY}>
                {lines.map((line, i) => (
                  <tspan key={lines.slice(0, i + 1).join('')} x={11} dy={i ? 16 : 0}>
                    {line}
                  </tspan>
                ))}
              </text>
              {note && (
                <text className="ov-meta" x={11} y={labelY + 16 * lines.length}>
                  {note.length > 22 ? note.slice(0, 21) + '…' : note}
                </text>
              )}
            </g>
          );
        }),
      )}
    </g>
  );
}
