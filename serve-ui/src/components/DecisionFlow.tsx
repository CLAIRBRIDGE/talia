import { useState } from 'react';
import { type Decision, type Dimension, type Pins, matchingRows } from '../decision';
import { setPlayback } from '../playback';
import { update } from '../store/update';
import { count } from '../format';
import { type CanvasFields, currentDecision, currentPath, stepIndex, useApp, viewId } from '../store';
import type { CanvasContent } from './Machines';
import type { Model } from '../types';

const top = 157;
const gap = 41;
const rowGap = 8;
const labelParts = (s: string) => s.split(' + ').map((part, i) => (i ? `+ ${part}` : part));

export function flowLayout(data: Decision) {
  let x = 0;
  const columns = data.stages.flatMap((stage, i) =>
    stage.dimensions.map((field, n) => {
      const width = Math.max(
        108,
        n ? 0 : stage.action.length * 8.6 + 6,
        field.name.length * 7.6 + 12,
        ...field.labels.flatMap((label) => labelParts(label).map((s) => s.length * 7.8 + 32)),
      );
      const offsets = field.labels.map((label) => Math.max(38, 16 + 16 * labelParts(label).length));
      const h = offsets.reduce((a, b) => a + b, 0) + (offsets.length - 1) * rowGap;
      const col = { field, x, width, h, offsets, title: n ? '' : stage.action, number: i + 1 };
      x += width + gap;
      return col;
    }),
  );
  const h = Math.max(340, ...columns.map((c) => c.h));
  const width = Math.max(740, x - gap);
  const positioned = columns.map((col, i) => {
    let y = top + (h - col.h) / 2;
    const nodes = col.offsets.map((height) => {
      const center = y + height / 2;
      y += height + rowGap;
      return { center, height };
    });
    return { ...col, x: col.x + ((width - x + gap) * i) / (columns.length - 1), nodes };
  });
  return { columns: positioned, box: { w: width, h: top + h + 44 } };
}

function withPin(pins: Pins, field: Dimension, code: number) {
  const next = new Map(pins);
  if (code === -1) next.delete(field);
  else next.set(field, code);
  return next;
}

function Input({ field, pins, set }: { field: Dimension; pins: Pins; set: (v: Pins) => void }) {
  return (
    <label>
      {field.name}
      <select
        aria-label={field.name}
        value={pins.get(field) ?? -1}
        onChange={(e) => set(withPin(pins, field, Number(e.target.value)))}
      >
        <option value={-1}>Any</option>
        {field.labels.map((text, i) => (
          <option value={i} key={text}>
            {text}
          </option>
        ))}
      </select>
    </label>
  );
}

function connections(data: Decision, rows: number[]) {
  const fields = data.stages.flatMap((s) => s.dimensions);
  const counts = fields.map((f) => f.labels.map(() => 0));
  const edges = fields.map((f, i) => f.labels.map(() => fields[i + 1]?.labels.map(() => 0) ?? []));
  for (const r of rows) {
    for (const [i, f] of fields.entries()) {
      const a = f.codes[r];
      counts[i][a]++;
      if (fields[i + 1]) edges[i][a][fields[i + 1].codes[r]]++;
    }
  }
  return { edges, counts };
}

const baseline = new WeakMap<Decision, ReturnType<typeof connections>>();
export function decisionContent(s: CanvasFields): CanvasContent {
  const id = viewId(s, 'decision');
  const data = id && currentDecision(s);
  if (!s.model || !data) return { box: null };
  const layout = flowLayout(data);
  return {
    box: layout.box,
    body: <DecisionFlow id={id} key={s.reportId} data={data} model={s.model} layout={layout} />,
  };
}

function DecisionFlow({
  model,
  data,
  layout,
  id,
}: {
  id: number;
  model: Model;
  data: Decision;
  layout: ReturnType<typeof flowLayout>;
}) {
  const pins = useApp((s) => s.decisionPins);
  function set(next: Pins) {
    warn(undefined);
    update({ decisionPins: next });
  }
  const path = useApp(currentPath);
  const playing = useApp((s) => s.playing);
  const loading = useApp((s) => s.loadingExample);
  const example = useApp((s) => s.walk?.example);
  const [problem, warn] = useState<string>();

  const index = useApp(stepIndex);
  const [hover, preview] = useState<{ field: Dimension; code: number } | null>(null);
  const [more, expand] = useState(false);
  const { columns, box } = layout;
  const filtered = hover && !playing ? withPin(pins, hover.field, hover.code) : pins;
  const rows = matchingRows(data, filtered);
  const traces = path[0]
    ? matchingRows(data, new Map(data.inputs.map((f) => [f, f.labels.indexOf(path[0].flat[f.name])])))
    : [];
  const trace = traces.length === 1 && rows.includes(traces[0]) ? traces[0] : undefined;
  const all = baseline.get(data) ?? connections(data, matchingRows(data, new Map()));
  baseline.set(data, all);
  const active = filtered.size ? connections(data, rows) : all;
  const inputs = data.inputs
    .filter((f) => f !== columns[0].field)
    .sort((a, b) => b.labels.length - a.labels.length);
  const extra = inputs.slice(2);
  const additional = extra.filter((f) => pins.has(f));
  const subject = hover?.field ?? Array.from(pins.keys()).at(-1);
  const checks = subject
    ? model.properties.filter((p) => p.reads.some((name) => subject.fields.includes(name)))
    : [];
  const annotation = !rows.length
    ? 'No matching path. Release a selection or reset.'
    : path.length
      ? traces.length > 1
        ? 'Multiple paths share the trace inputs.'
        : trace === undefined
          ? 'The selected trace is outside these filters.'
          : `Blue dots show ${example ? 'one matching example' : 'the selected trace'} through step ${index}.`
      : checks.length
        ? `Checks reading ${subject?.name} · ${checks
            .slice(0, 2)
            .map((p) => p.name)
            .join('  ·  ')}${checks.length > 2 ? `  +${checks.length - 2}` : ''}`
        : 'Hover to preview · Click to pin values across stages';
  const links = columns.slice(0, -1).flatMap((source, i) => {
    const target = columns[i + 1];
    return source.nodes.flatMap(({ center: y }, j) =>
      target.nodes.flatMap(({ center: end }, k) => {
        if (!all.edges[i][j][k]) return [];
        const x = source.x + source.width;
        const mid = (x + target.x) / 2;
        const num = active.edges[i][j][k];
        return [
          <path
            key={JSON.stringify([source.field.name, j, k])}
            data-off={!num || undefined}
            d={`M${x} ${y} C${mid} ${y} ${mid} ${end} ${target.x} ${end}`}
            strokeWidth={num ? 1 + Math.sqrt(num / rows.length) * 3 : 1}
          />,
        ];
      }),
    );
  });
  return (
    <g className="overview decision" data-filtered={filtered.size > 0 || undefined}>
      <text className="ov-title" y={21}>
        Decision flow
      </text>
      <text className="decision-total" x={156} y={20}>
        {count(rows.length)}
        {filtered.size ? ` of ${count(data.total)}` : ''} paths
      </text>
      <foreignObject x={box.w - 302} y={0} width={260} height={33}>
        <div className="decision-actions">
          <button
            type="button"
            disabled={!path.length && !rows.length && !loading}
            onClick={async () => warn(await setPlayback(!playing && !loading))}
          >
            {loading ? 'Cancel' : playing ? 'Pause' : path.length ? 'Play steps' : 'Play example'}
          </button>
          {example && (
            <button type="button" onClick={() => update({ walk: null, step: null })}>
              End
            </button>
          )}
          <button
            type="button"
            onClick={() => {
              set(new Map());
              preview(null);
              expand(false);
            }}
            disabled={!pins.size}
          >
            Reset
          </button>
        </div>
      </foreignObject>
      {/* biome-ignore lint/a11y/useSemanticElements: the close control is drawn in SVG */}
      <g
        className="sg-pick"
        transform={`translate(${box.w - 28} 0)`}
        data-remove-view={id}
        tabIndex={0}
        role="button"
        aria-label="Remove decision flow"
      >
        <title>Remove decision flow</title>
        <rect width={28} height={28} rx={5} />
        <path d="M9.5 9.5l9 9m0-9l-9 9" className="sg-caret" />
      </g>
      <foreignObject x={0} y={42} width={box.w} height={44}>
        <div className="decision-inputs">
          {inputs.slice(0, 2).map((f) => (
            <Input key={f.name} field={f} pins={pins} set={set} />
          ))}
          {extra.length > 0 && (
            <button type="button" aria-expanded={more} onClick={() => expand(!more)}>
              {more ? 'Hide inputs' : 'More inputs'}
              {additional.length ? ` (${additional.length})` : ''}
            </button>
          )}
          {!more && additional.length > 0 && (
            <span>{additional.map((f) => `${f.name} = ${f.labels[pins.get(f) ?? 0]}`).join(' · ')}</span>
          )}
        </div>
      </foreignObject>
      <g className="decision-links">{links}</g>
      {columns.map(({ x, width, field, nodes, title, number }, i) => (
        <g key={field.name}>
          {title && (
            <g
              className="decision-heading"
              data-active={(trace !== undefined && number === index + 1) || undefined}
              transform={`translate(${x},106)`}
            >
              <circle r={10} cx={10} />
              <text x={10} y={4} textAnchor="middle">
                {number}
              </text>
              <text x={28} y={5}>
                {title}
              </text>
            </g>
          )}
          <text className="decision-field" x={x} y={137}>
            {field.name}
          </text>
          {nodes.map(({ center, height }, j) => {
            const label = field.labels[j];
            const matches = active.counts[i][j];
            const picked = pins.get(field) === j;
            const hot = hover?.field === field && hover.code === j;
            return (
              <foreignObject key={label} x={x} y={center - height / 2} width={width} height={height}>
                <button
                  className="decision-node"
                  type="button"
                  aria-label={`${field.name} ${label}`}
                  aria-pressed={picked}
                  data-trace={
                    (trace !== undefined && number <= index + 1 && field.codes[trace] === j) || undefined
                  }
                  data-hot-choice={hot || undefined}
                  data-replaced={(picked && hover?.field === field && !hot) || undefined}
                  data-off={(!matches && !hot && (!picked || hover?.field === field)) || undefined}
                  data-always={matches && matches === rows.length ? 'true' : undefined}
                  title={`${field.name} = ${label} · ${count(matches)} matching paths`}
                  onPointerEnter={(e) => {
                    if (!more && !playing && e.pointerType !== 'touch' && !e.buttons)
                      preview({ field, code: j });
                  }}
                  onPointerLeave={() => preview(null)}
                  onFocus={(e) => {
                    if (e.target.matches(':focus-visible')) preview({ field, code: j });
                  }}
                  onBlur={() => preview(null)}
                  onClick={() => {
                    set(withPin(pins, field, picked ? -1 : j));
                    preview(null);
                    expand(false);
                  }}
                >
                  {labelParts(label).map((line) => (
                    <span key={line}>{line}</span>
                  ))}
                </button>
              </foreignObject>
            );
          })}
        </g>
      ))}
      <foreignObject x={0} y={box.h - 29} width={box.w} height={29}>
        <div className="decision-footer" title={problem ?? annotation}>
          {problem ?? annotation}
        </div>
      </foreignObject>
      {more && (
        <foreignObject x={0} y={84} width={box.w} height={box.h - 84} pointerEvents="none">
          <div className="decision-extra">
            {extra.map((f) => (
              <Input key={f.name} field={f} pins={pins} set={set} />
            ))}
          </div>
        </foreignObject>
      )}
    </g>
  );
}
