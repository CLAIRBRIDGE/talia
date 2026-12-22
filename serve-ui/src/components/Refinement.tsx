// Refinement canvas sheet (`Add view -> Refinement`): renders `POST /api/refinement` responses.
import { useEffect, useId, useRef, useState } from 'react';
import { count } from '../format';
import {
  type CollapsedConcreteEdge,
  checkStateOf,
  computeRefinementConcreteGeoms,
  computeRefinementLeftCrossings,
  crossingArc,
  formatActionCounts,
  formatBytes,
  formatMappedKey,
  formatMapsLines,
  isOmitted,
  layoutRefinement,
  MAX_DRAWN_BANDS,
  MAX_DRAWN_STATES,
  omittedSentence,
  type RefinementLayout,
  resolveRefinementLabels,
  resolveRefinementLeftLabels,
  shortAction,
} from '../refinement';
import {
  type CanvasFields,
  currentReport,
  currentRun,
  type RefinementEntry,
  refinementEntryOf,
  runCheck,
  selectJob,
  setScenario,
} from '../store';
import { selectClaimOutcome } from '../temporal';
import type { RefinementCrossing, RefinesClause } from '../types';
import { useSheetReadout } from '../sheetReadout';
import type { CanvasContent } from './Machines';

const SHEET_GAP = 48;
const EMPTY_W = 540;
const EMPTY_H = 128;

type Focus =
  | { kind: 'group'; index: number }
  | { kind: 'state'; id: number }
  | { kind: 'edge'; key: string }
  | null;

export { crossingArc };

function wrapReadoutLines(text: string, maxChars: number): string[] {
  if (text.length <= maxChars) return [text];
  const words = text.split(' ');
  const lines: string[] = [];
  let line = '';
  for (const word of words) {
    const next = line ? `${line} ${word}` : word;
    if (line && next.length > maxChars) {
      lines.push(line);
      line = word;
    } else {
      line = next;
    }
  }
  if (line) lines.push(line);
  return lines;
}

function RefinementBodySvg({
  layout,
  readoutSource,
  y,
  markerBase,
}: {
  layout: RefinementLayout;
  readoutSource: string;
  y: number;
  markerBase: string;
}) {
  const [hovered, setHovered] = useState<Focus>(null);
  const [pinned, setPinned] = useState<Focus>(null);
  const bodyRef = useRef<SVGGElement>(null);

  useEffect(() => {
    if (!pinned) return;
    const onKey = (ev: KeyboardEvent) => {
      if (ev.key === 'Escape') {
        setPinned(null);
        setHovered(null);
      }
    };
    const onDocClick = (ev: MouseEvent) => {
      const target = ev.target as Element | null;
      if (target && !target.closest('#canvas')) return;
      if (target?.closest('.phone-readout, .phone-jump')) return;
      setPinned(null);
      setHovered(null);
    };
    window.addEventListener('keydown', onKey);
    window.addEventListener('click', onDocClick);
    return () => {
      window.removeEventListener('keydown', onKey);
      window.removeEventListener('click', onDocClick);
    };
  }, [pinned]);

  const active = hovered ?? pinned;
  const stateById = new Map(layout.states.map((st) => [st.id, st]));
  const edgeByKey = new Map(layout.concreteEdges.map((e) => [e.key, e]));
  const activeEdge = active?.kind === 'edge' ? (edgeByKey.get(active.key) ?? null) : null;
  const activeGroup: number | null =
    active?.kind === 'group'
      ? active.index
      : active?.kind === 'state'
        ? (stateById.get(active.id)?.group ?? null)
        : activeEdge
          ? activeEdge.fromGroup
          : null;
  const activeStateId = active?.kind === 'state' ? active.id : null;

  const toggleGroup = (index: number) =>
    setPinned((p) => (p?.kind === 'group' && p.index === index ? null : { kind: 'group', index }));
  const toggleState = (id: number) =>
    setPinned((p) => (p?.kind === 'state' && p.id === id ? null : { kind: 'state', id }));
  const toggleEdge = (key: string) =>
    setPinned((p) => (p?.kind === 'edge' && p.key === key ? null : { kind: 'edge', key }));

  const outEdgesByFrom = new Map<number, string[]>();
  for (const e of layout.concreteEdges) {
    const list = outEdgesByFrom.get(e.from) ?? [];
    list.push(e.key);
    outEdgesByFrom.set(e.from, list);
  }
  const focusRefEdge = (key: string) => {
    const el = bodyRef.current?.querySelector<SVGElement>(`[data-ref-edge="${CSS.escape(key)}"]`);
    el?.focus();
  };
  const focusRefState = (id: number) => {
    const el = bodyRef.current?.querySelector<SVGElement>(`[data-ref-state="${id}"]`);
    el?.focus();
  };

  const leftCrossings = computeRefinementLeftCrossings(layout);
  const leftCrossingLabels = resolveRefinementLeftLabels(layout, leftCrossings);
  const routedConcrete = layout.mode === 'detailed' ? computeRefinementConcreteGeoms(layout) : [];
  // Draw allowed crossings first, error crossings second, and forbidden (red) crossings last so failures stay visible on top.
  const orderedConcrete = [...routedConcrete].sort((a, b) => {
    const rank = (e: CollapsedConcreteEdge) =>
      e.stepState === 'forbidden' ? 2 : e.stepState === 'error' ? 1 : 0;
    return rank(a.edge) - rank(b.edge);
  });
  const placedLabels =
    layout.mode === 'detailed' ? resolveRefinementLabels(layout, routedConcrete) : new Map();
  const focusEdgeKeys =
    layout.mode === 'detailed' && activeEdge?.internal
      ? new Set([activeEdge.key])
      : layout.mode === 'detailed' && activeStateId !== null
        ? new Set(
            routedConcrete
              .filter(
                ({ edge }) => edge.internal && (edge.from === activeStateId || edge.to === activeStateId),
              )
              .map(({ edge }) => edge.key),
          )
        : null;
  const shownLabels =
    focusEdgeKeys && focusEdgeKeys.size > 0
      ? resolveRefinementLabels(layout, routedConcrete, focusEdgeKeys)
      : placedLabels;
  const totalInternalCount =
    layout.mode === 'detailed' ? routedConcrete.filter(({ edge }) => edge.internal).length : 0;
  const hiddenInternalCount = Math.max(0, totalInternalCount - placedLabels.size);

  const isCrossingLit = (c: RefinementCrossing) => {
    if (!active) return true;
    if (activeEdge) {
      return !activeEdge.internal && activeEdge.fromGroup === c.from && activeEdge.toGroup === c.to;
    }
    if (activeStateId !== null) {
      return layout.concreteEdges.some(
        (e) => !e.internal && e.from === activeStateId && e.fromGroup === c.from && e.toGroup === c.to,
      );
    }
    return c.from === activeGroup || c.to === activeGroup;
  };

  const isConcreteEdgeLit = (e: CollapsedConcreteEdge) => {
    if (!active) return false;
    if (activeEdge) return e.key === activeEdge.key;
    if (activeStateId !== null) return e.from === activeStateId;
    return e.fromGroup === activeGroup || e.toGroup === activeGroup;
  };

  const selectedState = activeStateId !== null ? stateById.get(activeStateId) : null;
  const selectedGroup = activeGroup !== null ? layout.groups[activeGroup] : null;
  const selectedInternal = activeGroup !== null ? layout.internalByGroup.get(activeGroup) : null;

  const readout = activeEdge
    ? (() => {
        const fromSt = stateById.get(activeEdge.from);
        const toSt = stateById.get(activeEdge.to);
        const fromLbl = fromSt?.fullLabel ?? `#${activeEdge.from}`;
        const toLbl = toSt?.fullLabel ?? `#${activeEdge.to}`;
        const acts = activeEdge.actions.map(shortAction).join(', ');
        if (activeEdge.internal) {
          const grpLbl = layout.groups[activeEdge.fromGroup]?.fullLabel ?? `#${activeEdge.fromGroup}`;
          return `${fromLbl} → ${toLbl} — ${acts} (internal in ${grpLbl})`;
        }
        const fromGrp = layout.groups[activeEdge.fromGroup]?.fullLabel ?? `#${activeEdge.fromGroup}`;
        const toGrp = layout.groups[activeEdge.toGroup]?.fullLabel ?? `#${activeEdge.toGroup}`;
        const status =
          activeEdge.stepState === 'forbidden'
            ? ' [not a reference step]'
            : activeEdge.stepState === 'error'
              ? ` [step check error${activeEdge.stepError ? `: ${activeEdge.stepError}` : ''}]`
              : '';
        return `${fromLbl} → ${toLbl} — ${acts} (${fromGrp} → ${toGrp})${status}`;
      })()
    : selectedState
      ? (() => {
          const out = layout.concreteEdges.filter((e) => e.from === selectedState.id);
          const groupLbl = layout.groups[selectedState.group]?.fullLabel ?? `#${selectedState.group}`;
          const initNote =
            selectedState.referenceInit === 'forbidden'
              ? ' [fails init]'
              : selectedState.referenceInit === 'error'
                ? ` [init error${selectedState.referenceInitError ? `: ${selectedState.referenceInitError}` : ''}]`
                : '';
          const summary = out
            .map((e) => {
              const act = e.actions.map(shortAction).join('/');
              if (e.internal) return `${act} (internal)`;
              const toLbl = layout.groups[e.toGroup]?.fullLabel ?? `#${e.toGroup}`;
              const tag =
                e.stepState === 'forbidden'
                  ? ' [fails]'
                  : e.stepState === 'error'
                    ? ` [error${e.stepError ? `: ${e.stepError}` : ''}]`
                    : '';
              return `${act} → ${toLbl}${tag}`;
            })
            .join('; ');
          return `${selectedState.fullLabel}${initNote} maps to ${groupLbl}${summary ? ` — ${summary}` : ''}`;
        })()
      : selectedGroup
        ? (() => {
            const intText = selectedInternal
              ? `internal: ${formatActionCounts(selectedInternal.actions)}`
              : 'no internal steps';
            return `${layout.groupHeader ? `${layout.groupHeader} = ` : ''}${selectedGroup.fullLabel}: ${count(selectedGroup.count)} concrete ${selectedGroup.count === 1 ? 'state' : 'states'} (${intText})`;
          })()
        : hiddenInternalCount > 0
          ? `Labels of ${hiddenInternalCount} of ${totalInternalCount} internal steps are hidden — hover or click a state to inspect.`
          : 'Hover or click a group or state to inspect how concrete states collapse.';

  useSheetReadout(readoutSource, active ? readout : null);
  const readoutLines = wrapReadoutLines(readout, Math.max(76, Math.floor(layout.bodyW / 6.2)));
  const legendY = 18 + (readoutLines.length - 1) * 14 + 16;

  const hasBadCrossing = layout.crossings.some((c) => checkStateOf(c.reference_step) === 'forbidden');
  const hasErrCrossing = layout.crossings.some((c) => checkStateOf(c.reference_step) === 'error');

  return (
    <g ref={bodyRef} transform={`translate(0, ${y})`}>
      <defs>
        <marker
          id={`${markerBase}-ok`}
          viewBox="0 0 10 8"
          refX="8"
          refY="4"
          markerWidth="6"
          markerHeight="6"
          orient="auto"
        >
          <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--ink-2)" />
        </marker>
        <marker
          id={`${markerBase}-bad`}
          viewBox="0 0 10 8"
          refX="8"
          refY="4"
          markerWidth="6.5"
          markerHeight="6.5"
          orient="auto"
        >
          <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--violation)" />
        </marker>
        <marker
          id={`${markerBase}-err`}
          viewBox="0 0 10 8"
          refX="8"
          refY="4"
          markerWidth="6.5"
          markerHeight="6.5"
          orient="auto"
        >
          <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--mark-ink)" />
        </marker>
        <marker
          id={`${markerBase}-int`}
          viewBox="0 0 10 8"
          refX="8"
          refY="4"
          markerWidth="6"
          markerHeight="6"
          orient="auto"
        >
          <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--code-type)" />
        </marker>
      </defs>

      {/* Column headers */}
      <text x={0} y={-8} fontSize="11.5" fontFamily="var(--sans)" fontWeight="600" fill="var(--ink-2)">
        {layout.groupHeader ? `Mapped states reached (${layout.groupHeader})` : 'Mapped states reached'}
      </text>
      <text
        x={layout.rightX}
        y={-8}
        fontSize="11.5"
        fontFamily="var(--sans)"
        fontWeight="600"
        fill="var(--ink-2)"
      >
        {layout.mode === 'detailed' ? 'Concrete states by mapped group' : 'Concrete states per group'}
      </text>

      {/* Vertical divider between left and right panels */}
      <line
        x1={layout.leftW + 10}
        y1={0}
        x2={layout.leftW + 10}
        y2={layout.bodyH}
        stroke="var(--rule)"
        strokeWidth="1"
      />

      {/* Left panel: quotient crossings (draw allowed first, error second, forbidden on top; labels render above arcs and boxes) */}
      {leftCrossings.map(({ key, c, idx, stepState, geom }) => {
        const from = layout.groups[c.from];
        const to = layout.groups[c.to];
        if (!from || !to) return null;
        const lit = isCrossingLit(c);
        const stepError = layout.crossingErrorByIndex.get(idx);
        const bad = stepState === 'forbidden';
        const err = stepState === 'error';
        const stroke = bad ? 'var(--violation)' : err ? 'var(--mark-ink)' : 'var(--ink-2)';
        const marker = bad ? 'bad' : err ? 'err' : 'ok';
        const statusDesc = bad
          ? 'not a reference step'
          : err
            ? `step check error${stepError ? `: ${stepError}` : ''}`
            : 'matches reference step';
        return (
          <g key={key} opacity={lit ? 1 : 0.22}>
            <title>{`${from.label} → ${to.label}: ${formatActionCounts(c.actions, 8)} (${statusDesc})`}</title>
            <path
              d={geom.d}
              fill="none"
              stroke={stroke}
              strokeWidth={bad || err ? 1.7 : active && lit ? 1.5 : 1.15}
              markerEnd={`url(#${markerBase}-${marker})`}
            />
          </g>
        );
      })}

      {/* Left panel: mapped group nodes (neutral colour; never green for a group) */}
      {layout.groups.map((g) => {
        const selected = activeGroup === g.index;
        const lit = activeGroup === null || selected;
        const initBad = g.initialFailed > 0;
        const initErr = !initBad && g.initialError > 0;
        const initTone = initBad ? 'var(--violation)' : initErr ? 'var(--mark-ink)' : 'var(--ink-2)';
        const initMarker = initBad ? 'bad' : initErr ? 'err' : 'ok';
        const leftEdge = g.x - g.w / 2;
        return (
          // biome-ignore lint/a11y/useSemanticElements: SVG group acts as interactive node; <button> cannot sit inside SVG
          <g
            key={`grp-${g.index}`}
            className="ref-group"
            role="button"
            tabIndex={0}
            aria-pressed={selected}
            aria-label={`Mapped state ${g.label}, ${g.count} concrete states`}
            style={{ cursor: 'pointer' }}
            opacity={lit ? 1 : 0.35}
            onMouseEnter={() => setHovered({ kind: 'group', index: g.index })}
            onMouseLeave={() => setHovered(null)}
            onClick={(ev) => {
              ev.stopPropagation();
              toggleGroup(g.index);
            }}
            onKeyDown={(ev) => {
              if (ev.key === 'Enter' || ev.key === ' ') {
                ev.preventDefault();
                ev.stopPropagation();
                toggleGroup(g.index);
              }
            }}
          >
            <title>
              {`${g.label} (${g.count} concrete states${g.initial ? `, ${g.initial} initial` : ''}${initBad ? `, ${g.initialFailed} failing init` : ''}${g.initialError > 0 ? `, ${g.initialError} init check error` : ''})`}
            </title>
            {g.initial > 0 && (
              <g>
                <circle cx={leftEdge - 24} cy={g.y} r="3" fill={initTone} />
                <line
                  x1={leftEdge - 21}
                  y1={g.y}
                  x2={leftEdge - 3}
                  y2={g.y}
                  stroke={initTone}
                  strokeWidth="1.2"
                  markerEnd={`url(#${markerBase}-${initMarker})`}
                />
                {(initBad || g.initialError > 0) && (
                  <text
                    x={leftEdge - 28}
                    y={g.y - 7}
                    textAnchor="end"
                    fontSize="11"
                    fontFamily="var(--sans)"
                    fill={initTone}
                  >
                    {initBad && g.initialError > 0 ? '✗/? init' : initBad ? '✗ init' : '? init'}
                  </text>
                )}
              </g>
            )}
            <rect
              x={leftEdge}
              y={g.y - g.h / 2}
              width={g.w}
              height={g.h}
              fill={initBad ? 'var(--violation-soft)' : 'var(--surface)'}
              stroke={
                initBad
                  ? 'var(--violation)'
                  : initErr
                    ? 'var(--mark-ink)'
                    : selected
                      ? 'var(--ink)'
                      : 'var(--ink-2)'
              }
              strokeWidth={selected || initBad || initErr ? 1.65 : 1.15}
            />
            <text
              x={g.x}
              y={g.y + 4}
              textAnchor="middle"
              fontSize="11.5"
              fontWeight={selected ? 600 : 500}
              fontFamily="var(--mono)"
              fill={initBad ? 'var(--violation)' : initErr ? 'var(--mark-ink)' : 'var(--ink)'}
            >
              {g.label}
            </text>
          </g>
        );
      })}

      {/* Left panel: crossing labels placed clear of every arc and group box via shared label placer */}
      {leftCrossings.map(({ key, c, stepState, label }) => {
        const placed = leftCrossingLabels.get(key);
        if (!placed) return null;
        const lit = isCrossingLit(c);
        const bad = stepState === 'forbidden';
        const err = stepState === 'error';
        const stroke = bad ? 'var(--violation)' : err ? 'var(--mark-ink)' : 'var(--ink-2)';
        return (
          <text
            key={`lbl-${key}`}
            className="ref-cross-label"
            data-ref-cross-label={key}
            x={placed.lx}
            y={placed.ly}
            textAnchor={placed.anchor}
            fontSize="11"
            fontFamily="var(--mono)"
            fill={stroke}
            opacity={lit ? 1 : 0.22}
            style={{ pointerEvents: 'none' }}
          >
            {label}
          </text>
        );
      })}

      {/* Right panel: bands (solid 1px border — dashed is reserved strictly for internal steps) */}
      {layout.bands.map((band) => {
        const selected = activeGroup === band.index;
        const dimmed = activeGroup !== null && !selected;
        const initBad = band.initialFailed > 0;
        const initErr = !initBad && band.initialError > 0;
        return (
          // biome-ignore lint/a11y/useSemanticElements: SVG band acts as interactive region; <button> cannot sit inside SVG
          <g
            key={`band-${band.index}`}
            className="ref-band"
            role="button"
            tabIndex={0}
            aria-pressed={selected}
            aria-label={`Band for mapped state ${band.label}`}
            style={{ cursor: 'pointer' }}
            opacity={dimmed ? 0.35 : 1}
            onMouseEnter={() => setHovered({ kind: 'group', index: band.index })}
            onMouseLeave={() => setHovered(null)}
            onClick={(ev) => {
              ev.stopPropagation();
              toggleGroup(band.index);
            }}
            onKeyDown={(ev) => {
              if (ev.key === 'Enter' || ev.key === ' ') {
                ev.preventDefault();
                ev.stopPropagation();
                toggleGroup(band.index);
              }
            }}
          >
            <rect
              x={band.x}
              y={band.y}
              width={band.w}
              height={band.h}
              fill="var(--paper)"
              stroke={
                initBad
                  ? 'var(--violation)'
                  : initErr
                    ? 'var(--mark-ink)'
                    : selected
                      ? 'var(--ink)'
                      : 'var(--rule-strong)'
              }
              strokeWidth={selected ? 1.4 : 1}
            />
            <text
              x={band.x + 10}
              y={band.y + 15}
              fontSize="11"
              fontFamily="var(--mono)"
              fill={initBad ? 'var(--violation)' : initErr ? 'var(--mark-ink)' : 'var(--muted)'}
            >
              {`maps → ${band.label}`}
            </text>
            <text
              x={band.x + band.w - 10}
              y={band.y + 15}
              textAnchor="end"
              fontSize="11"
              fontFamily="var(--sans)"
              fill="var(--muted)"
            >
              {`${count(band.count)} ${band.count === 1 ? 'state' : 'states'}`}
            </text>

            {/* Summary / counts mode details inside the band */}
            {layout.mode === 'summary' && (
              <g>
                <text
                  x={band.x + 10}
                  y={band.y + 37}
                  fontSize="11"
                  fontFamily="var(--mono)"
                  fill="var(--ink-2)"
                >
                  {band.internal
                    ? `internal (${count(band.internal.count)}): ${formatActionCounts(band.internal.actions, 3)}`
                    : 'no internal steps'}
                </text>
                {band.initial > 0 && (
                  <text
                    x={band.x + band.w - 10}
                    y={band.y + 37}
                    textAnchor="end"
                    fontSize="11"
                    fontFamily="var(--sans)"
                    fill={initBad ? 'var(--violation)' : initErr ? 'var(--mark-ink)' : 'var(--muted)'}
                  >
                    {initBad && band.initialError > 0
                      ? `${count(band.initial)} initial (${count(band.initialFailed)} fail, ${count(band.initialError)} error)`
                      : initBad
                        ? `${count(band.initial)} initial (${count(band.initialFailed)} fail init)`
                        : initErr
                          ? `${count(band.initial)} initial (${count(band.initialError)} init error)`
                          : `${count(band.initial)} initial`}
                  </text>
                )}
              </g>
            )}
          </g>
        );
      })}

      {/* Right panel (detailed mode): concrete internal and crossing edges routed clear of every state box */}
      {layout.mode === 'detailed' &&
        orderedConcrete.map(({ edge, geom }) => {
          const bad = edge.stepState === 'forbidden';
          const err = edge.stepState === 'error';
          const lit = isConcreteEdgeLit(edge);
          const edgeFocused = activeEdge?.key === edge.key;
          const opacity = active ? (lit ? 1 : 0.14) : bad || err ? 0.95 : edge.internal ? 0.8 : 0.48;
          const stroke = bad
            ? 'var(--violation)'
            : err
              ? 'var(--mark-ink)'
              : edge.internal
                ? 'var(--code-type)'
                : 'var(--ink-2)';
          const marker = bad ? 'bad' : err ? 'err' : edge.internal ? 'int' : 'ok';
          const fromLbl = stateById.get(edge.from)?.fullLabel ?? `#${edge.from}`;
          const toLbl = stateById.get(edge.to)?.fullLabel ?? `#${edge.to}`;
          const actText = edge.actions.map(shortAction).join(', ');
          return (
            // biome-ignore lint/a11y/useSemanticElements: SVG edge acts as interactive button; <button> cannot sit inside SVG
            <g
              key={edge.key}
              className="ref-edge"
              data-ref-edge={edge.key}
              data-lit={lit ? '1' : '0'}
              role="button"
              tabIndex={-1}
              aria-pressed={pinned?.kind === 'edge' && pinned.key === edge.key}
              aria-label={`${fromLbl} to ${toLbl}: ${actText}`}
              style={{ cursor: 'pointer' }}
              opacity={opacity}
              onMouseEnter={() => setHovered({ kind: 'edge', key: edge.key })}
              onMouseLeave={() => setHovered(null)}
              onFocus={() => setHovered({ kind: 'edge', key: edge.key })}
              onBlur={() => setHovered(null)}
              onClick={(ev) => {
                ev.stopPropagation();
                toggleEdge(edge.key);
              }}
              onKeyDown={(ev) => {
                if (ev.key === 'Enter' || ev.key === ' ') {
                  ev.preventDefault();
                  ev.stopPropagation();
                  toggleEdge(edge.key);
                } else if (ev.key === 'ArrowRight' || ev.key === 'ArrowDown') {
                  const siblings = outEdgesByFrom.get(edge.from) ?? [];
                  if (siblings.length > 0) {
                    ev.preventDefault();
                    ev.stopPropagation();
                    const idx = siblings.indexOf(edge.key);
                    focusRefEdge(siblings[(idx + 1) % siblings.length] as string);
                  }
                } else if (ev.key === 'ArrowLeft' || ev.key === 'ArrowUp') {
                  const siblings = outEdgesByFrom.get(edge.from) ?? [];
                  if (siblings.length > 0) {
                    ev.preventDefault();
                    ev.stopPropagation();
                    const idx = siblings.indexOf(edge.key);
                    focusRefEdge(siblings[(idx - 1 + siblings.length) % siblings.length] as string);
                  }
                } else if (ev.key === 'Home' || ev.key === 'Backspace' || ev.key === 'Escape') {
                  ev.preventDefault();
                  ev.stopPropagation();
                  if (ev.key === 'Escape') {
                    setPinned(null);
                    setHovered(null);
                  }
                  focusRefState(edge.from);
                }
              }}
            >
              <title>
                {`${fromLbl} → ${toLbl} (${actText})${err ? ` — step check error${edge.stepError ? `: ${edge.stepError}` : ''}` : ''}`}
              </title>
              <path d={geom.d} fill="none" stroke="transparent" strokeWidth={8} />
              <path className="ref-edge-focus" d={geom.d} />
              <path
                className="ref-edge-line"
                d={geom.d}
                fill="none"
                stroke={stroke}
                strokeWidth={edgeFocused ? 2.1 : bad || err ? 1.7 : active && lit ? 1.5 : 1.1}
                strokeDasharray={edge.internal ? '3 2.5' : undefined}
                markerEnd={`url(#${markerBase}-${marker})`}
              />
            </g>
          );
        })}

      {/* Right panel (detailed mode): concrete state boxes */}
      {layout.mode === 'detailed' &&
        layout.states.map((st) => {
          const selected = activeStateId === st.id;
          const onActiveEdge = Boolean(activeEdge && (st.id === activeEdge.from || st.id === activeEdge.to));
          const lit =
            !active ||
            (active.kind === 'group' && st.group === active.index) ||
            onActiveEdge ||
            (active.kind === 'state' &&
              (st.id === active.id ||
                layout.concreteEdges.some((e) => e.from === active.id && e.to === st.id)));
          const initBad = st.initial && st.referenceInit === 'forbidden';
          const initErr = st.initial && st.referenceInit === 'error';
          const initTone = initBad ? 'var(--violation)' : initErr ? 'var(--mark-ink)' : 'var(--ink)';
          const initMarker = initBad ? 'bad' : initErr ? 'err' : 'ok';
          const leftEdge = st.x - st.w / 2;
          return (
            // biome-ignore lint/a11y/useSemanticElements: SVG state node acts as button; <button> cannot sit inside SVG
            <g
              key={`st-${st.id}`}
              className="ref-state"
              data-ref-state={st.id}
              role="button"
              tabIndex={0}
              aria-pressed={pinned?.kind === 'state' && pinned.id === st.id}
              aria-label={`State ${st.fullLabel}`}
              style={{ cursor: 'pointer' }}
              opacity={lit ? 1 : 0.28}
              onMouseEnter={() => setHovered({ kind: 'state', id: st.id })}
              onMouseLeave={() => setHovered(null)}
              onClick={(ev) => {
                ev.stopPropagation();
                toggleState(st.id);
              }}
              onKeyDown={(ev) => {
                if (ev.key === 'Enter' || ev.key === ' ') {
                  ev.preventDefault();
                  ev.stopPropagation();
                  toggleState(st.id);
                } else if (ev.key === 'ArrowRight' || ev.key === 'ArrowDown') {
                  const outgoing = outEdgesByFrom.get(st.id) ?? [];
                  if (outgoing.length > 0) {
                    ev.preventDefault();
                    ev.stopPropagation();
                    focusRefEdge(outgoing[0] as string);
                  }
                } else if (ev.key === 'Escape') {
                  ev.preventDefault();
                  ev.stopPropagation();
                  setPinned(null);
                  setHovered(null);
                }
              }}
            >
              <title>
                {`${st.fullLabel}${st.initial ? ' (initial)' : ''}${initBad ? ' — fails reference init' : initErr ? ` — init check error${st.referenceInitError ? `: ${st.referenceInitError}` : ''}` : ''}`}
              </title>
              {st.initial && (
                <g>
                  <circle cx={leftEdge - 14} cy={st.y} r="2.6" fill={initTone} />
                  <line
                    x1={leftEdge - 11.5}
                    y1={st.y}
                    x2={leftEdge - 2.5}
                    y2={st.y}
                    stroke={initTone}
                    strokeWidth="1.15"
                    markerEnd={`url(#${markerBase}-${initMarker})`}
                  />
                </g>
              )}
              <rect
                x={leftEdge}
                y={st.y - st.h / 2}
                width={st.w}
                height={st.h}
                fill={initBad ? 'var(--violation-soft)' : 'var(--surface)'}
                stroke={
                  initBad
                    ? 'var(--violation)'
                    : initErr
                      ? 'var(--mark-ink)'
                      : selected
                        ? 'var(--ink)'
                        : 'var(--ink-2)'
                }
                strokeWidth={selected || initBad || initErr ? 1.6 : 1.1}
              />
              <text
                x={st.x}
                y={st.y + 3.5}
                textAnchor="middle"
                fontSize="10"
                fontWeight={selected || onActiveEdge ? 600 : 400}
                fontFamily="var(--mono)"
                fill={initBad ? 'var(--violation)' : initErr ? 'var(--mark-ink)' : 'var(--ink)'}
              >
                {st.label}
              </text>
            </g>
          );
        })}

      {/* Right panel (detailed mode): interactive internal edge labels rendered above boxes so hover/focus lights their arrow */}
      {layout.mode === 'detailed' &&
        orderedConcrete.map(({ edge }) => {
          if (!edge.internal) return null;
          const lbl = shownLabels.get(edge.key);
          if (!lbl) return null;
          const lit = isConcreteEdgeLit(edge);
          const edgeFocused = activeEdge?.key === edge.key;
          const opacity = active ? (lit ? 1 : 0.14) : 0.92;
          const fromLbl = stateById.get(edge.from)?.fullLabel ?? `#${edge.from}`;
          const toLbl = stateById.get(edge.to)?.fullLabel ?? `#${edge.to}`;
          const actText = edge.actions.map(shortAction).join(', ');
          return (
            // biome-ignore lint/a11y/useSemanticElements: SVG text label acts as interactive link to its arrow
            <text
              key={`ref-lbl-${edge.key}`}
              className="ref-label"
              data-ref-label={edge.key}
              data-lit={lit ? '1' : '0'}
              role="button"
              tabIndex={0}
              aria-pressed={edgeFocused}
              aria-label={`Internal step ${actText}: ${fromLbl} to ${toLbl}`}
              x={lbl.lx}
              y={lbl.ly}
              textAnchor={lbl.anchor}
              fontSize="11"
              fontWeight={edgeFocused ? 600 : 400}
              fontFamily="var(--mono)"
              fill="var(--code-type)"
              opacity={opacity}
              style={{ cursor: 'pointer' }}
              onMouseEnter={() => setHovered({ kind: 'edge', key: edge.key })}
              onMouseLeave={() => setHovered(null)}
              onFocus={() => setHovered({ kind: 'edge', key: edge.key })}
              onBlur={() => setHovered(null)}
              onClick={(ev) => {
                ev.stopPropagation();
                toggleEdge(edge.key);
              }}
              onKeyDown={(ev) => {
                if (ev.key === 'Enter' || ev.key === ' ') {
                  ev.preventDefault();
                  ev.stopPropagation();
                  toggleEdge(edge.key);
                } else if (ev.key === 'Escape') {
                  ev.preventDefault();
                  ev.stopPropagation();
                  setPinned(null);
                  setHovered(null);
                  (ev.currentTarget as SVGElement).blur();
                }
              }}
            >
              {actText}
            </text>
          );
        })}

      {/* Bottom readout & legend */}
      <g transform={`translate(0, ${layout.bodyH + 10})`}>
        <text x={0} y={18} fontSize="11" fontFamily="var(--sans)" fill="var(--ink-2)">
          {readoutLines.map((line, i) => (
            <tspan key={`${i}-${line}`} x={0} dy={i === 0 ? 0 : 14}>
              {line}
            </tspan>
          ))}
        </text>
        <g transform={`translate(0, ${legendY})`}>
          <line x1={0} y1={-3} x2={18} y2={-3} stroke="var(--ink-2)" strokeWidth="1.4" />
          <text x={24} y={0} fontSize="11" fontFamily="var(--sans)" fill="var(--muted)">
            reference step
          </text>
          <line
            x1={118}
            y1={-3}
            x2={136}
            y2={-3}
            stroke="var(--code-type)"
            strokeWidth="1.4"
            strokeDasharray="3 2.5"
          />
          <text x={142} y={0} fontSize="11" fontFamily="var(--sans)" fill="var(--muted)">
            internal step
          </text>
          {hasBadCrossing && (
            <g transform="translate(230, 0)">
              <line x1={0} y1={-3} x2={18} y2={-3} stroke="var(--violation)" strokeWidth="1.7" />
              <text x={24} y={0} fontSize="11" fontFamily="var(--sans)" fill="var(--violation)">
                not a reference step
              </text>
            </g>
          )}
          {hasErrCrossing && (
            <g transform={`translate(${hasBadCrossing ? 372 : 230}, 0)`}>
              <line x1={0} y1={-3} x2={18} y2={-3} stroke="var(--mark-ink)" strokeWidth="1.7" />
              <text x={24} y={0} fontSize="11" fontFamily="var(--sans)" fill="var(--mark-ink)">
                step check error
              </text>
            </g>
          )}
        </g>
      </g>
    </g>
  );
}

type MeasuredSheet = {
  viewId: number;
  clause: RefinesClause;
  entry: RefinementEntry | null;
  layout: RefinementLayout | null;
  width: number;
  height: number;
  mapsLines: string[];
  statusMessage: string | null;
  canRunCheck: boolean;
  runPropertyOnly: boolean;
};

function measureSheet(
  s: CanvasFields,
  viewId: number,
  clause: RefinesClause,
  maxWidth?: number,
): MeasuredSheet {
  const report = currentReport(s);
  const run = currentRun(s);
  const staleModel = Boolean(run && run.gen !== s.gen);
  const mapsLines = formatMapsLines(clause);
  const entry = staleModel ? null : refinementEntryOf(s, clause.instance);

  let statusMessage: string | null = null;
  let canRunCheck = false;
  let runPropertyOnly = false;
  let layout: RefinementLayout | null = null;

  if (!report || s.reportId === 'preview') {
    statusMessage = 'This view needs a full check of the current model. Press Run check.';
    canRunCheck = true;
  } else if (staleModel) {
    statusMessage = 'The model changed since this check ran. Press Run check.';
    canRunCheck = true;
  } else if (report.stopped) {
    statusMessage = omittedSentence('incomplete');
  } else if (entry === 'loading' || entry === null) {
    statusMessage = 'Loading refinement view…';
  } else if (entry === 'evicted') {
    statusMessage = 'This run’s graph is no longer held on the server. Run a check again.';
    canRunCheck = true;
  } else if (entry === 'failed') {
    statusMessage = 'Could not load the refinement view from the server.';
  } else if (isOmitted(entry)) {
    statusMessage = omittedSentence(entry.omitted);
    if (entry.omitted === 'specs') {
      canRunCheck = true;
      runPropertyOnly = true;
    }
  } else {
    layout = layoutRefinement(entry, maxWidth);
  }

  const headH = 26 + mapsLines.length * 16 + 18;
  const hasViolation =
    layout && entry && typeof entry === 'object' && !isOmitted(entry) && Boolean(entry.violation);
  const hasNoValue =
    layout && entry && typeof entry === 'object' && !isOmitted(entry) && entry.no_value.length > 0;
  const hasErrors =
    layout &&
    entry &&
    typeof entry === 'object' &&
    !isOmitted(entry) &&
    Boolean(entry.errors && entry.errors.length > 0);
  const countsNote =
    layout && entry && typeof entry === 'object' && !isOmitted(entry) && entry.form === 'counts';
  const summaryLimitNote =
    layout &&
    entry &&
    typeof entry === 'object' &&
    !isOmitted(entry) &&
    entry.form === 'full' &&
    layout.mode === 'summary';
  const extraBannerH =
    (hasViolation ? 22 : 0) +
    (hasNoValue ? 22 : 0) +
    (hasErrors ? 22 : 0) +
    (countsNote ? 20 : 0) +
    (summaryLimitNote ? 20 : 0);

  if (layout) {
    return {
      viewId,
      clause,
      entry,
      layout,
      width: Math.max(EMPTY_W, layout.bodyW),
      height: headH + extraBannerH + 22 + layout.bodyH + 54,
      mapsLines,
      statusMessage: null,
      canRunCheck: false,
      runPropertyOnly: false,
    };
  }

  return {
    viewId,
    clause,
    entry,
    layout: null,
    width: EMPTY_W,
    height: Math.max(EMPTY_H, headH + (canRunCheck ? 66 : 38)),
    mapsLines,
    statusMessage,
    canRunCheck,
    runPropertyOnly,
  };
}

function RefinementSheet({ sheet, y, s }: { sheet: MeasuredSheet; y: number; s: CanvasFields }) {
  const rawId = useId();
  const markerBase = `wb-ref-${rawId.replace(/[^a-zA-Z0-9_-]/g, '')}`;
  const report = currentReport(s);
  const run = currentRun(s);
  const noFullCheck = !report || s.reportId === 'preview' || Boolean(run && run.gen !== s.gen);
  const outcome = noFullCheck
    ? { mark: '', statusText: '', tone: 'muted' as const, jobIndex: null }
    : selectClaimOutcome(report, s.reportId, false, sheet.clause.job, s.scenario);
  const statusFill =
    outcome.tone === 'ok' ? 'var(--holds)' : outcome.tone === 'bad' ? 'var(--violation)' : 'var(--muted)';

  const data = sheet.entry && typeof sheet.entry === 'object' && !isOmitted(sheet.entry) ? sheet.entry : null;

  let cursorY = 24;
  const mapsY = cursorY + 12;
  cursorY += sheet.mapsLines.length * 16 + 14;

  const countsNoteY = data && data.form === 'counts' ? cursorY + 12 : 0;
  if (countsNoteY) cursorY += 20;

  const summaryLimitY = data && data.form === 'full' && sheet.layout?.mode === 'summary' ? cursorY + 12 : 0;
  if (summaryLimitY) cursorY += 20;

  const violationY = data?.violation ? cursorY + 12 : 0;
  if (violationY) cursorY += 22;

  const noValueY = data && data.no_value.length > 0 ? cursorY + 12 : 0;
  if (noValueY) cursorY += 22;

  const errorsY = data?.errors && data.errors.length > 0 ? cursorY + 12 : 0;
  if (errorsY) cursorY += 22;

  const bodyY = cursorY + 22;

  return (
    <g transform={`translate(0, ${y})`}>
      {/* Sheet title + verdict + remove button */}
      <text x={0} y={16} className="m-title">
        <tspan>Refinement</tspan>
        <tspan dx="10" className="m-sub m-enum">
          {sheet.clause.reference}
        </tspan>
        {outcome.mark && (
          <tspan dx="12" fill={statusFill} fontSize="11.5" fontFamily="var(--sans)" fontWeight="500">
            {`${outcome.mark} ${outcome.statusText}`}
          </tspan>
        )}
      </text>

      {data && (
        <text
          x={sheet.width - 36}
          y={16}
          textAnchor="end"
          fontSize="11"
          fontFamily="var(--sans)"
          fill="var(--muted)"
        >
          {`${count(data.state_count)} states, ${count(data.groups.length)} groups${s.scenarios.length > 1 && run?.scope ? ` (${run.scope})` : ''}`}
        </text>
      )}

      {/* Remove view button */}
      {/* biome-ignore lint/a11y/useSemanticElements: SVG close button inside canvas sheet */}
      <g
        className="sg-pick"
        data-remove-view={sheet.viewId}
        tabIndex={0}
        role="button"
        aria-label={`Remove refinement sheet for ${sheet.clause.instance}`}
      >
        <title>{`Remove refinement sheet for ${sheet.clause.instance}`}</title>
        <rect x={sheet.width - 28} y={-4} width={28} height={28} rx={5} />
        <path d={`M${sheet.width - 18.5},5.5l9,9m0,-9l-9,9`} className="sg-caret" />
      </g>

      {/* maps clauses */}
      {sheet.mapsLines.map((line, i) => (
        <text
          key={`map-${sheet.clause.instance}-${line}`}
          x={0}
          y={mapsY + i * 16}
          fontSize="11"
          fontFamily="var(--mono)"
          fill="var(--muted)"
        >
          {`maps ${line}`}
        </text>
      ))}

      {/* Counts-only notice */}
      {data && data.form === 'counts' && (
        <text x={0} y={countsNoteY} fontSize="11" fontFamily="var(--sans)" fill="var(--muted)">
          {`Counts view: the full view JSON is ${formatBytes(data.full_bytes)} (limit ${formatBytes(data.full_limit_bytes)}).`}
        </text>
      )}

      {/* Full answer summarized because it exceeds the drawn-node cap */}
      {data && data.form === 'full' && sheet.layout?.mode === 'summary' && (
        <text x={0} y={summaryLimitY} fontSize="11" fontFamily="var(--sans)" fill="var(--muted)">
          {`Summary view: ${count(data.state_count)} states in ${count(data.groups.length)} groups (individual states are drawn up to ${MAX_DRAWN_STATES} states and ${MAX_DRAWN_BANDS} groups).`}
        </text>
      )}

      {/* Violation notice (clickable to open counterexample trace) */}
      {data?.violation && (
        // biome-ignore lint/a11y/noStaticElementInteractions: SVG link text selects the failing job in the rail
        <text
          x={0}
          y={violationY}
          fontSize="11.5"
          fontFamily="var(--mono)"
          fill="var(--violation)"
          style={outcome.jobIndex != null ? { cursor: 'pointer' } : undefined}
          onClick={outcome.jobIndex != null ? () => selectJob(outcome.jobIndex as number) : undefined}
        >
          {`✗ ${shortAction(data.violation.action)}: ${formatMappedKey(data.violation.before).text} → ${formatMappedKey(data.violation.after).text}`}
        </text>
      )}

      {/* no_value evaluation error notice (evaluation error, not a forbidden step) */}
      {data && data.no_value.length > 0 && (
        <text x={0} y={noValueY} fontSize="11" fontFamily="var(--sans)" fill="var(--mark-ink)">
          {`${count(data.no_value.length)} ${data.no_value.length === 1 ? 'state' : 'states'} had no mapped value: ${data.no_value[0]?.error ?? 'evaluation failed'}`}
        </text>
      )}

      {/* init/step evaluation error notice (distinct from reference_step=false) */}
      {data?.errors && data.errors.length > 0 && (
        <text x={0} y={errorsY} fontSize="11" fontFamily="var(--sans)" fill="var(--mark-ink)">
          {`${count(data.errors.length)} ${data.errors.length === 1 ? 'check raised a run-time error' : 'checks raised run-time errors'}: ${data.errors[0]?.error ?? 'evaluation failed'}`}
        </text>
      )}

      {/* Either the rendered graph body or the truthful status/omitted notice */}
      {sheet.layout && data ? (
        <RefinementBodySvg
          key={`${String(s.reportId ?? '')}:${run?.id ?? 0}:${s.gen}`}
          layout={sheet.layout}
          readoutSource={`refinement:${sheet.clause.instance}`}
          y={bodyY}
          markerBase={markerBase}
        />
      ) : (
        <g transform={`translate(0, ${cursorY + 12})`}>
          <text x={0} y={14} fontSize="12" fontFamily="var(--sans)" fill="var(--ink-2)">
            {sheet.statusMessage}
          </text>
          {sheet.canRunCheck &&
            (() => {
              const btnLabel = sheet.runPropertyOnly ? `Check ${sheet.clause.job} alone` : 'Run check';
              const btnW = Math.max(96, Math.round(btnLabel.length * 7 + 26));
              const soloScenario =
                s.scenarios.length >= 2 && !s.scenario
                  ? (report?.jobs.find((j) => j.property === sheet.clause.job)?.scenario ?? s.scenarios[0])
                  : undefined;
              const trigger = () => {
                if (sheet.runPropertyOnly && soloScenario) setScenario(soloScenario);
                void runCheck(
                  sheet.runPropertyOnly
                    ? {
                        property: [sheet.clause.job],
                        ...(soloScenario ? { scenario: [soloScenario] } : {}),
                      }
                    : undefined,
                );
              };
              return (
                // biome-ignore lint/a11y/useSemanticElements: SVG action button inside canvas sheet
                <g
                  className="sg-pick"
                  role="button"
                  tabIndex={0}
                  aria-label={btnLabel}
                  style={{ cursor: 'pointer' }}
                  onClick={trigger}
                  onKeyDown={(ev) => {
                    if (ev.key === 'Enter' || ev.key === ' ') {
                      ev.preventDefault();
                      trigger();
                    }
                  }}
                >
                  <rect
                    x={0}
                    y={26}
                    width={btnW}
                    height={26}
                    rx={5}
                    style={{
                      fill: 'var(--surface)',
                      stroke: 'var(--rule-strong)',
                      strokeWidth: 1,
                    }}
                  />
                  <text
                    x={btnW / 2}
                    y={43}
                    textAnchor="middle"
                    fontSize="11.5"
                    fontFamily="var(--sans)"
                    fill="var(--ink)"
                  >
                    {btnLabel}
                  </text>
                </g>
              );
            })()}
        </g>
      )}
    </g>
  );
}

/** Opt-in draggable canvas region (`Add view -> Refinement`) holding one sheet per open `refines` clause. */
export function refinementContent(s: CanvasFields, maxWidth?: number): CanvasContent {
  const report = currentReport(s);
  const open = s.views.flatMap((v, i) => {
    if (v.kind !== 'refinement') return [];
    const clause =
      (report?.jobs.length
        ? s.refines.find(
            (c) =>
              c.instance === v.instance &&
              report.jobs.some((j) => j.property === c.job && (!s.scenario || j.scenario === s.scenario)),
          )
        : undefined) ?? s.refines.find((c) => c.instance === v.instance);
    return clause ? [{ viewId: i + 1, clause }] : [];
  });
  if (!open.length) return { box: null };

  const sheets = open.map(({ viewId, clause }) => measureSheet(s, viewId, clause, maxWidth));
  const width = Math.max(...sheets.map((sh) => sh.width));

  let top = 0;
  const body = sheets.map((sh) => {
    const y = top;
    top += sh.height + SHEET_GAP;
    return <RefinementSheet key={sh.clause.instance} sheet={sh} y={y} s={s} />;
  });

  return {
    box: { w: width, h: top - SHEET_GAP },
    body: <g className="refinement-region">{body}</g>,
  };
}
