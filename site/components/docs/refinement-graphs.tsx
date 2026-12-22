'use client';

import { useState } from 'react';

export type OwnerKey = 'Some(1)' | 'None' | 'Some(2)';

export type LockStateNode = {
  id: number;
  owner: OwnerKey;
  initial: boolean;
};

export type LeaseStateNode = {
  id: number;
  holder: OwnerKey;
  ttl: number;
  owner: OwnerKey;
  initial: boolean;
};

export type GraphTransition = {
  from: number;
  to: number;
  actions: string[];
  internal: boolean;
};

export type RefinementGraphsData = {
  lock: {
    states: LockStateNode[];
    edges: GraphTransition[];
    counts: string;
  };
  leaseLock: {
    states: LeaseStateNode[];
    edges: GraphTransition[];
    counts: string;
    verdict: { good: boolean; text: string };
  };
};

type Focus = { kind: 'owner'; owner: OwnerKey } | { kind: 'lease'; id: number } | null;

const OWNERS: OwnerKey[] = ['Some(1)', 'None', 'Some(2)'];

const BAND_Y: Record<OwnerKey, { top: number; mid: number; h: number }> = {
  'Some(1)': { top: 10, mid: 56, h: 82 },
  None: { top: 104, mid: 150, h: 82 },
  'Some(2)': { top: 198, mid: 244, h: 82 },
};

const LOCK_POS: Record<OwnerKey, { x: number; y: number; w: number; h: number }> = {
  'Some(1)': { x: 112, y: 56, w: 86, h: 30 },
  None: { x: 112, y: 150, w: 86, h: 30 },
  'Some(2)': { x: 112, y: 244, w: 86, h: 30 },
};

function leasePos(s: LeaseStateNode): { x: number; y: number; w: number; h: number } {
  const y = BAND_Y[s.owner].mid;
  if (s.owner === 'None') {
    if (s.holder === 'None') return { x: 76, y, w: 94, h: 28 };
    if (s.holder === 'Some(1)') return { x: 194, y, w: 114, h: 28 };
    return { x: 320, y, w: 114, h: 28 };
  }
  return s.ttl === 2 ? { x: 140, y, w: 114, h: 28 } : { x: 310, y, w: 114, h: 28 };
}

function leaseLabel(s: LeaseStateNode): string {
  return `${s.holder}, ttl=${s.ttl}`;
}

function edgePath(
  from: LeaseStateNode,
  to: LeaseStateNode,
): { d: string; lx?: number; ly?: number; anchor?: 'start' | 'middle' | 'end' } {
  const a = leasePos(from);
  const b = leasePos(to);

  // Self-loop (renew at ttl=2)
  if (from.id === to.id) {
    const x = a.x - a.w / 2;
    return {
      d: `M ${x} ${a.y - 6} C ${x - 28} ${a.y - 18} ${x - 28} ${a.y + 18} ${x - 2} ${a.y + 6}`,
      lx: x - 31,
      ly: a.y + 4,
      anchor: 'end',
    };
  }

  // Inside-band transitions between ttl=2 and ttl=1
  if (from.owner === to.owner) {
    const topBand = from.owner === 'Some(1)';
    const x1 = from.ttl > to.ttl ? a.x + a.w / 2 : a.x - a.w / 2;
    const x2 = from.ttl > to.ttl ? b.x - b.w / 2 - 2 : b.x + b.w / 2 + 2;
    const mx = (x1 + x2) / 2;
    if (from.ttl > to.ttl) {
      const cy = topBand ? a.y - 20 : a.y + 20;
      return {
        d: `M ${x1} ${a.y - (topBand ? 6 : -6)} Q ${mx} ${cy} ${x2} ${b.y - (topBand ? 6 : -6)}`,
        lx: mx,
        ly: topBand ? a.y - 16 : a.y + 24,
        anchor: 'middle',
      };
    }
    const cy = topBand ? a.y + 20 : a.y - 20;
    return {
      d: `M ${x1} ${a.y + (topBand ? 6 : -6)} Q ${mx} ${cy} ${x2} ${b.y + (topBand ? 6 : -6)}`,
      lx: mx,
      ly: topBand ? a.y + 24 : a.y - 18,
      anchor: 'middle',
    };
  }

  // Cross-band transitions: None -> Some(c) (acquire) or Some(c) -> None (release / tick)
  const goingUp = b.y < a.y;
  const y1 = goingUp ? a.y - a.h / 2 : a.y + a.h / 2;
  const y2 = goingUp ? b.y + b.h / 2 + 2 : b.y - b.h / 2 - 2;

  if (from.owner === 'None') {
    const sx = from.holder === 'None' ? a.x + 12 : from.holder === 'Some(1)' ? a.x - 18 : a.x - 28;
    const tx = from.holder === 'None' ? b.x - 28 : from.holder === 'Some(1)' ? b.x - 4 : b.x + 18;
    const my = (y1 + y2) / 2;
    return { d: `M ${sx} ${y1} C ${sx} ${my} ${tx} ${my} ${tx} ${y2}` };
  }

  // Exiting Some(1) or Some(2) back into the None band
  const sx = from.ttl === 2 ? a.x + 26 : a.x - 14;
  const tx = from.ttl === 2 ? b.x - 10 : b.x + 16;
  const my = (y1 + y2) / 2;
  return { d: `M ${sx} ${y1} C ${sx} ${my} ${tx} ${my} ${tx} ${y2}` };
}

export function RefinementGraphs({ lock, leaseLock }: RefinementGraphsData) {
  const [hovered, setHovered] = useState<Focus>(null);
  const [pinned, setPinned] = useState<Focus>(null);

  const active = hovered ?? pinned;
  const activeOwner: OwnerKey | null =
    active?.kind === 'owner'
      ? active.owner
      : active?.kind === 'lease'
        ? (leaseLock.states.find((s) => s.id === active.id)?.owner ?? null)
        : null;
  const activeLeaseId = active?.kind === 'lease' ? active.id : null;

  const toggleOwner = (owner: OwnerKey) =>
    setPinned((p) => (p?.kind === 'owner' && p.owner === owner ? null : { kind: 'owner', owner }));
  const toggleLease = (id: number) =>
    setPinned((p) => (p?.kind === 'lease' && p.id === id ? null : { kind: 'lease', id }));

  const lockById = new Map(lock.states.map((s) => [s.id, s]));
  const leaseById = new Map(leaseLock.states.map((s) => [s.id, s]));

  const isLeaseEdgeLit = (e: GraphTransition) => {
    if (!active) return false;
    if (active.kind === 'lease') return e.from === active.id;
    const f = leaseById.get(e.from);
    const t = leaseById.get(e.to);
    return f?.owner === active.owner || t?.owner === active.owner;
  };

  const isLockEdgeLit = (e: GraphTransition) => {
    if (!activeOwner) return false;
    const f = lockById.get(e.from);
    const t = lockById.get(e.to);
    if (activeLeaseId !== null) {
      const outgoing = leaseLock.edges.filter((le) => le.from === activeLeaseId);
      return outgoing.some((le) => {
        const lf = leaseById.get(le.from);
        const lt = leaseById.get(le.to);
        return lf && lt && lf.owner !== lt.owner && f?.owner === lf.owner && t?.owner === lt.owner;
      });
    }
    return f?.owner === activeOwner || t?.owner === activeOwner;
  };

  const selectedLease = activeLeaseId !== null ? leaseById.get(activeLeaseId) : null;
  const selectedLeaseOutgoing = selectedLease ? leaseLock.edges.filter((e) => e.from === selectedLease.id) : [];
  const selectedOwnerStates = activeOwner ? leaseLock.states.filter((s) => s.owner === activeOwner) : [];

  return (
    <div className="rounded-xl border border-(--rule-strong) bg-(--surface)">
      {/* Top verdict header */}
      <div className="flex flex-wrap items-center justify-between gap-2 border-b border-(--rule) px-3 py-2 text-[13px]">
        <span className="text-(--muted)">Explored state graphs</span>
        <span className={`t-mono ${leaseLock.verdict.good ? 'text-(--holds)' : 'text-(--violation)'}`}>
          {leaseLock.verdict.good ? '✓' : '✗'} {leaseLock.verdict.text}
        </span>
      </div>

      {/* Two side-by-side graphs */}
      <div className="grid grid-cols-1 md:grid-cols-[minmax(0,0.72fr)_minmax(0,1.28fr)]">
        {/* Left: lock.tal */}
        <div className="flex min-w-0 flex-col">
          <div className="flex items-baseline justify-between gap-2 border-b border-(--rule) px-3 py-2 text-[12.5px]">
            <span className="t-mono font-medium text-(--holds)">lock.tal</span>
            <span className="text-(--muted)">{lock.counts}</span>
          </div>
          <div className="px-2 py-3">
            {/* biome-ignore lint/a11y/useSemanticElements: interactive state buttons sit inside the SVG; role="group" keeps them in the accessibility tree */}
            <svg
              viewBox="0 0 220 292"
              className="mx-auto block h-auto w-full"
              style={{ maxWidth: 240 }}
              role="group"
              aria-label={`State graph of lock.tal (${lock.counts}): None connects to Some(1) and Some(2) via acquire and release, with no direct edge between Some(1) and Some(2).`}
            >
              <defs>
                <marker
                  id="tk-rg-lock"
                  viewBox="0 0 10 8"
                  refX="8"
                  refY="4"
                  markerWidth="6.5"
                  markerHeight="6.5"
                  orient="auto"
                >
                  <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--holds)" />
                </marker>
                <marker
                  id="tk-rg-lock-dim"
                  viewBox="0 0 10 8"
                  refX="8"
                  refY="4"
                  markerWidth="6.5"
                  markerHeight="6.5"
                  orient="auto"
                >
                  <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--muted)" />
                </marker>
              </defs>

              {/* Initial arrow into None */}
              {lock.states
                .filter((s) => s.initial)
                .map((s) => {
                  const p = LOCK_POS[s.owner];
                  return (
                    <g key={`init-${s.id}`}>
                      <circle cx={p.x - p.w / 2 - 26} cy={p.y} r="3" fill="var(--holds)" />
                      <line
                        x1={p.x - p.w / 2 - 23}
                        y1={p.y}
                        x2={p.x - p.w / 2 - 3}
                        y2={p.y}
                        stroke="var(--holds)"
                        strokeWidth="1.25"
                        markerEnd="url(#tk-rg-lock)"
                      />
                    </g>
                  );
                })}

              {/* Edges of lock.tal */}
              {lock.edges.map((e) => {
                const f = lockById.get(e.from);
                const t = lockById.get(e.to);
                if (!f || !t) return null;
                const a = LOCK_POS[f.owner];
                const b = LOCK_POS[t.owner];
                const isAcquire = f.owner === 'None';
                const goingUp = b.y < a.y;
                const y1 = goingUp ? a.y - a.h / 2 : a.y + a.h / 2;
                const y2 = goingUp ? b.y + b.h / 2 + 2 : b.y - b.h / 2 - 2;
                const sx = isAcquire ? a.x - 16 : a.x + 16;
                const cx = isAcquire ? a.x - 42 : a.x + 42;
                const my = (y1 + y2) / 2;
                const lit = !active || isLockEdgeLit(e);
                return (
                  <g key={`${e.from}-${e.to}`} opacity={lit ? 1 : 0.25}>
                    <title>{`${f.owner} -> ${t.owner} (${e.actions.join(', ')})`}</title>
                    <path
                      d={`M ${sx} ${y1} Q ${cx} ${my} ${sx} ${y2}`}
                      fill="none"
                      stroke={lit ? 'var(--holds)' : 'var(--muted)'}
                      strokeWidth={active && lit ? 1.6 : 1.2}
                      markerEnd={lit ? 'url(#tk-rg-lock)' : 'url(#tk-rg-lock-dim)'}
                    />
                    <text
                      x={isAcquire ? cx - 4 : cx + 4}
                      y={my + 4}
                      textAnchor={isAcquire ? 'end' : 'start'}
                      fill={lit ? 'var(--holds)' : 'var(--muted)'}
                      fontSize="11.5"
                      fontFamily="var(--font-mono)"
                    >
                      {e.actions.join(', ')}
                    </text>
                  </g>
                );
              })}

              {/* State nodes of lock.tal */}
              {lock.states.map((s) => {
                const p = LOCK_POS[s.owner];
                const lit = !activeOwner || activeOwner === s.owner;
                const selected = activeOwner === s.owner;
                return (
                  // biome-ignore lint/a11y/useSemanticElements: a state node inside an SVG diagram; <button> cannot sit in SVG
                  <g
                    key={s.id}
                    role="button"
                    tabIndex={0}
                    aria-pressed={selected}
                    aria-label={`Highlight lock state ${s.owner}`}
                    className="cursor-pointer outline-none"
                    opacity={lit ? 1 : 0.35}
                    onMouseEnter={() => setHovered({ kind: 'owner', owner: s.owner })}
                    onMouseLeave={() => setHovered(null)}
                    onFocus={() => setHovered({ kind: 'owner', owner: s.owner })}
                    onBlur={() => setHovered(null)}
                    onClick={() => toggleOwner(s.owner)}
                    onKeyDown={(ev) => {
                      if (ev.key === 'Enter' || ev.key === ' ') {
                        ev.preventDefault();
                        toggleOwner(s.owner);
                      }
                    }}
                  >
                    <title>{`owner = ${s.owner}${s.initial ? ' (initial)' : ''}`}</title>
                    <rect
                      x={p.x - p.w / 2}
                      y={p.y - p.h / 2}
                      width={p.w}
                      height={p.h}
                      fill={selected ? 'var(--holds-soft, var(--paper))' : 'var(--paper)'}
                      stroke="var(--holds)"
                      strokeWidth={selected ? 1.8 : 1.25}
                    />
                    <text
                      x={p.x}
                      y={p.y + 4}
                      textAnchor="middle"
                      fill="var(--holds)"
                      fontSize="12"
                      fontWeight={selected ? 600 : 500}
                      fontFamily="var(--font-mono)"
                    >
                      {s.owner}
                    </text>
                  </g>
                );
              })}
            </svg>
          </div>
        </div>

        {/* Right: lease_lock.tal */}
        <div className="flex min-w-0 flex-col border-t border-(--rule) md:border-t-0 md:border-l">
          <div className="flex items-baseline justify-between gap-2 border-b border-(--rule) px-3 py-2 text-[12.5px]">
            <span className="t-mono font-medium text-(--ink)">lease_lock.tal</span>
            <span className="text-(--muted)">{leaseLock.counts}</span>
          </div>
          <div className="px-2 py-3">
            {/* biome-ignore lint/a11y/useSemanticElements: interactive state bands and nodes sit inside the SVG; role="group" keeps them in the accessibility tree */}
            <svg
              viewBox="0 0 388 292"
              className="mx-auto block h-auto w-full"
              style={{ maxWidth: 440 }}
              role="group"
              aria-label={`State graph of lease_lock.tal (${leaseLock.counts}), grouped into three bands by maps: owner = Some(1) holds ttl=2 and ttl=1 with internal tick and renew steps; owner = None holds all three ttl=0 states; owner = Some(2) holds ttl=2 and ttl=1. No transition jumps directly between Some(1) and Some(2).`}
            >
              <defs>
                <marker
                  id="tk-rg-step"
                  viewBox="0 0 10 8"
                  refX="8"
                  refY="4"
                  markerWidth="6"
                  markerHeight="6"
                  orient="auto"
                >
                  <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--holds)" />
                </marker>
                <marker
                  id="tk-rg-int"
                  viewBox="0 0 10 8"
                  refX="8"
                  refY="4"
                  markerWidth="6"
                  markerHeight="6"
                  orient="auto"
                >
                  <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--code-type)" />
                </marker>
                <marker
                  id="tk-rg-init"
                  viewBox="0 0 10 8"
                  refX="8"
                  refY="4"
                  markerWidth="6"
                  markerHeight="6"
                  orient="auto"
                >
                  <path d="M 0 0.8 L 8.5 4 L 0 7.2 L 2 4 Z" fill="var(--ink)" />
                </marker>
              </defs>

              {/* Three mapped-owner bands */}
              {OWNERS.map((owner) => {
                const band = BAND_Y[owner];
                const selected = activeOwner === owner;
                const dimmed = activeOwner !== null && !selected;
                return (
                  // biome-ignore lint/a11y/useSemanticElements: a mapped-state region inside an SVG diagram; <button> cannot sit in SVG
                  <g
                    key={owner}
                    role="button"
                    tabIndex={0}
                    aria-pressed={selected}
                    aria-label={`Highlight states mapping to owner ${owner}`}
                    className="cursor-pointer outline-none"
                    opacity={dimmed ? 0.35 : 1}
                    onMouseEnter={() => setHovered({ kind: 'owner', owner })}
                    onMouseLeave={() => setHovered(null)}
                    onFocus={() => setHovered({ kind: 'owner', owner })}
                    onBlur={() => setHovered(null)}
                    onClick={() => toggleOwner(owner)}
                    onKeyDown={(ev) => {
                      if (ev.key === 'Enter' || ev.key === ' ') {
                        ev.preventDefault();
                        toggleOwner(owner);
                      }
                    }}
                  >
                    <rect
                      x="6"
                      y={band.top}
                      width="376"
                      height={band.h}
                      fill="var(--paper)"
                      stroke={selected ? 'var(--holds)' : 'var(--rule)'}
                      strokeWidth={selected ? 1.4 : 1}
                      strokeDasharray={selected ? undefined : '4 3'}
                    />
                    <text
                      x="374"
                      y={owner === 'Some(2)' ? band.top + band.h - 7 : band.top + 14}
                      textAnchor="end"
                      fill={selected ? 'var(--holds)' : 'var(--muted)'}
                      fontSize="11.5"
                      fontFamily="var(--font-serif)"
                      fontStyle="italic"
                    >
                      maps → {owner}
                    </text>
                  </g>
                );
              })}

              {/* Initial arrow into (None, ttl=0) */}
              {leaseLock.states
                .filter((s) => s.initial)
                .map((s) => {
                  const p = leasePos(s);
                  const left = p.x - p.w / 2;
                  return (
                    <g key={`lease-init-${s.id}`}>
                      <circle cx={left - 18} cy={p.y} r="2.8" fill="var(--ink)" />
                      <line
                        x1={left - 15}
                        y1={p.y}
                        x2={left - 3}
                        y2={p.y}
                        stroke="var(--ink)"
                        strokeWidth="1.2"
                        markerEnd="url(#tk-rg-init)"
                      />
                    </g>
                  );
                })}

              {/* All 16 unique transitions from recorded talia check --graph */}
              {leaseLock.edges.map((e) => {
                const f = leaseById.get(e.from);
                const t = leaseById.get(e.to);
                if (!f || !t) return null;
                const geom = edgePath(f, t);
                const lit = isLeaseEdgeLit(e);
                const opacity = active ? (lit ? 1 : 0.14) : e.internal ? 0.85 : 0.55;
                return (
                  <g key={`${e.from}-${e.to}`} opacity={opacity}>
                    <title>{`${leaseLabel(f)} -> ${leaseLabel(t)} (${e.actions.join(', ')})`}</title>
                    <path
                      d={geom.d}
                      fill="none"
                      stroke={e.internal ? 'var(--code-type)' : 'var(--holds)'}
                      strokeWidth={active && lit ? 1.55 : 1.15}
                      strokeDasharray={e.internal ? '3 2.5' : undefined}
                      markerEnd={e.internal ? 'url(#tk-rg-int)' : 'url(#tk-rg-step)'}
                    />
                    {geom.lx !== undefined && geom.ly !== undefined && (
                      <text
                        x={geom.lx}
                        y={geom.ly}
                        textAnchor={geom.anchor}
                        fill="var(--code-type)"
                        fontSize="11.5"
                        fontFamily="var(--font-mono)"
                      >
                        {e.actions.join(', ')}
                      </text>
                    )}
                  </g>
                );
              })}

              {/* All 7 reachable states from recorded talia check --graph */}
              {leaseLock.states.map((s) => {
                const p = leasePos(s);
                const selected = activeLeaseId === s.id;
                const lit =
                  !active ||
                  (active.kind === 'owner' && s.owner === active.owner) ||
                  (active.kind === 'lease' &&
                    (s.id === active.id || leaseLock.edges.some((e) => e.from === active.id && e.to === s.id)));
                return (
                  // biome-ignore lint/a11y/useSemanticElements: a state node inside an SVG diagram; <button> cannot sit in SVG
                  <g
                    key={s.id}
                    role="button"
                    tabIndex={0}
                    aria-pressed={selected}
                    aria-label={`Inspect state ${leaseLabel(s)}, mapped to owner ${s.owner}`}
                    className="cursor-pointer outline-none"
                    opacity={lit ? 1 : 0.3}
                    onMouseEnter={() => setHovered({ kind: 'lease', id: s.id })}
                    onMouseLeave={() => setHovered(null)}
                    onFocus={() => setHovered({ kind: 'lease', id: s.id })}
                    onBlur={() => setHovered(null)}
                    onClick={(ev) => {
                      ev.stopPropagation();
                      toggleLease(s.id);
                    }}
                    onKeyDown={(ev) => {
                      if (ev.key === 'Enter' || ev.key === ' ') {
                        ev.preventDefault();
                        ev.stopPropagation();
                        toggleLease(s.id);
                      }
                    }}
                  >
                    <title>{`${leaseLabel(s)} (maps to owner = ${s.owner})`}</title>
                    <rect
                      x={p.x - p.w / 2}
                      y={p.y - p.h / 2}
                      width={p.w}
                      height={p.h}
                      fill="var(--surface)"
                      stroke={selected ? 'var(--holds)' : 'var(--ink)'}
                      strokeWidth={selected ? 1.75 : 1.15}
                    />
                    <text
                      x={p.x}
                      y={p.y + 4}
                      textAnchor="middle"
                      fill="var(--ink)"
                      fontSize="11.5"
                      fontWeight={selected ? 600 : 400}
                      fontFamily="var(--font-mono)"
                    >
                      {leaseLabel(s)}
                    </text>
                  </g>
                );
              })}
            </svg>
          </div>
        </div>
      </div>

      {/* Bottom readout + legend */}
      <div className="flex flex-wrap items-center justify-between gap-x-4 gap-y-1 border-t border-(--rule) px-3 py-2 text-[12.5px] text-(--ink-2)">
        {selectedLease ? (
          <span className="t-mono text-[12px]">
            {leaseLabel(selectedLease)} → owner = {selectedLease.owner}:{' '}
            {selectedLeaseOutgoing
              .map((e) => {
                const t = leaseById.get(e.to);
                const kind = e.internal ? 'internal' : `owner → ${t?.owner}`;
                return `${e.actions.join('/')} (${kind})`;
              })
              .join('; ')}
          </span>
        ) : activeOwner ? (
          <span className="text-[12.5px]">
            <code className="t-mono text-(--holds)">owner = {activeOwner}</code> maps from {selectedOwnerStates.length}{' '}
            concrete states:{' '}
            <code className="t-mono text-[12px]">
              {selectedOwnerStates.map((s) => `(${leaseLabel(s)})`).join(', ')}
            </code>
          </span>
        ) : (
          <span className="text-(--muted)">
            Hover or tap a state or group to see how concrete states collapse onto <code className="t-mono">owner</code>
            .
          </span>
        )}
        <span className="flex items-center gap-3 text-[12px] text-(--muted)">
          <span className="inline-flex items-center gap-1.5">
            <svg width="16" height="8" aria-hidden="true">
              <line x1="0" y1="4" x2="16" y2="4" stroke="var(--holds)" strokeWidth="1.5" />
            </svg>
            lock step
          </span>
          <span className="inline-flex items-center gap-1.5">
            <svg width="16" height="8" aria-hidden="true">
              <line x1="0" y1="4" x2="16" y2="4" stroke="var(--code-type)" strokeWidth="1.5" strokeDasharray="3 2.5" />
            </svg>
            internal step
          </span>
        </span>
      </div>
    </div>
  );
}
