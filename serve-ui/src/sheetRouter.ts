/* Shared layered box-avoiding edge router and label placer used by both State graph and Refinement sheets.
   Guarantees:
   - No drawn edge path passes through any non-endpoint state box.
   - Reverse edge pairs (a -> b and b -> a) take distinct, separated curves.
   - Multi-layer outer rails on the same side share global anchor bounds and stay at least 12 px apart.
   - Blocked-endpoint horizontal channels stay strictly inside the inter-row gap between adjacent layers.
   - Labels are placed clear of every state box, obstacle box, and previously placed label. */

import { evalSvgPathAt, sampleSvgPathDense } from './stateGraph';

export type RoutedNode = {
  id: number;
  layer: number;
  col: number;
  x: number;
  y: number;
  w: number;
  h: number;
  loopSide: 'left' | 'right' | 'top';
};

export type RoutedEdgeInput = {
  key: string;
  from: number;
  to: number;
};

export type RoutedEdgeGeom = {
  d: string;
  lx: number;
  ly: number;
  anchor: 'start' | 'middle' | 'end';
  railSide?: 1 | -1;
  railX?: number;
};

export type RectBox = {
  x: number;
  y: number;
  w: number;
  h: number;
};

export type PlacedLabel = {
  lx: number;
  ly: number;
  anchor: 'start' | 'middle' | 'end';
  box: RectBox;
};

export type RouteOptions = {
  /** Nominal center-reference width for side tie-breaking (content width before margins). */
  contentW: number;
  /** Left margin offset subtracted from node.x when evaluating side tie-breaking in content coordinates. */
  leftOffset?: number;
  /** Minimum horizontal separation between adjacent multi-layer rails on the same side (floored at 12 px). */
  railStep?: number;
  /** Optional explicit global bounds for outer vertical rails; defaults to outermost boxes of `nodes`. */
  railBounds?: { minLeft: number; maxRight: number };
  /** Base clearance from global outer bounds to lane 0 rail. */
  baseClearance?: number;
  /** Optional extra top/bottom clearance inside inter-row gaps (default 6 px from each box edge). */
  gapPad?: number;
  /** Optional minimum/maximum Y for same-row non-adjacent arches (keeps arches inside band bounds). */
  rowArchBounds?: Map<number, { minY: number; maxY: number }>;
  /** Optional forced side for all multi-layer rails (e.g. when one side is bordered by another panel). */
  preferSide?: 1 | -1;
  /** Optional allow-list of edges that may use outer-margin bow for adjacent upward vertically aligned pairs. */
  allowOuterAdjacentUp?: boolean;
};

/** Deterministic side selection for a multi-layer edge (`|a.layer - b.layer| >= 2`) in content coordinates. */
export function chooseMultiLayerSide(
  a: Pick<RoutedNode, 'id' | 'x' | 'layer'>,
  b: Pick<RoutedNode, 'id' | 'x' | 'layer'>,
  rowA: Pick<RoutedNode, 'id' | 'x'>[],
  rowB: Pick<RoutedNode, 'id' | 'x'>[],
  hasReverse: boolean,
  contentW: number,
  preferSide?: 1 | -1,
): 1 | -1 {
  if (preferSide) return preferSide;
  const down = b.layer > a.layer;
  const aBlockedRight = rowA.some((n) => n.id !== a.id && n.x > a.x);
  const aBlockedLeft = rowA.some((n) => n.id !== a.id && n.x < a.x);
  const bBlockedRight = rowB.some((n) => n.id !== b.id && n.x > b.x);
  const bBlockedLeft = rowB.some((n) => n.id !== b.id && n.x < b.x);
  const rightBlocks = Number(aBlockedRight) + Number(bBlockedRight);
  const leftBlocks = Number(aBlockedLeft) + Number(bBlockedLeft);
  if (rightBlocks < leftBlocks) return 1;
  if (leftBlocks < rightBlocks) return -1;
  if (hasReverse) return down ? -1 : 1;
  return (a.x + b.x) / 2 >= contentW * 0.42 ? 1 : -1;
}

function slotOffset(slot: number, total: number, span: number, fallback: number): number {
  if (total <= 1) return fallback;
  return (slot / (total - 1) - 0.5) * span;
}

function clamp(v: number, lo: number, hi: number): number {
  return Math.max(lo, Math.min(hi, v));
}

function gapKey(l1: number, l2: number): string {
  return l1 < l2 ? `${l1}:${l2}` : `${l2}:${l1}`;
}

/** Counts how many multi-layer rails land on each side and how many blocked channels need each inter-layer gap. */
export function countMultiLayerRails(
  nodes: RoutedNode[],
  edges: RoutedEdgeInput[],
  contentW: number,
  leftOffset = 0,
  preferSide?: 1 | -1,
): { left: number; right: number; gapChannels: Map<string, number> } {
  const byId = new Map(nodes.map((n) => [n.id, n]));
  const byLayer = new Map<number, RoutedNode[]>();
  for (const n of nodes) {
    const list = byLayer.get(n.layer) ?? [];
    list.push(n);
    byLayer.set(n.layer, list);
  }
  const layers = [...byLayer.keys()].sort((a, b) => a - b);
  const layerIndex = new Map(layers.map((l, i) => [l, i]));
  const pairSet = new Set(edges.map((e) => `${e.from}->${e.to}`));
  const shift = (n: RoutedNode) => ({ id: n.id, x: n.x - leftOffset, layer: n.layer });

  let left = 0;
  let right = 0;
  const gapChannels = new Map<string, number>();

  for (const e of edges) {
    if (e.from === e.to) continue;
    const a = byId.get(e.from);
    const b = byId.get(e.to);
    if (!a || !b) continue;
    const ia = layerIndex.get(a.layer) ?? 0;
    const ib = layerIndex.get(b.layer) ?? 0;
    if (Math.abs(ia - ib) < 2) continue;
    const rowA = byLayer.get(a.layer) ?? [];
    const rowB = byLayer.get(b.layer) ?? [];
    const side = chooseMultiLayerSide(
      shift(a),
      shift(b),
      rowA.map(shift),
      rowB.map(shift),
      pairSet.has(`${e.to}->${e.from}`),
      contentW,
      preferSide,
    );
    if (side > 0) right++;
    else left++;
    const dirIdx = ib > ia ? 1 : -1;
    const aBlocked =
      side > 0 ? rowA.some((n) => n.id !== a.id && n.x > a.x) : rowA.some((n) => n.id !== a.id && n.x < a.x);
    const bBlocked =
      side > 0 ? rowB.some((n) => n.id !== b.id && n.x > b.x) : rowB.some((n) => n.id !== b.id && n.x < b.x);
    if (aBlocked) {
      const nextL = layers[ia + dirIdx];
      if (nextL !== undefined) {
        const gk = gapKey(a.layer, nextL);
        gapChannels.set(gk, (gapChannels.get(gk) ?? 0) + 1);
      }
    }
    if (bBlocked) {
      const prevL = layers[ib - dirIdx];
      if (prevL !== undefined) {
        const gk = gapKey(b.layer, prevL);
        gapChannels.set(gk, (gapChannels.get(gk) ?? 0) + 1);
      }
    }
  }
  return { left, right, gapChannels };
}

/** Routes every edge of a layered node diagram with zero box crossings, separated reverse pairs, global >=12px rails,
    and bounded inter-row channels. */
export function routeLayeredEdges<E extends RoutedEdgeInput>(
  nodes: RoutedNode[],
  edges: E[],
  options: RouteOptions,
): { edge: E; geom: RoutedEdgeGeom }[] {
  if (!nodes.length || !edges.length) return [];

  const byId = new Map(nodes.map((n) => [n.id, n]));
  const byLayer = new Map<number, RoutedNode[]>();
  for (const n of nodes) {
    const list = byLayer.get(n.layer) ?? [];
    list.push(n);
    byLayer.set(n.layer, list);
  }
  for (const row of byLayer.values()) row.sort((a, b) => a.x - b.x);

  const layers = [...byLayer.keys()].sort((a, b) => a - b);
  const layerIndex = new Map(layers.map((l, i) => [l, i]));
  const pairSet = new Set(edges.map((e) => `${e.from}->${e.to}`));

  // Track parallel same-direction edges (same from -> to with distinct keys) so they separate cleanly.
  const samePairEdges = new Map<string, string[]>();
  for (const e of edges) {
    const pk = `${e.from}->${e.to}`;
    const list = samePairEdges.get(pk) ?? [];
    list.push(e.key);
    samePairEdges.set(pk, list);
  }

  const leftOffset = options.leftOffset ?? 0;
  const railStep = Math.max(12, options.railStep ?? 22);
  const baseClearance = options.baseClearance ?? (railStep < 22 ? 24 : 36);
  const gapPad = options.gapPad ?? 6;
  const globalMinLeft = options.railBounds?.minLeft ?? Math.min(...nodes.map((n) => n.x - n.w / 2));
  const globalMaxRight = options.railBounds?.maxRight ?? Math.max(...nodes.map((n) => n.x + n.w / 2));

  // Compute exact open vertical strip [gapTop, gapBot] between every pair of consecutive layers.
  const gapStrip = new Map<string, { top: number; bot: number }>();
  for (let i = 0; i < layers.length - 1; i++) {
    const lA = layers[i] as number;
    const lB = layers[i + 1] as number;
    const rowA = byLayer.get(lA) ?? [];
    const rowB = byLayer.get(lB) ?? [];
    const topEdge = Math.max(...rowA.map((n) => n.y + n.h / 2));
    const botEdge = Math.min(...rowB.map((n) => n.y - n.h / 2));
    const pad = Math.min(gapPad, Math.max(2, (botEdge - topEdge) * 0.18));
    gapStrip.set(gapKey(lA, lB), { top: topEdge + pad, bot: botEdge - pad });
  }

  // Pre-assign side, global lane, port slots, and per-gap channel slots for multi-layer edges.
  const shift = (n: RoutedNode) => ({ id: n.id, x: n.x - leftOffset, layer: n.layer });
  const multiSide = new Map<string, 1 | -1>();
  const sideLists: Record<'1' | '-1', { key: string; dist: number; from: number; to: number }[]> = {
    '1': [],
    '-1': [],
  };

  for (const edge of edges) {
    if (edge.from === edge.to) continue;
    const a = byId.get(edge.from);
    const b = byId.get(edge.to);
    if (!a || !b) continue;
    const ia = layerIndex.get(a.layer) ?? 0;
    const ib = layerIndex.get(b.layer) ?? 0;
    const dist = Math.abs(ia - ib);
    if (dist < 2) continue;
    const rowA = byLayer.get(a.layer) ?? [];
    const rowB = byLayer.get(b.layer) ?? [];
    const side = chooseMultiLayerSide(
      shift(a),
      shift(b),
      rowA.map(shift),
      rowB.map(shift),
      pairSet.has(`${edge.to}->${edge.from}`),
      options.contentW,
      options.preferSide,
    );
    multiSide.set(edge.key, side);
    sideLists[String(side) as '1' | '-1'].push({ key: edge.key, dist, from: edge.from, to: edge.to });
  }

  const laneOf = new Map<string, number>();
  for (const sideKey of ['1', '-1'] as const) {
    sideLists[sideKey].sort((x, y) => x.dist - y.dist || x.key.localeCompare(y.key));
    sideLists[sideKey].forEach((entry, idx) => {
      laneOf.set(entry.key, idx);
    });
  }

  const byDest = new Map<string, string[]>();
  const bySrc = new Map<string, string[]>();
  // Track every blocked start/end channel per gap so each channel gets its own y inside [gapTop, gapBot].
  const gapChannelList = new Map<string, string[]>();
  for (const edge of edges) {
    const side = multiSide.get(edge.key);
    if (!side) continue;
    const a = byId.get(edge.from) as RoutedNode;
    const b = byId.get(edge.to) as RoutedNode;
    const ia = layerIndex.get(a.layer) ?? 0;
    const ib = layerIndex.get(b.layer) ?? 0;
    const dirIdx = ib > ia ? 1 : -1;
    const rowA = byLayer.get(a.layer) ?? [];
    const rowB = byLayer.get(b.layer) ?? [];
    const aBlocked =
      side > 0 ? rowA.some((n) => n.id !== a.id && n.x > a.x) : rowA.some((n) => n.id !== a.id && n.x < a.x);
    const bBlocked =
      side > 0 ? rowB.some((n) => n.id !== b.id && n.x > b.x) : rowB.some((n) => n.id !== b.id && n.x < b.x);

    const dKey = `${edge.to}:${side}`;
    const sKey = `${edge.from}:${side}`;
    const dList = byDest.get(dKey) ?? [];
    dList.push(edge.key);
    byDest.set(dKey, dList);
    const sList = bySrc.get(sKey) ?? [];
    sList.push(edge.key);
    bySrc.set(sKey, sList);

    if (aBlocked) {
      const nextL = layers[ia + dirIdx];
      if (nextL !== undefined) {
        const gk = gapKey(a.layer, nextL);
        const list = gapChannelList.get(gk) ?? [];
        list.push(`src:${edge.key}`);
        gapChannelList.set(gk, list);
      }
    }
    if (bBlocked) {
      const prevL = layers[ib - dirIdx];
      if (prevL !== undefined) {
        const gk = gapKey(b.layer, prevL);
        const list = gapChannelList.get(gk) ?? [];
        list.push(`dst:${edge.key}`);
        gapChannelList.set(gk, list);
      }
    }
  }

  for (const list of [...byDest.values(), ...bySrc.values()]) {
    list.sort((x, y) => (laneOf.get(x) ?? 0) - (laneOf.get(y) ?? 0));
  }
  for (const list of gapChannelList.values()) {
    list.sort((x, y) => {
      const kx = x.slice(4);
      const ky = y.slice(4);
      return (laneOf.get(kx) ?? 0) - (laneOf.get(ky) ?? 0) || x.localeCompare(y);
    });
  }

  const gapYFor = (gk: string, token: string): number => {
    const strip = gapStrip.get(gk);
    if (!strip) return 0;
    const list = gapChannelList.get(gk) ?? [token];
    const idx = Math.max(0, list.indexOf(token));
    if (list.length <= 1) return (strip.top + strip.bot) / 2;
    return strip.top + (idx / (list.length - 1)) * (strip.bot - strip.top);
  };

  // Pre-allocate distinct top/bottom face port X positions per (node, face) across ALL edges
  // (blocked multi-layer starts/ends, adjacent-layer edges, and non-adjacent same-row arches)
  // so leaving and arriving ports on the same box side never share a strip.
  type FacePortReq = {
    token: string;
    group: 0 | 1 | 2; // 0 = left-rail, 1 = middle (adjacent / same-row), 2 = right-rail
    sortKey: number;
    tie: number;
    preferredX: number;
    isRail: boolean;
  };
  const facePorts = new Map<string, FacePortReq[]>();
  const addFacePort = (nodeId: number, face: 'top' | 'bot', req: FacePortReq) => {
    const fk = `${nodeId}:${face}`;
    const list = facePorts.get(fk) ?? [];
    list.push(req);
    facePorts.set(fk, list);
  };
  const usesOuterAdjacentUp = (a: RoutedNode, b: RoutedNode, down: boolean): boolean => {
    if (down || !(options.allowOuterAdjacentUp ?? true) || Math.abs(b.x - a.x) > 40) return false;
    const rowA = byLayer.get(a.layer) ?? [];
    const rowB = byLayer.get(b.layer) ?? [];
    const rightOpen =
      !rowA.some((n) => n.id !== a.id && n.x > a.x) && !rowB.some((n) => n.id !== b.id && n.x > b.x);
    const leftOpen =
      !rowA.some((n) => n.id !== a.id && n.x < a.x) && !rowB.some((n) => n.id !== b.id && n.x < b.x);
    return (rightOpen && sideLists['1'].length === 0) || (leftOpen && sideLists['-1'].length === 0);
  };

  for (const edge of edges) {
    if (edge.from === edge.to) continue;
    const a = byId.get(edge.from);
    const b = byId.get(edge.to);
    if (!a || !b) continue;
    const ia = layerIndex.get(a.layer) ?? 0;
    const ib = layerIndex.get(b.layer) ?? 0;
    const hasReverse = pairSet.has(`${edge.to}->${edge.from}`);
    const rowA = byLayer.get(a.layer) ?? [];
    const rowB = byLayer.get(b.layer) ?? [];

    if (ia === ib) {
      const right = b.x > a.x;
      const minX = Math.min(a.x, b.x);
      const maxX = Math.max(a.x, b.x);
      const between = rowA.filter((n) => n.id !== a.id && n.id !== b.id && n.x > minX && n.x < maxX);
      if (between.length > 0) {
        const dir = hasReverse ? (right ? -1 : 1) : -1;
        const face: 'top' | 'bot' = dir < 0 ? 'top' : 'bot';
        const portOffA = Math.min(18, a.w * 0.2);
        const portOffB = Math.min(18, b.w * 0.2);
        addFacePort(a.id, face, {
          token: `src:${edge.key}`,
          group: 1,
          sortKey: b.x,
          tie: right ? 1 : -1,
          preferredX: a.x + (right ? portOffA : -portOffA),
          isRail: false,
        });
        addFacePort(b.id, face, {
          token: `dst:${edge.key}`,
          group: 1,
          sortKey: a.x,
          tie: right ? -1 : 1,
          preferredX: b.x + (right ? -portOffB : portOffB),
          isRail: false,
        });
      }
      continue;
    }

    const down = ib > ia;
    const layerDist = Math.abs(ia - ib);
    if (layerDist >= 2) {
      const side = multiSide.get(edge.key) ?? 1;
      const lane = laneOf.get(edge.key) ?? 0;
      const aBlocked =
        side > 0
          ? rowA.some((n) => n.id !== a.id && n.x > a.x)
          : rowA.some((n) => n.id !== a.id && n.x < a.x);
      const bBlocked =
        side > 0
          ? rowB.some((n) => n.id !== b.id && n.x > b.x)
          : rowB.some((n) => n.id !== b.id && n.x < b.x);
      if (aBlocked) {
        addFacePort(a.id, down ? 'bot' : 'top', {
          token: `src:${edge.key}`,
          group: side < 0 ? 0 : 2,
          sortKey: side < 0 ? -lane : lane,
          tie: -1,
          preferredX: a.x + side * Math.min(18, a.w * 0.18),
          isRail: true,
        });
      }
      if (bBlocked) {
        addFacePort(b.id, down ? 'top' : 'bot', {
          token: `dst:${edge.key}`,
          group: side < 0 ? 0 : 2,
          sortKey: side < 0 ? -lane : lane,
          tie: 1,
          preferredX: b.x + side * Math.min(18, b.w * 0.18),
          isRail: true,
        });
      }
      continue;
    }

    if (usesOuterAdjacentUp(a, b, down)) continue;
    const dx = b.x - a.x;
    const fanA = Math.abs(dx) <= 40 ? 0 : clamp(Math.round(dx * 0.12), -a.w * 0.25, a.w * 0.25);
    const fanB = Math.abs(dx) <= 40 ? 0 : clamp(Math.round(-dx * 0.14), -b.w * 0.25, b.w * 0.25);
    const revShift = hasReverse ? (down ? -13 : 13) : 0;
    addFacePort(a.id, down ? 'bot' : 'top', {
      token: `src:${edge.key}`,
      group: 1,
      sortKey: b.x,
      tie: down ? -1 : 1,
      preferredX: a.x + fanA + revShift,
      isRail: false,
    });
    addFacePort(b.id, down ? 'top' : 'bot', {
      token: `dst:${edge.key}`,
      group: 1,
      sortKey: a.x,
      tie: down ? -1 : 1,
      preferredX: b.x + fanB + revShift,
      isRail: false,
    });
  }

  const assignedPortX = new Map<string, number>();
  for (const [fk, list] of facePorts) {
    const nodeId = Number(fk.split(':')[0]);
    const n = byId.get(nodeId);
    if (!n || !list.length) continue;
    list.sort(
      (p, q) => p.group - q.group || p.sortKey - q.sortKey || p.tie - q.tie || p.token.localeCompare(q.token),
    );
    const pad = list.length >= 6 ? 4 : 6;
    const lo = n.x - n.w / 2 + pad;
    const hi = n.x + n.w / 2 - pad;
    const span = Math.max(0, hi - lo);
    if (list.length === 1) {
      assignedPortX.set(list[0]!.token, clamp(list[0]!.preferredX, lo, hi));
      continue;
    }
    const hasRail = list.some((p) => p.isRail);
    const maxStep = hasRail ? 24 : 20;
    const step = Math.min(maxStep, span / (list.length - 1));
    const total = step * (list.length - 1);
    const startX = n.x - total / 2;
    list.forEach((p, idx) => {
      assignedPortX.set(p.token, clamp(startX + idx * step, lo, hi));
    });
  }

  const out: { edge: E; geom: RoutedEdgeGeom }[] = [];

  for (const edge of edges) {
    const a = byId.get(edge.from);
    const b = byId.get(edge.to);
    if (!a || !b) continue;

    const hasReverse = pairSet.has(`${edge.to}->${edge.from}`);
    const dupList = samePairEdges.get(`${edge.from}->${edge.to}`) ?? [edge.key];
    const dupIdx = Math.max(0, dupList.indexOf(edge.key));
    const dupShift = dupList.length > 1 ? (dupIdx - (dupList.length - 1) / 2) * 14 : 0;

    // 1. Self-loop
    if (a.id === b.id) {
      if (a.loopSide === 'right') {
        const x = a.x + a.w / 2;
        out.push({
          edge,
          geom: {
            d: `M ${x} ${a.y - 6} C ${x + 26} ${a.y - 18} ${x + 26} ${a.y + 18} ${x + 2} ${a.y + 6}`,
            lx: x + 28,
            ly: a.y + 4,
            anchor: 'start',
          },
        });
      } else if (a.loopSide === 'top') {
        const y = a.y - a.h / 2;
        out.push({
          edge,
          geom: {
            d: `M ${a.x - 10} ${y} C ${a.x - 24} ${y - 22} ${a.x + 24} ${y - 22} ${a.x + 10} ${y - 2}`,
            lx: a.x,
            ly: y - 18,
            anchor: 'middle',
          },
        });
      } else {
        const x = a.x - a.w / 2;
        out.push({
          edge,
          geom: {
            d: `M ${x} ${a.y - 6} C ${x - 26} ${a.y - 18} ${x - 26} ${a.y + 18} ${x - 2} ${a.y + 6}`,
            lx: x - 28,
            ly: a.y + 4,
            anchor: 'end',
          },
        });
      }
      continue;
    }

    const ia = layerIndex.get(a.layer) ?? 0;
    const ib = layerIndex.get(b.layer) ?? 0;
    const rowA = byLayer.get(a.layer) ?? [];
    const rowB = byLayer.get(b.layer) ?? [];

    // 2. Same horizontal row
    if (ia === ib) {
      const right = b.x > a.x;
      const minX = Math.min(a.x, b.x);
      const maxX = Math.max(a.x, b.x);
      const between = rowA.filter((n) => n.id !== a.id && n.id !== b.id && n.x > minX && n.x < maxX);
      const dir = hasReverse ? (right ? -1 : 1) : -1;

      if (between.length === 0) {
        const x1 = right ? a.x + a.w / 2 : a.x - a.w / 2;
        const x2 = right ? b.x - b.w / 2 - 2 : b.x + b.w / 2 + 2;
        const mx = (x1 + x2) / 2;
        const cy = a.y + dir * (22 + Math.abs(dupShift));
        const d = `M ${x1} ${a.y + dir * 5} Q ${mx} ${cy} ${x2} ${b.y + dir * 5}`;
        out.push({
          edge,
          geom: {
            d,
            lx: x1 + (x2 - x1) * (hasReverse ? 0.38 : 0.5),
            ly: dir < 0 ? a.y - 18 : a.y + 24,
            anchor: 'middle',
          },
        });
      } else {
        // Non-adjacent same-row edge: exit top or bottom and arch cleanly clear of every box in the row.
        const rowTop = Math.min(...rowA.map((n) => n.y - n.h / 2));
        const rowBot = Math.max(...rowA.map((n) => n.y + n.h / 2));
        const portOffA = Math.min(18, a.w * 0.2);
        const portOffB = Math.min(18, b.w * 0.2);
        const x1 =
          assignedPortX.get(`src:${edge.key}`) ??
          clamp(a.x + (right ? portOffA : -portOffA) + dupShift * 0.5, a.x - a.w / 2 + 6, a.x + a.w / 2 - 6);
        const x2 =
          assignedPortX.get(`dst:${edge.key}`) ??
          clamp(b.x + (right ? -portOffB : portOffB) + dupShift * 0.5, b.x - b.w / 2 + 6, b.x + b.w / 2 - 6);
        const y1 = a.y + dir * (a.h / 2);
        const y2 = b.y + dir * (b.h / 2 + 2);
        const colSpan = Math.max(2, between.length + 1);
        const rawArch = dir < 0 ? rowTop - 22 - (colSpan - 2) * 14 : rowBot + 22 + (colSpan - 2) * 14;
        let ctrlY = rawArch;
        // Clamp arch strictly inside the adjacent inter-layer gap (or custom rowArchBounds) so it never touches neighbor rows.
        const customBounds = options.rowArchBounds?.get(a.layer);
        if (dir < 0) {
          const prevL = layers[ia - 1];
          const prevStrip = prevL !== undefined ? gapStrip.get(gapKey(prevL, a.layer)) : undefined;
          const minAllowed = customBounds?.minY ?? prevStrip?.top ?? rawArch;
          ctrlY = Math.max(minAllowed, Math.min(rowTop - 10, rawArch));
        } else {
          const nextL = layers[ia + 1];
          const nextStrip = nextL !== undefined ? gapStrip.get(gapKey(a.layer, nextL)) : undefined;
          const maxAllowed = customBounds?.maxY ?? nextStrip?.bot ?? rawArch;
          ctrlY = Math.min(maxAllowed, Math.max(rowBot + 10, rawArch));
        }
        const d = `M ${x1} ${y1} C ${x1} ${ctrlY} ${x2} ${ctrlY} ${x2} ${y2}`;
        const pt = evalSvgPathAt(d, 0.28);
        out.push({
          edge,
          geom: {
            d,
            lx: pt.x + (right ? 6 : -6),
            ly: dir < 0 ? pt.y - 6 : pt.y + 12,
            anchor: right ? 'start' : 'end',
          },
        });
      }
      continue;
    }

    const down = ib > ia;
    const dirY = down ? 1 : -1;
    const layerDist = Math.abs(ia - ib);

    // 3. Multi-layer edge (skips >= 1 intermediate row): global outer rail + bounded per-gap horizontal channels.
    if (layerDist >= 2) {
      const side = multiSide.get(edge.key) ?? 1;
      const lane = laneOf.get(edge.key) ?? 0;
      const clearance = baseClearance + lane * railStep;
      const outerX = side > 0 ? globalMaxRight + clearance : globalMinLeft - clearance;

      const aBlocked =
        side > 0
          ? rowA.some((n) => n.id !== a.id && n.x > a.x)
          : rowA.some((n) => n.id !== a.id && n.x < a.x);
      const bBlocked =
        side > 0
          ? rowB.some((n) => n.id !== b.id && n.x > b.x)
          : rowB.some((n) => n.id !== b.id && n.x < b.x);

      const sList = bySrc.get(`${edge.from}:${side}`) ?? [edge.key];
      const dList = byDest.get(`${edge.to}:${side}`) ?? [edge.key];
      const outSlot = Math.max(0, sList.indexOf(edge.key));
      const outTotal = sList.length;
      const inSlot = Math.max(0, dList.indexOf(edge.key));
      const inTotal = dList.length;
      const r = 12;

      let startCmd: string;
      let yRailStart: number;
      if (!aBlocked) {
        const x1 = a.x + side * (a.w / 2);
        const y1 = a.y + dirY * slotOffset(outSlot, outTotal, Math.min(16, Math.max(10, a.h - 10)), 4);
        yRailStart = y1 + dirY * r;
        startCmd = `M ${x1} ${y1} L ${outerX - side * r} ${y1} Q ${outerX} ${y1} ${outerX} ${yRailStart}`;
      } else {
        const x1 =
          assignedPortX.get(`src:${edge.key}`) ??
          clamp(
            a.x + side * Math.min(a.w * 0.36, Math.min(18, a.w * 0.18) + (outSlot - (outTotal - 1) / 2) * 10),
            a.x - a.w / 2 + 6,
            a.x + a.w / 2 - 6,
          );
        const y1 = a.y + dirY * (a.h / 2);
        const nextL = layers[ia + dirY] as number;
        const yChanA = gapYFor(gapKey(a.layer, nextL), `src:${edge.key}`);
        const rA = Math.min(8, Math.max(2, Math.abs(yChanA - y1) / 2));
        yRailStart = yChanA + dirY * r;
        startCmd = `M ${x1} ${y1} L ${x1} ${yChanA - dirY * rA} Q ${x1} ${yChanA} ${x1 + side * rA} ${yChanA} L ${outerX - side * r} ${yChanA} Q ${outerX} ${yChanA} ${outerX} ${yRailStart}`;
      }

      let endCmd: string;
      if (!bBlocked) {
        const x2 = b.x + side * (b.w / 2 + 2);
        const y2 =
          b.y +
          (inTotal > 1
            ? dirY * slotOffset(inSlot, inTotal, Math.min(16, Math.max(12, b.h - 10)), -4)
            : -dirY * 4);
        const yRailEnd = y2 - dirY * r;
        endCmd = `L ${outerX} ${yRailEnd} Q ${outerX} ${y2} ${outerX - side * r} ${y2} L ${x2} ${y2}`;
      } else {
        const x2 =
          assignedPortX.get(`dst:${edge.key}`) ??
          clamp(
            b.x + side * Math.min(b.w * 0.36, Math.min(18, b.w * 0.18) + (inSlot - (inTotal - 1) / 2) * 10),
            b.x - b.w / 2 + 6,
            b.x + b.w / 2 - 6,
          );
        const y2 = b.y - dirY * (b.h / 2 + 2);
        const prevL = layers[ib - dirY] as number;
        const yChanB = gapYFor(gapKey(b.layer, prevL), `dst:${edge.key}`);
        const rB = Math.min(8, Math.max(2, Math.abs(yChanB - y2) / 2));
        const yRailEnd = yChanB - dirY * r;
        endCmd = `L ${outerX} ${yRailEnd} Q ${outerX} ${yChanB} ${outerX - side * r} ${yChanB} L ${x2 + side * rB} ${yChanB} Q ${x2} ${yChanB} ${x2} ${yChanB + dirY * rB} L ${x2} ${y2}`;
      }

      const d = `${startCmd} ${endCmd}`;
      out.push({
        edge,
        geom: {
          d,
          lx: outerX + side * 8,
          ly: yRailStart + dirY * 14,
          anchor: side > 0 ? 'start' : 'end',
          railSide: side,
          railX: outerX,
        },
      });
      continue;
    }

    // 4. Adjacent-layer edge (|ia - ib| === 1): strictly inside the open gap between the two rows, with symmetric reverse separation.
    const gk = gapKey(a.layer, b.layer);
    const strip = gapStrip.get(gk);
    const topEdge = strip ? strip.top : Math.max(...(down ? rowA : rowB).map((n) => n.y + n.h / 2)) + 6;
    const botEdge = strip ? strip.bot : Math.min(...(down ? rowB : rowA).map((n) => n.y - n.h / 2)) - 6;

    // Optional clean outer-margin bow for vertically aligned adjacent upward edge (e.g. lasso 4 -> 3) when no rails crowd that side.
    if (!down && (options.allowOuterAdjacentUp ?? true) && Math.abs(b.x - a.x) <= 40) {
      const rightOpen =
        !rowA.some((n) => n.id !== a.id && n.x > a.x) && !rowB.some((n) => n.id !== b.id && n.x > b.x);
      const leftOpen =
        !rowA.some((n) => n.id !== a.id && n.x < a.x) && !rowB.some((n) => n.id !== b.id && n.x < b.x);
      const canRight = rightOpen && sideLists['1'].length === 0;
      const canLeft = leftOpen && sideLists['-1'].length === 0;
      if (canRight || canLeft) {
        const side: 1 | -1 = canRight && (a.x - leftOffset >= options.contentW * 0.42 || !canLeft) ? 1 : -1;
        const x1 = a.x + side * (a.w / 2);
        const x2 = b.x + side * (b.w / 2 + 2);
        const ctrlX = side > 0 ? Math.max(x1, x2) + 34 : Math.min(x1, x2) - 34;
        const cy = (a.y + b.y) / 2;
        const d = `M ${x1} ${a.y - 3} Q ${ctrlX} ${cy} ${x2} ${b.y + 3}`;
        const pt = evalSvgPathAt(d, 0.3);
        out.push({
          edge,
          geom: {
            d,
            lx: pt.x + side * 8,
            ly: pt.y + 3,
            anchor: side > 0 ? 'start' : 'end',
          },
        });
        continue;
      }
    }

    // Strict horizontal and vertical separation via unified per-face ports (leaving/arriving and blocked-rail ports are all distinct).
    const revShift = hasReverse ? (down ? -13 : 13) : 0;
    const dx = b.x - a.x;
    const fanA = Math.abs(dx) <= 40 ? 0 : clamp(Math.round(dx * 0.12), -a.w * 0.25, a.w * 0.25);
    const fanB = Math.abs(dx) <= 40 ? 0 : clamp(Math.round(-dx * 0.14), -b.w * 0.25, b.w * 0.25);
    const x1 =
      assignedPortX.get(`src:${edge.key}`) ??
      clamp(a.x + fanA + revShift + dupShift, a.x - a.w / 2 + 6, a.x + a.w / 2 - 6);
    const x2 =
      assignedPortX.get(`dst:${edge.key}`) ??
      clamp(b.x + fanB + revShift + dupShift, b.x - b.w / 2 + 6, b.x + b.w / 2 - 6);
    const y1 = down ? a.y + a.h / 2 : a.y - a.h / 2;
    const y2 = down ? b.y - b.h / 2 - 2 : b.y + b.h / 2 + 2;
    const my = hasReverse
      ? down
        ? topEdge + (botEdge - topEdge) * 0.34
        : topEdge + (botEdge - topEdge) * 0.66
      : (topEdge + botEdge) / 2;
    const bow = hasReverse && Math.abs(x2 - x1) <= 6 ? (down ? -6 : 6) : 0;
    const d = `M ${x1} ${y1} C ${x1 + bow} ${my} ${x2 + bow} ${my} ${x2} ${y2}`;
    const pt = evalSvgPathAt(d, 0.28);
    const goRight = x2 >= x1;
    out.push({
      edge,
      geom: {
        d,
        lx: pt.x + (goRight ? 7 : -7),
        ly: pt.y + 3,
        anchor: goRight ? 'start' : 'end',
      },
    });
  }

  return out;
}

/** Approximate SVG bounding box of a monospace edge label. */
export function labelRect(
  lx: number,
  ly: number,
  anchor: 'start' | 'middle' | 'end',
  text: string,
  fontSize = 11,
): RectBox {
  const chW = fontSize * 0.64;
  const w = Math.max(12, Math.ceil(text.length * chW) + 4);
  const h = Math.ceil(fontSize * 1.25);
  const x = anchor === 'start' ? lx - 2 : anchor === 'end' ? lx - w + 2 : lx - w / 2;
  const y = ly - fontSize;
  return { x, y, w, h };
}

export function rectsOverlap(a: RectBox, b: RectBox, pad = 2): boolean {
  return a.x - pad < b.x + b.w && a.x + a.w + pad > b.x && a.y - pad < b.y + b.h && a.y + a.h + pad > b.y;
}

export function rectInsideBounds(box: RectBox, bounds: RectBox): boolean {
  return (
    box.x >= bounds.x &&
    box.y >= bounds.y &&
    box.x + box.w <= bounds.x + bounds.w &&
    box.y + box.h <= bounds.y + bounds.h
  );
}

/** Minimum Euclidean distance from a rectangle to a polyline sampled from an SVG path. */
export function boxToPathDistance(box: RectBox, pts: { x: number; y: number }[]): number {
  let minD = Number.POSITIVE_INFINITY;
  const x2 = box.x + box.w;
  const y2 = box.y + box.h;
  for (const pt of pts) {
    const dx = pt.x < box.x ? box.x - pt.x : pt.x > x2 ? pt.x - x2 : 0;
    const dy = pt.y < box.y ? box.y - pt.y : pt.y > y2 ? pt.y - y2 : 0;
    const d = Math.hypot(dx, dy);
    if (d < minD) minD = d;
    if (minD === 0) return 0;
  }
  return minD;
}

export type PlaceLabelsOptions = {
  /** Maximum allowed distance (px) from a label's box to its own path. Labels with no qualifying spot are omitted. */
  maxDist?: number;
  /** Dense sampled points for every drawn path in the sheet (key -> points), enforcing nearer-to-own-path than any other path. */
  allPaths?: Map<string, { x: number; y: number }[]>;
  /** When true, prefer placing non-self-loop labels near the arrow's source end (t <= 0.34) and > 12 px from any other arrow. */
  preferSource?: boolean;
};

/** Places edge labels clear of obstacles and other labels. When `options.maxDist` is set, a label is placed ONLY within
    `maxDist` of its own path, strictly inside `item.bounds` (if given), and nearer its own path than any other path;
    otherwise it is omitted (to be shown on hover/selection). */
export function placeLabelsWithoutOverlap(
  items: {
    key: string;
    text: string;
    geom: RoutedEdgeGeom;
    fontSize?: number;
    bounds?: RectBox;
    selfLoop?: boolean;
  }[],
  obstacles: RectBox[],
  options?: PlaceLabelsOptions,
): Map<string, PlacedLabel> {
  const placed = new Map<string, PlacedLabel>();
  const taken: RectBox[] = [];
  const maxDist = options?.maxDist;
  const allPaths = options?.allPaths;
  const preferSource = Boolean(options?.preferSource);

  for (const item of items) {
    const fs = item.fontSize ?? 11;
    const { geom, text, bounds } = item;
    const ownPts = allPaths?.get(item.key) ?? sampleSvgPathDense(geom.d, 2);
    const candidates: { lx: number; ly: number; anchor: 'start' | 'middle' | 'end'; t: number }[] = [
      { lx: geom.lx, ly: geom.ly, anchor: geom.anchor, t: 0.5 },
    ];
    for (const t of [0.16, 0.22, 0.28, 0.34, 0.42, 0.5, 0.58, 0.66, 0.75, 0.82]) {
      const pt = evalSvgPathAt(geom.d, t);
      candidates.push(
        { lx: pt.x, ly: pt.y - 4, anchor: 'middle', t },
        { lx: pt.x, ly: pt.y - 5, anchor: 'middle', t },
        { lx: pt.x, ly: pt.y - 6, anchor: 'middle', t },
        { lx: pt.x, ly: pt.y - 8, anchor: 'middle', t },
        { lx: pt.x - 4, ly: pt.y - 6, anchor: 'start', t },
        { lx: pt.x + 4, ly: pt.y - 6, anchor: 'end', t },
        { lx: pt.x, ly: pt.y - 10, anchor: 'middle', t },
        { lx: pt.x, ly: pt.y + fs + 2, anchor: 'middle', t },
        { lx: pt.x, ly: pt.y + fs + 3, anchor: 'middle', t },
        { lx: pt.x, ly: pt.y + fs + 5, anchor: 'middle', t },
        { lx: pt.x - 4, ly: pt.y + fs + 3, anchor: 'start', t },
        { lx: pt.x + 4, ly: pt.y + fs + 3, anchor: 'end', t },
        { lx: pt.x, ly: pt.y + fs + 7, anchor: 'middle', t },
        { lx: pt.x + 4, ly: pt.y + 3, anchor: 'start', t },
        { lx: pt.x - 4, ly: pt.y + 3, anchor: 'end', t },
        { lx: pt.x + 4, ly: pt.y - 3, anchor: 'start', t },
        { lx: pt.x - 4, ly: pt.y - 3, anchor: 'end', t },
        { lx: pt.x + 6, ly: pt.y + 3, anchor: 'start', t },
        { lx: pt.x - 6, ly: pt.y + 3, anchor: 'end', t },
        { lx: pt.x + 8, ly: pt.y + 3, anchor: 'start', t },
        { lx: pt.x - 8, ly: pt.y + 3, anchor: 'end', t },
        { lx: pt.x + 6, ly: pt.y - 5, anchor: 'start', t },
        { lx: pt.x - 6, ly: pt.y - 5, anchor: 'end', t },
        { lx: pt.x + 6, ly: pt.y + fs + 3, anchor: 'start', t },
        { lx: pt.x - 6, ly: pt.y + fs + 3, anchor: 'end', t },
        { lx: pt.x + 10, ly: pt.y + 3, anchor: 'start', t },
        { lx: pt.x - 10, ly: pt.y + 3, anchor: 'end', t },
      );
    }

    let best: PlacedLabel | null = null;
    let bestScore = Number.POSITIVE_INFINITY;
    const obsPad = maxDist !== undefined ? 1 : 2;

    for (const cand of candidates) {
      const box = labelRect(cand.lx, cand.ly, cand.anchor, text, fs);
      if (bounds && !rectInsideBounds(box, bounds)) continue;
      if (obstacles.some((obs) => rectsOverlap(box, obs, obsPad))) continue;
      if (taken.some((prev) => rectsOverlap(box, prev, 2))) continue;

      const ownDist = boxToPathDistance(box, ownPts);
      // Keep every shown label strictly clear of its own wire (never sitting on top of the stroke).
      if (ownDist < 2) continue;
      if (maxDist !== undefined && ownDist > maxDist) continue;

      let nearestOther = Number.POSITIVE_INFINITY;
      if (allPaths) {
        for (const [k, pts] of allPaths) {
          if (k === item.key) continue;
          const d = boxToPathDistance(box, pts);
          if (d < nearestOther) nearestOther = d;
        }
        if (nearestOther < 2 || ownDist >= nearestOther) continue;
      }

      // Prefer labels sitting ~4 px clear of their own path and maximally clear of every other path.
      // Strongly penalize spots that hug a competing arrow (including self-loop labels),
      // and tie non-self-loop labels toward their arrow's source end.
      const margin = Number.isFinite(nearestOther) ? Math.min(40, nearestOther - ownDist) : 0;
      const nearConflict = !preferSource
        ? nearestOther < 3
          ? 24
          : 0
        : nearestOther < 5
          ? 40
          : nearestOther <= 12
            ? 18
            : 0;
      const srcPt = ownPts[0];
      const srcDist =
        preferSource && !item.selfLoop && srcPt
          ? Math.min(80, Math.hypot(box.x + box.w / 2 - srcPt.x, box.y + box.h / 2 - srcPt.y))
          : 0;
      const sourceBias = preferSource && !item.selfLoop ? cand.t * 14 + srcDist * 0.08 : 0;
      const score = Math.abs(ownDist - 4) * 1.8 + nearConflict + sourceBias - margin * 0.5;
      if (score < bestScore) {
        bestScore = score;
        best = { lx: cand.lx, ly: cand.ly, anchor: cand.anchor, box };
      }
    }

    if (best) {
      placed.set(item.key, best);
      taken.push(best.box);
    }
  }
  return placed;
}
