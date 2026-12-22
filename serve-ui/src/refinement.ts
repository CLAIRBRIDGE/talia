// Pure formatting, state classification, and layout for the workbench Refinement sheet.
import { count, formatValue } from './format';
import {
  countMultiLayerRails,
  labelRect,
  type PlacedLabel,
  placeLabelsWithoutOverlap,
  type RectBox,
  type RoutedEdgeGeom,
  routeLayeredEdges,
} from './sheetRouter';
import { sampleSvgPathDense } from './stateGraph';
import type {
  RefinementAnswer,
  RefinementCrossing,
  RefinementError,
  RefinementGroup,
  RefinementInternal,
  RefinementOmittedReason,
  RefinementState,
  RefinementViewData,
  RefinesClause,
  Value,
} from './types';

export const MAX_DRAWN_STATES = 24;
export const MAX_DRAWN_BANDS = 10;
const MONO_CH = 6.2;

/** Concise display of a checker value inside state and group boxes. */
export function compactValue(value: Value | undefined): string {
  if (value && typeof value === 'object' && 'record' in value) {
    const entries = Object.entries(value.fields ?? {});
    if (!entries.length) return value.record;
    if (entries.length === 1 && entries[0]?.[0] === 'value') {
      return `${value.record}(${compactValue(entries[0][1])})`;
    }
    return `${value.record}(${entries.map(([k, v]) => `${k}: ${compactValue(v)}`).join(', ')})`;
  }
  return formatValue(value);
}

/** Display label of a mapped group's key (never used as an identity key: groups are always indexed by position). */
export function formatMappedKey(key: Record<string, Value>): {
  header: string | null;
  text: string;
} {
  const entries = Object.entries(key);
  if (!entries.length) return { header: null, text: '{}' };
  if (entries.length === 1) {
    const [name, val] = entries[0] as [string, Value];
    return { header: name, text: compactValue(val) };
  }
  return {
    header: null,
    text: entries.map(([name, val]) => `${name}=${compactValue(val)}`).join(', '),
  };
}

/** Display label of one concrete state's values inside a mapped band. */
export function formatConcreteValues(values: Record<string, Value>): string {
  const entries = Object.entries(values);
  if (!entries.length) return '{}';
  if (entries.length === 1) {
    const [name, val] = entries[0] as [string, Value];
    return `${name}=${compactValue(val)}`;
  }
  return entries.map(([name, val]) => `${name}=${compactValue(val)}`).join(', ');
}

/** Strips module qualifier (`lease_lock.acquire` -> `acquire`) for compact edge labels. */
export function shortAction(name: string): string {
  const dot = name.lastIndexOf('.');
  return dot >= 0 ? name.slice(dot + 1) : name;
}

/** Formats an action-count map (`{ release: 2, tick: 1 }` -> `release ×2, tick ×1`). */
export function formatActionCounts(actions: Record<string, number>, maxItems = 3): string {
  const entries = Object.entries(actions).sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]));
  if (!entries.length) return '';
  const shown = entries.slice(0, maxItems).map(([name, n]) => `${shortAction(name)}${n > 1 ? ` ×${n}` : ''}`);
  if (entries.length > maxItems) shown.push(`+${entries.length - maxItems} more`);
  return shown.join(', ');
}

/** Formats a byte count cleanly (`200000` -> `200 KB`). */
export function formatBytes(bytes: number): string {
  if (bytes >= 1_000_000) return `${(bytes / 1_000_000).toFixed(1)} MB`;
  if (bytes >= 1_000) return `${Math.round(bytes / 1_000)} KB`;
  return `${bytes} B`;
}

/** Formats the `maps` list of a `refines` clause as compact lines. */
export function formatMapsLines(clause: RefinesClause): string[] {
  return clause.maps.map((m) =>
    m.text == null ? `${m.state} = (no source text)` : `${m.state} = ${m.text.replace(/\s+/g, ' ').trim()}`,
  );
}

/** Three-state outcome for `reference_step` and `reference_init`: never reads missing or `null` as `true` or `false`. */
export type ReferenceCheckState = 'allowed' | 'forbidden' | 'error';

export function checkStateOf(val: boolean | null | undefined): ReferenceCheckState {
  if (val === true) return 'allowed';
  if (val === false) return 'forbidden';
  return 'error';
}

function indexErrors(errors: RefinementError[] | undefined): {
  initByState: Map<number, string>;
  stepByEdge: Map<string, string>;
} {
  const initByState = new Map<number, string>();
  const stepByEdge = new Map<string, string>();
  for (const err of errors ?? []) {
    if (err.check === 'init') {
      if (!initByState.has(err.state)) initByState.set(err.state, err.error);
    } else if (err.check === 'step') {
      const exact = `${err.from}->${err.to}:${err.action}`;
      const pair = `${err.from}->${err.to}`;
      if (!stepByEdge.has(exact)) stepByEdge.set(exact, err.error);
      if (!stepByEdge.has(pair)) stepByEdge.set(pair, err.error);
    }
  }
  return { initByState, stepByEdge };
}

/** Truthful human sentence for every `omitted` reason the server can return (including unknown future values). */
export function omittedSentence(reason: string): string {
  switch (reason) {
    case 'indexed':
      return 'Not available in beta for indexed mapped instances (or instances reached through an indexed instance).';
    case 'symmetric':
      return 'Not available under symmetric (the kept graph holds one representative per orbit). Check a spec without symmetric.';
    case 'unproved_view':
      return 'Not available under a view that Talia did not prove safe. Check a spec without that view.';
    case 'too_many_states':
      return 'Not available: the explored state graph exceeded the graph limit.';
    case 'too_many_groups':
      return 'Not available: the maps produce too many distinct values (counts view exceeds 1 MB).';
    case 'incomplete':
      return 'Not available: the check stopped before completing the state graph. Run with a larger budget.';
    case 'engine':
      return 'Not available with TLC (requires a native check graph). Start the server without --engine tlc.';
    case 'not_requested':
      return 'No state graph was kept for this check run. Choose one scenario and press Run check.';
    case 'not_run':
      return 'No kept check matches this selection (checks that stopped or raised a tool error are not kept). Press Run check.';
    case 'report_file':
      return 'Not available for a saved --report file (requires a live check run).';
    case 'scenarios':
      return 'Not available across multiple scenarios at once; choose one scenario.';
    case 'specs':
      return 'Not available across multiple specs (their graphs are merged). Check this refinement property alone.';
    default:
      return `Refinement view is not available (${reason}).`;
  }
}

export function isOmitted(answer: RefinementAnswer): answer is {
  protocol?: string;
  instance: string;
  omitted: RefinementOmittedReason;
} {
  return typeof answer.omitted === 'string';
}

export type PlacedGroupNode = {
  index: number;
  label: string;
  fullLabel: string;
  header: string | null;
  x: number;
  y: number;
  w: number;
  h: number;
  initial: number;
  initialFailed: number;
  initialError: number;
  count: number;
};

export type PlacedBand = {
  index: number;
  label: string;
  x: number;
  y: number;
  w: number;
  h: number;
  count: number;
  initial: number;
  initialFailed: number;
  initialError: number;
  internal: RefinementInternal | null;
};

export type PlacedConcreteState = {
  id: number;
  group: number;
  layer: number;
  col: number;
  label: string;
  fullLabel: string;
  x: number;
  y: number;
  w: number;
  h: number;
  initial: boolean;
  referenceInit: ReferenceCheckState | null;
  referenceInitError?: string;
  loopSide: 'left' | 'right' | 'top';
};

export type CollapsedConcreteEdge = {
  key: string;
  from: number;
  to: number;
  fromGroup: number;
  toGroup: number;
  actions: string[];
  internal: boolean;
  stepState: ReferenceCheckState;
  stepError?: string;
};

export type RefinementLayout = {
  mode: 'detailed' | 'summary';
  leftW: number;
  leftSkipRailOffsetL: number;
  leftSkipRailOffsetR: number;
  rightX: number;
  rightW: number;
  bodyW: number;
  bodyH: number;
  railStep: number;
  leftRailReserve: number;
  rightRailReserve: number;
  groupHeader: string | null;
  groups: PlacedGroupNode[];
  bands: PlacedBand[];
  states: PlacedConcreteState[];
  concreteEdges: CollapsedConcreteEdge[];
  crossings: RefinementCrossing[];
  crossingErrorByIndex: Map<number, string>;
  internalByGroup: Map<number, RefinementInternal>;
};

function collapseConcreteEdges(
  data: RefinementViewData,
  stepByEdge: Map<string, string>,
): CollapsedConcreteEdge[] {
  const byKey = new Map<string, CollapsedConcreteEdge>();
  for (const item of data.internal) {
    for (const [from, to, action] of item.edges ?? []) {
      const key = `int:${from}->${to}`;
      const cur = byKey.get(key);
      if (cur) {
        if (!cur.actions.includes(action)) cur.actions.push(action);
      } else {
        byKey.set(key, {
          key,
          from,
          to,
          fromGroup: item.group,
          toGroup: item.group,
          actions: [action],
          internal: true,
          stepState: 'allowed',
        });
      }
    }
  }
  for (const item of data.crossing) {
    const stepState = checkStateOf(item.reference_step);
    for (const [from, to, action] of item.edges ?? []) {
      const stepError =
        stepState === 'error'
          ? (stepByEdge.get(`${from}->${to}:${action}`) ?? stepByEdge.get(`${from}->${to}`))
          : undefined;
      const key = `cross:${stepState}:${from}->${to}`;
      const cur = byKey.get(key);
      if (cur) {
        if (!cur.actions.includes(action)) cur.actions.push(action);
        if (!cur.stepError && stepError) cur.stepError = stepError;
      } else {
        byKey.set(key, {
          key,
          from,
          to,
          fromGroup: item.from,
          toGroup: item.to,
          actions: [action],
          internal: false,
          stepState,
          stepError,
        });
      }
    }
  }
  return [...byKey.values()];
}

function clampLabel(text: string, maxChars: number): string {
  return text.length > maxChars ? `${text.slice(0, maxChars - 1)}…` : text;
}

/** Deterministic SVG layout for a non-omitted `POST /api/refinement` response.
    Reads `data.form` directly (`full` vs `counts`) and never guesses.
    When `maxWidth` is given, wraps concrete state bands to 2 per row (if needed) so the sheet fits inside free desktop width. */
export function layoutRefinement(data: RefinementViewData, maxWidth?: number): RefinementLayout {
  const { initByState, stepByEdge } = indexErrors(data.errors);
  const crossingErrorByIndex = new Map<number, string>();
  const firstStepErr = data.errors?.find((e) => e.check === 'step')?.error;
  data.crossing.forEach((c, idx) => {
    if (checkStateOf(c.reference_step) !== 'error') return;
    for (const [from, to, action] of c.edges ?? []) {
      const msg = stepByEdge.get(`${from}->${to}:${action}`) ?? stepByEdge.get(`${from}->${to}`);
      if (msg) {
        crossingErrorByIndex.set(idx, msg);
        return;
      }
    }
    if (firstStepErr) crossingErrorByIndex.set(idx, firstStepErr);
  });

  const internalByGroup = new Map<number, RefinementInternal>();
  for (const item of data.internal) internalByGroup.set(item.group, item);

  const formattedKeys = data.groups.map((g) => formatMappedKey(g.key));
  const sharedHeader =
    formattedKeys.length > 0 &&
    formattedKeys[0]?.header !== null &&
    formattedKeys.every((k) => k.header === formattedKeys[0]?.header)
      ? formattedKeys[0].header
      : null;

  const canDrawDetailed =
    data.form === 'full' &&
    Array.isArray(data.states) &&
    data.states.length > 0 &&
    data.states.length <= MAX_DRAWN_STATES &&
    data.groups.length <= MAX_DRAWN_BANDS;

  // Left column (Mapped states reached): width sized separately for left (downward) and right (upward) crossings,
  // reserving clean rail corridors so outer skip arcs never cross inner crossing labels.
  const maxGroupChars = Math.max(6, ...formattedKeys.map((k) => Math.min(26, k.text.length)));
  const groupBoxW = Math.max(70, Math.min(196, Math.round(maxGroupChars * MONO_CH + 16)));
  const crossingLabelText = (c: RefinementCrossing) => {
    const st = checkStateOf(c.reference_step);
    const prefix = st === 'forbidden' ? '✗ ' : st === 'error' ? '? ' : '';
    return `${prefix}${formatActionCounts(c.actions, 2)}`;
  };
  const crossingLabelW = (c: RefinementCrossing) => labelRect(0, 0, 'start', crossingLabelText(c), 11).w;
  const pairCounts = new Map<string, number>();
  for (const c of data.crossing) {
    const k = `${c.from}->${c.to}`;
    pairCounts.set(k, (pairCounts.get(k) ?? 0) + 1);
  }
  const sideSpec = (list: RefinementCrossing[]) => {
    const inner = list.filter((c) => Math.abs(c.to - c.from) <= 1);
    const outer = list.filter((c) => Math.abs(c.to - c.from) >= 2);
    const maxInnerSlots = Math.max(1, ...inner.map((c) => pairCounts.get(`${c.from}->${c.to}`) ?? 1));
    const innerXOff = Math.min(20, groupBoxW / 4);
    const innerApex = innerXOff + (30 + (maxInnerSlots - 1) * 20) / 2;
    const maxInnerW = inner.length ? Math.max(...inner.map(crossingLabelW)) : 0;
    const maxOuterW = outer.length ? Math.max(...outer.map(crossingLabelW)) : 0;
    const skipRailOffset = outer.length
      ? Math.ceil(
          Math.max(
            groupBoxW / 2 + 28,
            maxInnerW > 0 ? innerApex + maxInnerW + 12 : groupBoxW / 2 + 28,
            maxOuterW > 0 ? groupBoxW / 2 + maxOuterW + 12 : groupBoxW / 2 + 28,
          ),
        )
      : 0;
    const pad = outer.length
      ? Math.max(
          70,
          skipRailOffset - groupBoxW / 2 + (outer.length > 1 ? (outer.length - 1) * 16 + maxOuterW + 14 : 8),
        )
      : Math.max(70, Math.ceil(innerApex - groupBoxW / 2 + 8 + maxInnerW + 8));
    return { skipRailOffset, pad };
  };
  const leftSpec = sideSpec(data.crossing.filter((c) => c.to > c.from));
  const rightSpec = sideSpec(data.crossing.filter((c) => c.to <= c.from));
  const leftPadL = leftSpec.pad;
  const leftPadR = rightSpec.pad;
  const leftW = leftPadL + groupBoxW + leftPadR;
  const groupCenterX = leftPadL + groupBoxW / 2;

  const baseRightX = leftW + 8;

  if (canDrawDetailed && data.states) {
    const byGroup = new Map<number, RefinementState[]>();
    for (const s of data.states) {
      if (s.group === undefined) continue;
      const list = byGroup.get(s.group) ?? [];
      list.push(s);
      byGroup.set(s.group, list);
    }

    const concreteEdges = collapseConcreteEdges(data, stepByEdge);
    const selfLoopLabelById = new Map<number, string>();
    for (const e of concreteEdges) {
      if (e.internal && e.from === e.to) {
        selfLoopLabelById.set(e.from, e.actions.map(shortAction).join(', '));
      }
    }

    const stateH = 28;
    const bandPadX = 8;
    const bandGapY = 16;

    // Compute per-state box widths first (clamped inside the box; fullLabel stays unclamped for readouts and focus).
    const stateMeta = new Map<number, { label: string; fullLabel: string; w: number }>();
    for (const s of data.states) {
      const fullLabel = formatConcreteValues(s.values);
      const label = clampLabel(fullLabel, 28);
      const w = Math.max(78, Math.min(194, Math.round(label.length * 5.8 + 11)));
      stateMeta.set(s.id, { label, fullLabel, w });
    }

    // Reserve exact left/right space inside a band for self-loop curves AND their text labels so labels never spill past band edges.
    const loopReserves = (list: RefinementState[], perRow: number): { left: number; right: number } => {
      let leftNeed = 12;
      let rightNeed = 0;
      const rows = Math.max(1, Math.ceil(list.length / perRow));
      for (let r = 0; r < rows; r++) {
        const slice = list.slice(r * perRow, (r + 1) * perRow);
        slice.forEach((s, col) => {
          const lbl = selfLoopLabelById.get(s.id);
          if (lbl === undefined) return;
          const need = 29 + Math.ceil(lbl.length * 6.2);
          if (col === 0) leftNeed = Math.max(leftNeed, need);
          else if (col === slice.length - 1) rightNeed = Math.max(rightNeed, need);
        });
      }
      return { left: leftNeed, right: rightNeed };
    };

    const measureBandW = (perRow: number, gapX: number): number => {
      let wMax = 280;
      for (let gi = 0; gi < data.groups.length; gi++) {
        const list = byGroup.get(gi) ?? [];
        const rowCount = Math.min(perRow, Math.max(1, list.length));
        const { left: loopL, right: loopR } = loopReserves(list, perRow);
        let widestRow = 0;
        for (let r = 0; r < Math.ceil(list.length / rowCount); r++) {
          const slice = list.slice(r * rowCount, (r + 1) * rowCount);
          const w =
            loopL +
            loopR +
            bandPadX * 2 +
            slice.reduce((sum, s) => sum + (stateMeta.get(s.id)?.w ?? 96), 0) +
            Math.max(0, slice.length - 1) * gapX;
          widestRow = Math.max(widestRow, w);
        }
        const headerLabelW = Math.round((formattedKeys[gi]?.text.length ?? 4) * MONO_CH + 130);
        wMax = Math.max(wMax, widestRow, headerLabelW);
      }
      return wMax;
    };

    let maxPerRow = 3;
    let stateGapX = 16;
    let bandW = measureBandW(3, stateGapX);
    if (maxWidth !== undefined && baseRightX + bandW > maxWidth) {
      maxPerRow = 2;
      stateGapX = 12;
      bandW = measureBandW(2, stateGapX);
    }

    // Check which bands have non-adjacent same-row edges so their top/bottom padding keeps arches strictly clear of headers.
    const bandHasSameRowSkip = new Set<number>();
    const posInBand = new Map<number, { gi: number; row: number; col: number }>();
    for (let gi = 0; gi < data.groups.length; gi++) {
      const list = byGroup.get(gi) ?? [];
      list.forEach((s, idx) => {
        posInBand.set(s.id, { gi, row: Math.floor(idx / maxPerRow), col: idx % maxPerRow });
      });
    }
    for (const e of concreteEdges) {
      if (e.from === e.to) continue;
      const pa = posInBand.get(e.from);
      const pb = posInBand.get(e.to);
      if (pa && pb && pa.gi === pb.gi && pa.row === pb.row && Math.abs(pa.col - pb.col) > 1) {
        bandHasSameRowSkip.add(pa.gi);
      }
    }

    const stateGapY = 28;
    const draftStates: PlacedConcreteState[] = [];
    const bandSpecs: {
      gi: number;
      curY: number;
      bandH: number;
      bandPadTop: number;
      bandPadBot: number;
      rows: number;
    }[] = [];

    let curY = 12;
    let nextLayer = 0;
    for (let gi = 0; gi < data.groups.length; gi++) {
      const list = byGroup.get(gi) ?? [];
      const rows = Math.max(1, Math.ceil(list.length / maxPerRow));
      const hasSkip = bandHasSameRowSkip.has(gi);
      const bandPadTop = hasSkip ? 38 : 24;
      const bandPadBot = hasSkip ? 28 : 18;
      const bandH = bandPadTop + rows * stateH + Math.max(0, rows - 1) * stateGapY + bandPadBot;
      bandSpecs.push({ gi, curY, bandH, bandPadTop, bandPadBot, rows });

      const { left: loopL, right: loopR } = loopReserves(list, maxPerRow);
      for (let r = 0; r < rows; r++) {
        const slice = list.slice(r * maxPerRow, (r + 1) * maxPerRow);
        const rowContentW =
          slice.reduce((sum, s) => sum + (stateMeta.get(s.id)?.w ?? 96), 0) +
          Math.max(0, slice.length - 1) * stateGapX;
        const availW = bandW - loopL - loopR - bandPadX * 2;
        // Align wrapped remainder rows to the left edge of the band so no state sits alone under an upper gap.
        const alignOffset =
          r > 0 && slice.length < maxPerRow ? 0 : Math.max(0, Math.round((availW - rowContentW) / 2));
        let sx = loopL + bandPadX + alignOffset;
        const sy = curY + bandPadTop + r * (stateH + stateGapY) + stateH / 2;
        const layer = nextLayer++;
        slice.forEach((s, col) => {
          const meta = stateMeta.get(s.id) ?? { label: `#${s.id}`, fullLabel: `#${s.id}`, w: 96 };
          const loopSide: 'left' | 'right' | 'top' =
            col === 0 ? 'left' : col === slice.length - 1 ? 'right' : 'top';
          draftStates.push({
            id: s.id,
            group: gi,
            layer,
            col,
            label: meta.label,
            fullLabel: meta.fullLabel,
            x: sx + meta.w / 2,
            y: sy,
            w: meta.w,
            h: stateH,
            initial: s.initial,
            referenceInit: s.initial ? checkStateOf(s.reference_init) : null,
            referenceInitError: s.initial ? initByState.get(s.id) : undefined,
            loopSide,
          });
          sx += meta.w + stateGapX;
        });
      }
      curY += bandH + bandGapY;
    }

    // Reserve dedicated outer rails on left and right of the concrete bands (strictly >= 12 px apart).
    const { left: leftRails, right: rightRails } = countMultiLayerRails(draftStates, concreteEdges, bandW, 0);
    const railStep = 12;
    const baseClearance = 8;
    const leftRailReserve = leftRails > 0 ? baseClearance + (leftRails - 1) * railStep + 6 : 0;
    const rightRailReserve = rightRails > 0 ? baseClearance + (rightRails - 1) * railStep + 6 : 0;
    const rightX = baseRightX + leftRailReserve;

    const groups: PlacedGroupNode[] = [];
    const bands: PlacedBand[] = [];
    for (const spec of bandSpecs) {
      const { gi, curY: by, bandH } = spec;
      const g = data.groups[gi] as RefinementGroup;
      const list = byGroup.get(gi) ?? [];
      const midY = by + bandH / 2;
      const fullGroupLabel = formattedKeys[gi]?.text ?? '';
      const label = clampLabel(fullGroupLabel, 26);
      const initialError = Math.max(
        g.initial_errors ?? 0,
        list.filter((s) => s.initial && checkStateOf(s.reference_init) === 'error').length,
      );
      groups.push({
        index: gi,
        label,
        fullLabel: fullGroupLabel,
        header: formattedKeys[gi]?.header ?? null,
        x: groupCenterX,
        y: midY,
        w: groupBoxW,
        h: 32,
        initial: g.initial,
        initialFailed: g.initial_failed,
        initialError,
        count: g.count,
      });
      bands.push({
        index: gi,
        label,
        x: rightX,
        y: by,
        w: bandW,
        h: bandH,
        count: g.count,
        initial: g.initial,
        initialFailed: g.initial_failed,
        initialError,
        internal: internalByGroup.get(gi) ?? null,
      });
    }

    const placedStates = draftStates.map((st) => ({ ...st, x: st.x + rightX }));
    const bodyH = Math.max(120, curY - bandGapY + 12);
    return {
      mode: 'detailed',
      leftW,
      leftSkipRailOffsetL: leftSpec.skipRailOffset,
      leftSkipRailOffsetR: rightSpec.skipRailOffset,
      rightX,
      rightW: bandW,
      bodyW: rightX + bandW + rightRailReserve + 12,
      bodyH,
      railStep,
      leftRailReserve,
      rightRailReserve,
      groupHeader: sharedHeader,
      groups,
      bands,
      states: placedStates,
      concreteEdges,
      crossings: data.crossing,
      crossingErrorByIndex,
      internalByGroup,
    };
  }

  // Summary / counts mode (used whenever `form === 'counts'` or a full graph is too dense to draw individual boxes).
  const rightX = baseRightX;
  const rowH = 54;
  const rowGap = 14;
  const rightW = 360;
  const groups: PlacedGroupNode[] = [];
  const bands: PlacedBand[] = [];

  let curY = 12;
  for (let gi = 0; gi < data.groups.length; gi++) {
    const g = data.groups[gi] as RefinementGroup;
    const midY = curY + rowH / 2;
    const fullGroupLabel = formattedKeys[gi]?.text ?? '';
    const label = clampLabel(fullGroupLabel, 26);
    const initialError = g.initial_errors ?? 0;
    groups.push({
      index: gi,
      label,
      fullLabel: fullGroupLabel,
      header: formattedKeys[gi]?.header ?? null,
      x: groupCenterX,
      y: midY,
      w: groupBoxW,
      h: 32,
      initial: g.initial,
      initialFailed: g.initial_failed,
      initialError,
      count: g.count,
    });
    bands.push({
      index: gi,
      label,
      x: rightX,
      y: curY,
      w: rightW,
      h: rowH,
      count: g.count,
      initial: g.initial,
      initialFailed: g.initial_failed,
      initialError,
      internal: internalByGroup.get(gi) ?? null,
    });
    curY += rowH + rowGap;
  }

  const bodyH = Math.max(120, curY - rowGap + 12);
  return {
    mode: 'summary',
    leftW,
    leftSkipRailOffsetL: leftSpec.skipRailOffset,
    leftSkipRailOffsetR: rightSpec.skipRailOffset,
    rightX,
    rightW,
    bodyW: rightX + rightW + 12,
    bodyH,
    railStep: 14,
    leftRailReserve: 0,
    rightRailReserve: 0,
    groupHeader: sharedHeader,
    groups,
    bands,
    states: [],
    concreteEdges: [],
    crossings: data.crossing,
    crossingErrorByIndex,
    internalByGroup,
  };
}

/** Routes all concrete edges on the Refinement sheet's right panel via the shared box-avoiding layered router. */
export function computeRefinementConcreteGeoms(
  layout: RefinementLayout,
): { edge: CollapsedConcreteEdge; geom: RoutedEdgeGeom }[] {
  if (layout.mode !== 'detailed' || !layout.states.length || !layout.concreteEdges.length) return [];
  const rowArchBounds = new Map<number, { minY: number; maxY: number }>();
  for (const st of layout.states) {
    const band = layout.bands[st.group];
    if (!band) continue;
    // Keep same-row arches strictly below the band header line and above the band bottom border.
    rowArchBounds.set(st.layer, { minY: band.y + 18, maxY: band.y + band.h - 4 });
  }
  return routeLayeredEdges(layout.states, layout.concreteEdges, {
    contentW: layout.rightW,
    leftOffset: layout.rightX,
    railStep: layout.railStep,
    railBounds: { minLeft: layout.rightX, maxRight: layout.rightX + layout.rightW },
    baseClearance: 8,
    gapPad: 5,
    rowArchBounds,
    allowOuterAdjacentUp: false,
  });
}

/** Returns the bounding boxes of the two header texts ("maps -> ..." and "N states") of each band,
    leaving the empty middle of the band header strip usable for internal edge labels. */
export function refinementBandHeaderBoxes(bands: PlacedBand[]): RectBox[] {
  const boxes: RectBox[] = [];
  for (const band of bands) {
    boxes.push(labelRect(band.x + 10, band.y + 15, 'start', `maps → ${band.label}`, 11));
    const countText = `${count(band.count)} ${band.count === 1 ? 'state' : 'states'}`;
    boxes.push(labelRect(band.x + band.w - 10, band.y + 15, 'end', countText, 11));
  }
  return boxes;
}

/** Places visible internal-step labels on the Refinement sheet within 12 px of their own path,
    strictly inside their own band, nearer their own path than any other drawn path, and clear of
    all state boxes, band header texts, and other placed labels. Any label without a qualifying spot
    is omitted (shown on hover/selection instead). */
export function resolveRefinementLabels(
  layout: RefinementLayout,
  routed: { edge: CollapsedConcreteEdge; geom: RoutedEdgeGeom }[],
  onlyEdgeKeys?: Set<string>,
): Map<string, PlacedLabel> {
  const obstacles: RectBox[] = [
    ...layout.states.map((st) => ({
      x: st.x - st.w / 2,
      y: st.y - st.h / 2,
      w: st.w,
      h: st.h,
    })),
    ...refinementBandHeaderBoxes(layout.bands),
  ];
  const allPaths = new Map<string, { x: number; y: number }[]>();
  for (const { edge, geom } of routed) {
    allPaths.set(edge.key, sampleSvgPathDense(geom.d, 2));
  }
  const items = routed
    .filter(({ edge }) => edge.internal && (!onlyEdgeKeys || onlyEdgeKeys.has(edge.key)))
    .map(({ edge, geom }) => {
      const band = layout.bands[edge.fromGroup];
      return {
        key: edge.key,
        text: edge.actions.map(shortAction).join(', '),
        geom,
        fontSize: 11,
        selfLoop: edge.from === edge.to,
        bounds: band ? { x: band.x + 2, y: band.y + 2, w: band.w - 4, h: band.h - 4 } : undefined,
      };
    });
  return placeLabelsWithoutOverlap(items, obstacles, { maxDist: 12, allPaths, preferSource: true });
}

export type PlacedLeftCrossing = {
  key: string;
  c: RefinementCrossing;
  idx: number;
  stepState: ReferenceCheckState;
  geom: RoutedEdgeGeom;
  label: string;
};

/** Computes the SVG path and initial label anchor for one crossing arrow on the Refinement left panel.
    Multi-row skip crossings (|to - from| >= 2) run along a rounded outer rail clear of all inner crossing labels. */
export function crossingArc(
  from: PlacedGroupNode,
  to: PlacedGroupNode,
  hasReverse: boolean,
  slot = 0,
  total = 1,
  skipRailOffset?: number,
): RoutedEdgeGeom {
  const down = to.y > from.y;
  const dist = Math.abs(to.index - from.index);
  // Separate opposite-direction pairs cleanly: downward arcs bow left, upward arcs bow right.
  const side: 1 | -1 = hasReverse ? (down ? -1 : 1) : down ? -1 : 1;
  // Multi-row skip arcs (dist >= 2) run on a rounded vertical rail clear of intermediate boxes and inner labels.
  if (dist >= 2) {
    const railOff =
      (skipRailOffset && skipRailOffset > 0
        ? skipRailOffset
        : Math.max(from.w / 2 + 44, from.w / 2 + 28 + (dist - 1) * 20)) +
      slot * 16;
    const railX = from.x + side * railOff;
    const x1 = from.x + side * (from.w / 2);
    const x2 = to.x + side * (to.w / 2 + 2);
    const dirY = down ? 1 : -1;
    const y1 = from.y + dirY * (4 + slot * 6);
    const y2 = to.y - dirY * (4 + slot * 6);
    const r = Math.min(10, Math.max(3, Math.abs(railX - x1) / 2), Math.max(3, Math.abs(y2 - y1) / 4));
    const d = `M ${x1} ${y1} L ${railX - side * r} ${y1} Q ${railX} ${y1} ${railX} ${y1 + dirY * r} L ${railX} ${y2 - dirY * r} Q ${railX} ${y2} ${railX - side * r} ${y2} L ${x2} ${y2}`;
    const midY = (y1 + y2) / 2;
    const inside = slot === 0;
    const lx = inside ? railX - side * 5 : railX + side * 6;
    const ly = midY + 4 + (slot - (total - 1) / 2) * 16;
    const anchor: 'start' | 'end' = inside ? (side > 0 ? 'end' : 'start') : side > 0 ? 'start' : 'end';
    return { d, lx, ly, anchor, railSide: side, railX };
  }
  const xOff = side * Math.min(20, from.w / 4);
  const y1 = down ? from.y + from.h / 2 : from.y - from.h / 2;
  const y2 = down ? to.y - to.h / 2 - 2 : to.y + to.h / 2 + 2;
  const bow = side * (30 + slot * 20);
  const x1 = from.x + xOff;
  const x2 = from.x + xOff;
  const cx = (x1 + x2) / 2 + bow;
  const cy = (y1 + y2) / 2;
  const midX = 0.25 * x1 + 0.5 * cx + 0.25 * x2;
  const lx = midX + side * 6;
  const ly = cy + 4 + (slot - (total - 1) / 2) * 16;
  return {
    d: `M ${x1} ${y1} Q ${cx} ${cy} ${x2} ${y2}`,
    lx,
    ly,
    anchor: side < 0 ? 'end' : 'start',
  };
}

/** Computes all left-panel crossing arcs in draw order (allowed, error, forbidden) with non-overlapping rail slots. */
export function computeRefinementLeftCrossings(layout: RefinementLayout): PlacedLeftCrossing[] {
  const crossingPairs = new Set(layout.crossings.map((c) => `${c.from}->${c.to}`));
  const byPair = new Map<string, number[]>();
  layout.crossings.forEach((c, idx) => {
    const k = `${c.from}->${c.to}`;
    const list = byPair.get(k) ?? [];
    list.push(idx);
    byPair.set(k, list);
  });
  const rank = (s: ReferenceCheckState) => (s === 'allowed' ? 0 : s === 'error' ? 1 : 2);
  let leftSkipSlot = 0;
  let rightSkipSlot = 0;
  const skipSlotByIdx = new Map<number, number>();
  layout.crossings.forEach((c, idx) => {
    if (Math.abs(c.to - c.from) < 2) return;
    if (c.to > c.from) {
      skipSlotByIdx.set(idx, leftSkipSlot++);
    } else {
      skipSlotByIdx.set(idx, rightSkipSlot++);
    }
  });
  const ordered = layout.crossings
    .map((c, idx) => {
      const k = `${c.from}->${c.to}`;
      const siblings = byPair.get(k) ?? [idx];
      const slot = Math.abs(c.to - c.from) >= 2 ? (skipSlotByIdx.get(idx) ?? 0) : siblings.indexOf(idx);
      const stepState = checkStateOf(c.reference_step);
      return { c, idx, slot, total: siblings.length, stepState };
    })
    .sort((a, b) => rank(a.stepState) - rank(b.stepState) || a.idx - b.idx);

  const out: PlacedLeftCrossing[] = [];
  for (const { c, idx, slot, total, stepState } of ordered) {
    const from = layout.groups[c.from];
    const to = layout.groups[c.to];
    if (!from || !to) continue;
    const hasReverse = crossingPairs.has(`${c.to}->${c.from}`);
    const skipOff = c.to > c.from ? layout.leftSkipRailOffsetL : layout.leftSkipRailOffsetR;
    const geom = crossingArc(from, to, hasReverse, slot, total, skipOff);
    const prefix = stepState === 'forbidden' ? '✗ ' : stepState === 'error' ? '? ' : '';
    const label = `${prefix}${formatActionCounts(c.actions, 2)}`;
    out.push({
      key: `left:${c.from}->${c.to}:${stepState}:${idx}`,
      c,
      idx,
      stepState,
      geom,
      label,
    });
  }
  return out;
}

/** Places every left-panel crossing label clear of all group boxes, initial arrows, other labels, and every crossing arc
    (strictly >= 2 px clear of its own arc and every other arc, within 12 px of its own arc). */
export function resolveRefinementLeftLabels(
  layout: RefinementLayout,
  crossings: PlacedLeftCrossing[],
): Map<string, PlacedLabel> {
  const obstacles: RectBox[] = [];
  for (const g of layout.groups) {
    const leftEdge = g.x - g.w / 2;
    obstacles.push({ x: leftEdge, y: g.y - g.h / 2, w: g.w, h: g.h });
    if (g.initial > 0) {
      obstacles.push({ x: leftEdge - 28, y: g.y - 6, w: 28, h: 12 });
      const initBad = g.initialFailed > 0;
      const initErr = !initBad && g.initialError > 0;
      if (initBad || initErr) {
        const badge = initBad && g.initialError > 0 ? '✗/? init' : initBad ? '✗ init' : '? init';
        obstacles.push(labelRect(leftEdge - 28, g.y - 7, 'end', badge, 11));
      }
    }
  }
  const allPaths = new Map<string, { x: number; y: number }[]>();
  for (const item of crossings) {
    allPaths.set(item.key, sampleSvgPathDense(item.geom.d, 2));
  }
  const leftBounds: RectBox = { x: 0, y: 0, w: layout.leftW, h: layout.bodyH };
  const items = crossings.map((item) => ({
    key: item.key,
    text: item.label,
    geom: item.geom,
    fontSize: 11,
    selfLoop: false,
    bounds: leftBounds,
  }));
  return placeLabelsWithoutOverlap(items, obstacles, { maxDist: 12, allPaths, preferSource: false });
}
