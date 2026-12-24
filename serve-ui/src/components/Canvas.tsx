import { type ReactNode, useEffect, useLayoutEffect, useRef, useState } from 'react';
import { useShallow } from 'zustand/react/shallow';
import { arrange, GAP, type Point } from '../arrange';
import {
  type Area,
  attachCamera,
  type Box,
  cameraPosition,
  cameraScale,
  currentRegions,
  fitCamera,
  focusRegion,
  HANDLE_REACH,
  holdCamera,
  type Insets,
  MARGIN,
  moveCamera,
  panCamera,
  panToPoint,
  panToRegion,
  type Region,
  refitCamera,
  syncCamera,
  zoomBy,
} from '../camera';
import { machineGroups } from '../diagram';
import { useActiveSheetReadout } from '../sheetReadout';
import {
  addView,
  type CanvasFields,
  canvasFields,
  getState,
  goToStep,
  hideMachine,
  placeDrawing,
  removeView,
  select,
  selectFromKey,
  selectJob,
  setFlow,
  setIsolate,
  tidyDrawings,
  useApp,
  type View,
} from '../store';
import {
  claimsReason,
  decisionReason,
  graphReason,
  gridReason,
  machineReason,
  matrixReason,
  overviewReason,
  refinementReason,
  sequenceReason,
  timelineReason,
} from '../views';
import { machinesContent } from './Machines';
import { decisionContent } from './DecisionFlow';
import { matrixContent } from './Matrix';
import { type MenuOption, PopupMenu } from './Menu';
import { Output } from './Output';
import { overviewContent } from './Overview';
import { Rail } from './Rail';
import { refinementContent } from './Refinement';
import { sequenceContent } from './Sequence';
import { stateGraphContent } from './StateGraph';
import { statesContent } from './States';
import { claimsContent } from './Temporal';
import { timelineContent } from './Timeline';

/** Fixed-height phone readout strip pinned above the phone view-jump bar.
    Subscribes directly to sheetReadout so hover/focus/pin updates NEVER re-render Canvas or refit the camera. */
function PhoneReadout({ bottomOffset }: { bottomOffset: number }) {
  const text = useActiveSheetReadout();
  return (
    <div
      className="phone-readout"
      data-empty={text ? undefined : '1'}
      role="status"
      aria-live="polite"
      style={bottomOffset ? { bottom: bottomOffset } : undefined}
    >
      {text ?? 'Tap a state or arrow to inspect'}
    </div>
  );
}

/** The space between a floating control and the canvas edge, and again between it and a fitted drawing. */
const FLOAT_SPACE = 24;

/** The handle that moves a drawing, at its top left, just outside it. */
function MoveHandle({ region, label }: { region: Region; label: string }) {
  return (
    <g
      className="sg-pick move-handle"
      data-move={region}
      tabIndex={0}
      role="button"
      aria-label={`Move the ${label}`}
    >
      <title>{`Drag to move the ${label}. Double-click to zoom to it.`}</title>
      <rect x={-40} y={-4} width={28} height={28} rx={5} />
      {[0, 1, 2].flatMap((row) =>
        [0, 1].map((col) => (
          <circle key={`${row}:${col}`} className="sg-caret" cx={-30 + col * 8} cy={4 + row * 6} r={1.4} />
        )),
      )}
    </g>
  );
}

/** Tells the person that an agent works on this page. It is on the canvas, so it shows with the panel folded too. */
function AgentSign() {
  const agent = useApp((s) => s.agent);
  return agent ? <p className="chip canvas-note">An agent works on this page.</p> : null;
}

const LABELS: Record<Region, string> = {
  machines: 'machines',
  claims: 'claims',
  states: 'state grids',
  refinement: 'refinement',
  graph: 'state graph',
  sequence: 'sequence chart',
  timeline: 'timeline',
  matrix: 'matrix',
  decision: 'decision flow',
  overview: 'system overview',
};

/** The views a person can add, each greyed out with its reason when it cannot be added now. */
function addMenu(s: CanvasFields): {
  label: string;
  options: MenuOption[];
  value: string;
  onChange: (next: string) => void;
} {
  const uniqueRefines = [...new Set(s.refines.map((c) => c.instance))];
  const refOptions: MenuOption[] =
    uniqueRefines.length <= 1
      ? [
          {
            value: uniqueRefines[0] ? `refinement:${uniqueRefines[0]}` : 'refinement',
            text: 'Refinement',
            disabled: refinementReason(s, uniqueRefines[0]),
          },
        ]
      : uniqueRefines.map((inst) => ({
          value: `refinement:${inst}`,
          text: `Refinement: ${inst}`,
          disabled: refinementReason(s, inst),
        }));
  const extraMachines: MenuOption[] = machineGroups(s.model, s.hiddenMachines).menu.map((m) => ({
    value: `machine:${m.state}`,
    text: `Machine: ${m.map && m.domain ? `${m.state}[${m.domain}]` : m.state}`,
    disabled: machineReason(s, m.state),
  }));
  return {
    label: 'Add view',
    options: [
      {
        value: 'grid',
        text: 'State grid',
        disabled: gridReason(s),
      },
      { value: 'graph', text: 'State graph', disabled: graphReason(s) },
      {
        value: 'sequence',
        text: 'Sequence chart',
        disabled: sequenceReason(s),
      },
      {
        value: 'timeline',
        text: 'Variable timeline',
        disabled: timelineReason(s),
      },
      {
        value: 'overview',
        text: 'System overview',
        disabled: overviewReason(s),
      },
      { value: 'decision', text: 'Decision flow', disabled: decisionReason(s) },
      {
        value: 'matrix',
        text: 'Read and write matrix',
        disabled: matrixReason(s),
      },
      { value: 'claims', text: 'Claims', disabled: claimsReason(s) },
      ...refOptions,
      ...extraMachines,
    ],
    value: '',
    onChange: (next) => {
      if (next.startsWith('refinement:')) {
        addView('refinement', next.slice('refinement:'.length));
      } else if (next.startsWith('machine:')) {
        addView('machine', next.slice('machine:'.length));
      } else {
        addView(next as View['kind']);
      }
    },
  };
}

export function Canvas({ children, cards }: { children: ReactNode; cards?: ReactNode }) {
  // The drawings read most of these fields, so the canvas renders again when any of them changes and for nothing else.
  const s = useApp(useShallow(canvasFields));
  const panel = useApp((s) => s.panel);
  const canvasRef = useRef<HTMLDivElement>(null);
  const worldRef = useRef<SVGGElement>(null);
  const topRef = useRef<HTMLDivElement>(null);
  const bottomRef = useRef<HTMLDivElement>(null);
  const leftRef = useRef<HTMLDivElement>(null);
  const cardsRef = useRef<HTMLDivElement>(null);
  const jumpRef = useRef<HTMLElement>(null);
  const [jumpMore, setJumpMore] = useState<'none' | 'right' | 'left' | 'both'>('none');
  const [size, setSize] = useState<Box>({ w: 1, h: 1 });
  const [bars, setBars] = useState({ top: FLOAT_SPACE, bottom: FLOAT_SPACE, bottomSpan: 0 });
  // Open panes at the left and right edges cover the canvas there, so fitted drawings center between them.
  const [leftReserve, setLeftReserve] = useState(0);
  const [reserve, setReserve] = useState(0);
  const [topReserve, setTopReserve] = useState(0);
  const [foldedTop, setFoldedTop] = useState(0);
  const insets: Insets = {
    top: Math.max(bars.top, foldedTop),
    bottom: bars.bottom,
    left: leftReserve,
    right: reserve,
  };
  const [picking, setPicking] = useState<{ pick: string; at: Element } | null>(null);
  // A click on the name of an open menu closes the menu first, and must not open it again.
  const closed = useRef({ pick: '', at: 0 });
  const phone = size.w > 1 && size.w <= 760;
  const compact = size.w > 1 && size.w <= 1366;
  const freeRoomW = Math.max(120, size.w - insets.left - insets.right);
  const desktopRowCap = !phone
    ? Math.max(240, Math.floor((0.96 * Math.max(120, freeRoomW - MARGIN)) / (10.1 / 11)) - HANDLE_REACH)
    : undefined;
  const room = {
    w: Math.max(160, size.w - MARGIN - insets.left - insets.right),
    h: Math.max(160, size.h - insets.top - insets.bottom),
  };
  const machines = machinesContent(s, room, phone);
  const claims = claimsContent(s);
  const refinement = refinementContent(s, desktopRowCap);
  const graph = stateGraphContent(s);
  const sequence = sequenceContent(s);
  const timeline = timelineContent(s);
  const decision = decisionContent(s);
  const overview = overviewContent(s, phone);
  const matrix = matrixContent(s);
  const grid = statesContent(s);
  const [pickFacet, pickKey] = picking?.pick.split(':') ?? [];
  const axisMenu =
    picking?.pick === 'add'
      ? addMenu(s)
      : picking
        ? grid.axisMenu?.(Number(pickFacet), pickKey as 'x' | 'y')
        : null;
  const added: Partial<Record<Region, Box | null>> = {
    sequence: sequence.box,
    timeline: timeline.box,
    matrix: matrix.box,
    claims: claims.box,
    refinement: refinement.box,
    graph: graph.box,
  };
  // On phones (<= 760 px), stack views in one column so dragging down reaches every view.
  // On desktop when Refinement or State graph is shown (minK = 10.1/11), wrap rows to the free canvas width so a
  // second drawing in a row never runs under the right-hand pane.
  const maxRowW = !phone && (refinement.box || graph.box) ? desktopRowCap : undefined;
  const drawings = [
    decision.box,
    overview.box,
    machines.box,
    claims.box,
    refinement.box,
    graph.box,
    grid.box,
    sequence.box,
    timeline.box,
    matrix.box,
  ].filter(Boolean).length;
  // Keep the accompanying grid below the overview instead of showing a slice at the right edge.
  const stack = phone || (drawings === 2 && overview.box && grid.box && !Object.keys(s.placed).length);
  const arrangeOptions = stack ? { singleColumn: true } : maxRowW !== undefined ? { maxRowW } : undefined;
  const buildOrder = (machinesBox: Box | null): [Region, Box | null][] => {
    const seen = new Set<Region>(['decision', 'overview', 'refinement', 'graph', 'states']);
    // On desktop when machines + refinement + graph are all open, place State graph right below the first row
    // (pairing a compact State grid beside machines if they fit within desktopRowCap) so the State graph sits
    // completely above the fold at 1440 px and Refinement's header remains visible directly below it.
    const liftGraphAboveFold = !phone && Boolean(machinesBox && refinement.box && graph.box);
    const pairStatesWithMachines =
      liftGraphAboveFold &&
      Boolean(grid.box) &&
      desktopRowCap !== undefined &&
      (machinesBox?.w ?? 0) + GAP + (grid.box?.w ?? 0) <= desktopRowCap;
    const primary: [Region, Box | null][] = liftGraphAboveFold
      ? [
          ['machines', machinesBox],
          ...(pairStatesWithMachines ? ([['states', grid.box]] as [Region, Box | null][]) : []),
          ['graph', graph.box],
          ['refinement', refinement.box],
          ...(!pairStatesWithMachines ? ([['states', grid.box]] as [Region, Box | null][]) : []),
        ]
      : [
          ['machines', machinesBox],
          ['refinement', refinement.box],
          ['graph', graph.box],
          ['states', grid.box],
        ];
    return [
      ['decision', decision.box],
      ['overview', overview.box],
      ...primary,
      // The other drawings come in the order the person added them.
      ...s.views.flatMap((view): [Region, Box | null][] => {
        if (view.kind === 'grid' || view.kind === 'machine' || seen.has(view.kind)) return [];
        seen.add(view.kind);
        return [[view.kind, added[view.kind] ?? null]];
      }),
    ];
  };
  let machinesView = machines;
  let arranged = arrange(buildOrder(machinesView.box), room, s.placed, s.moved, arrangeOptions);
  // When extra views (such as States) shrink the overall fit scale below the machines' solo fit, size the disclosure
  // note for the combined first-fit scale so it always renders at >= 10 CSS px at first sight.
  if (!phone && machinesView.box && arranged.box && size.w > 1) {
    const reach = drawings > 1 ? HANDLE_REACH : 0;
    const minK = refinement.box || graph.box ? 10.1 / 11 : 0.2;
    const combinedK = Math.max(
      minK,
      Math.min(
        1.3,
        (0.96 * Math.max(120, freeRoomW - MARGIN)) / (arranged.box.w + reach),
        (0.96 * Math.max(120, size.h - insets.top - insets.bottom)) / arranged.box.h,
      ),
    );
    if ((machinesView.noteFontSize ?? 11) * combinedK < 10.6) {
      machinesView = machinesContent(s, room, phone, combinedK);
      arranged = arrange(buildOrder(machinesView.box), room, s.placed, s.moved, arrangeOptions);
    }
  }
  const { box, regions } = arranged;
  const openOrder = buildOrder(machinesView.box)
    .filter(([, b]) => Boolean(b))
    .map(([name]) => name);
  const regionJumpLabel = (name: Region): string => {
    if (name === 'refinement') return 'Refinement';
    if (name === 'states') return 'State grid';
    if (name === 'graph') return 'State graph';
    const raw = LABELS[name];
    return raw.charAt(0).toUpperCase() + raw.slice(1);
  };
  const phoneJumpItems: { key: string; label: string; onClick: () => void }[] = openOrder.flatMap((name) => {
    if (name === 'machines' && machinesView.machineAnchors?.length) {
      const reach = openOrder.length > 1 ? HANDLE_REACH : 0;
      return machinesView.machineAnchors.map((anchor) => ({
        key: `machine:${anchor.key}`,
        label: anchor.label,
        onClick: () => {
          const area = currentRegions().machines;
          if (area) panToPoint(area.x + anchor.x, area.y + anchor.y, reach);
        },
      }));
    }
    return [{ key: name, label: regionJumpLabel(name), onClick: () => panToRegion(name) }];
  });
  const showPhoneJump = phone && phoneJumpItems.length > 1;
  const showPhoneReadout = phone && Boolean(graph.box || refinement.box);
  const PHONE_JUMP_H = 34;
  const PHONE_READOUT_H = 30;
  const phoneBottomH = (showPhoneJump ? PHONE_JUMP_H : 0) + (showPhoneReadout ? PHONE_READOUT_H : 0);
  const effectiveInsets: Insets = phone && phoneBottomH > 0 ? { ...insets, bottom: phoneBottomH } : insets;
  const phoneJumpKey = phoneJumpItems.map((item) => item.key).join('|');

  useEffect(() => {
    if (!showPhoneJump) {
      setJumpMore('none');
      return;
    }
    const el = jumpRef.current;
    if (!el) return;
    const sync = () => {
      const hasLeft = el.scrollLeft > 2;
      const hasRight = el.scrollLeft + el.clientWidth < el.scrollWidth - 2;
      const next = hasLeft && hasRight ? 'both' : hasRight ? 'right' : hasLeft ? 'left' : 'none';
      setJumpMore((prev) => (prev === next ? prev : next));
    };
    sync();
    const raf = requestAnimationFrame(sync);
    el.addEventListener('scroll', sync, { passive: true });
    const ro = typeof ResizeObserver === 'function' ? new ResizeObserver(sync) : null;
    ro?.observe(el);
    return () => {
      cancelAnimationFrame(raf);
      el.removeEventListener('scroll', sync);
      ro?.disconnect();
    };
  }, [showPhoneJump, phoneJumpKey, size.w]);
  const place = (area?: Area) => (area ? `translate(${area.x} ${area.y})` : undefined);
  const message = !box
    ? s.model
      ? machinesView.emptyNotice
        ? machinesView.message
        : grid.message
      : machinesView.message
    : null;
  const note = box
    ? (machinesView.emptyNotice ?? (!grid.box && machinesView.box ? grid.message : null))
    : null;

  useLayoutEffect(() => {
    attachCamera(canvasRef.current as HTMLDivElement, worldRef.current as SVGGElement);
    syncCamera(box, regions, effectiveInsets);
  });

  useLayoutEffect(() => {
    const leftBox = leftRef.current;
    const leftFloats = leftBox && getComputedStyle(leftBox).position !== 'static';
    const leftOpen = panel && leftFloats && leftBox.querySelector('.rail');
    const nextLeft = leftBox && leftOpen ? leftBox.offsetWidth + FLOAT_SPACE : 0;
    if (nextLeft !== leftReserve) setLeftReserve(nextLeft);

    const box = cardsRef.current;
    const cardsFloat = box && getComputedStyle(box).position !== 'static';
    const open = cardsFloat && box.querySelector('.card[data-docked]:not(.folded)');
    const docked = cardsFloat && box.querySelector('.card[data-docked]');
    const next = box && open ? box.offsetWidth + FLOAT_SPACE : 0;
    const nextTop = box && docked ? box.offsetWidth + FLOAT_SPACE : 0;
    const foldedTrace =
      box && cardsFloat && !open ? box.querySelector<HTMLElement>('.trace-card[data-docked].folded') : null;
    const cRectCards = canvasRef.current?.getBoundingClientRect();
    const nextFoldedTop =
      foldedTrace && cRectCards
        ? Math.max(0, Math.ceil(foldedTrace.getBoundingClientRect().bottom - cRectCards.top) + 12)
        : 0;
    if (next !== reserve) setReserve(next);
    if (nextTop !== topReserve) setTopReserve(nextTop);
    if (nextFoldedTop !== foldedTop) setFoldedTop(nextFoldedTop);

    // Re-measure the bottom bar after content changes (such as the grid-arrows checkbox or canvas note appearing).
    const canvasEl = canvasRef.current;
    const bottomEl = bottomRef.current;
    if (canvasEl && bottomEl) {
      const cRect = canvasEl.getBoundingClientRect();
      const bRect = bottomEl.getBoundingClientRect();
      const span = bRect.height > 0 ? Math.max(0, Math.ceil(cRect.bottom - bRect.top)) : 0;
      const nextBottom = span > 0 ? span + 12 : FLOAT_SPACE;
      if (span !== bars.bottomSpan || nextBottom !== bars.bottom) {
        setBars((prev) =>
          prev.bottomSpan === span && prev.bottom === nextBottom
            ? prev
            : { ...prev, bottom: nextBottom, bottomSpan: span },
        );
      }
    }
  });

  useLayoutEffect(refitCamera, [size.w, size.h, insets.top, insets.bottom, insets.left, insets.right]);

  useEffect(() => {
    const canvas = canvasRef.current as HTMLDivElement;
    let drag: {
      id: number;
      x: number;
      y: number;
      camera: Point;
      moving?: { region: Region; from: Area; to: Point };
    } | null = null;
    let dragged = false;

    /** Puts a drawing at a new place, and keeps every other drawing and the camera where they are. */
    const put = (region: Region, to: Point) => {
      holdCamera();
      placeDrawing(currentRegions(), region, to);
    };

    const finishDrag = () => {
      if (!drag) return;
      const { id, moving } = drag;
      drag = null;
      canvas.classList.remove('dragging');
      if (canvas.hasPointerCapture(id)) canvas.releasePointerCapture(id);
      if (moving && dragged) put(moving.region, moving.to);
    };
    const onEnd = (event: PointerEvent) => {
      if (drag?.id !== event.pointerId) return;
      // Touch implicitly captures the original SVG target until the canvas takes over.
      if (event.type === 'lostpointercapture' && event.target !== canvas) return;
      finishDrag();
    };
    const onDown = (event: PointerEvent) => {
      if (event.button !== 0 || !event.isPrimary || drag) return;
      if ((event.target as Element).closest('.phone-jump, .phone-readout, .machines-note, .decision select'))
        return;
      const handle = (event.target as Element).closest<SVGElement>('[data-move]');
      const region = handle?.dataset.move as Region | undefined;
      const from = region ? currentRegions()[region] : undefined;
      drag = {
        id: event.pointerId,
        x: event.clientX,
        y: event.clientY,
        camera: cameraPosition(),
        moving: region && from ? { region, from, to: from } : undefined,
      };
      dragged = false;
    };
    const onMove = (event: PointerEvent) => {
      if (!drag || event.pointerId !== drag.id) return;
      // A native menu or a release outside the window can swallow pointerup.
      if (!(event.buttons & 1)) return finishDrag();
      const dx = event.clientX - drag.x;
      const dy = event.clientY - drag.y;
      if (!dragged) {
        if (Math.hypot(dx, dy) < 4) return;
        // Capture only once the pointer moves so a click still reaches the original control.
        canvas.setPointerCapture(drag.id);
        dragged = true;
        canvas.classList.add('dragging');
      }
      const { moving, camera } = drag;
      if (moving) {
        const k = cameraScale();
        moving.to = { x: moving.from.x + dx / k, y: moving.from.y + dy / k };
        // The drawing follows the hand directly; the page draws it there for good on release.
        canvas
          .querySelector(`[data-region="${moving.region}"]`)
          ?.setAttribute('transform', `translate(${moving.to.x} ${moving.to.y})`);
        return;
      }
      moveCamera(camera.x + dx, camera.y + dy);
    };
    /** Runs the control that was hit: the name of an axis, a view's remove button, or a row of the matrix. */
    const gridControl = (target: Element) => {
      const action = target.closest<SVGElement>('[data-pick-action]');
      if (action) {
        select(
          { kind: 'action', name: action.dataset.pickAction as string },
          getState().views.some((v) => v.kind === 'overview') ? undefined : action,
        );
        return true;
      }
      const job = target.closest<SVGElement>('[data-pick-job]');
      if (job) {
        selectJob(Number(job.dataset.pickJob));
        return true;
      }
      const axis = target.closest<SVGElement>('[data-axis]');
      if (axis) {
        const pick = axis.dataset.axis as string;
        const reopening = closed.current.pick === pick && performance.now() - closed.current.at < 300;
        if (!reopening) setPicking({ pick, at: axis });
        return true;
      }
      const hide = target.closest<SVGElement>('[data-hide-machine]');
      if (hide) {
        hideMachine(hide.dataset.hideMachine as string);
        return true;
      }
      const remove = target.closest<SVGElement>('[data-remove-view]');
      if (remove) {
        removeView(Number(remove.dataset.removeView));
        return true;
      }
      return false;
    };
    const onClick = (event: MouseEvent) => {
      if (dragged) {
        dragged = false;
        // Do not pin the item under the pointer after a pan.
        if ((event.target as Element).closest('.overview')) event.stopPropagation();
        return;
      }
      if (gridControl(event.target as Element)) return;
      if ((event.target as Element).closest('.overview, .machines-note')) return;
      const step = (event.target as Element).closest<SVGElement>('[data-step]');
      if (step) {
        void goToStep(Number(step.dataset.step));
        return;
      }
      const hit = (event.target as Element).closest<SVGElement>('[data-sel]');
      if (hit) selectFromKey(hit.dataset.sel as string, hit);
      else if (getState().selection) select(null);
    };
    /** A double click on a drawing's move handle zooms to that drawing. */
    const onDouble = (event: MouseEvent) => {
      const handle = (event.target as Element).closest<SVGElement>('[data-move]');
      if (handle) focusRegion(handle.dataset.move as Region);
    };
    const onKey = (event: KeyboardEvent) => {
      const region = (event.target as SVGElement).dataset?.move as Region | undefined;
      if (region && (event.key === 'Enter' || event.key === ' ')) {
        event.preventDefault();
        focusRegion(region);
        return;
      }
      const arrow = {
        ArrowLeft: [-1, 0],
        ArrowRight: [1, 0],
        ArrowUp: [0, -1],
        ArrowDown: [0, 1],
      }[event.key];
      const from = region && currentRegions()[region];
      if (region && arrow && from) {
        // Arrows move a focused drawing, not the step of the trace.
        event.preventDefault();
        event.stopPropagation();
        const step = event.shiftKey ? 64 : 16;
        put(region, {
          x: from.x + arrow[0] * step,
          y: from.y + arrow[1] * step,
        });
        return;
      }
      if (event.key !== 'Enter' && event.key !== ' ') return;
      const sel = (event.target as SVGElement).dataset?.sel;
      const step = (event.target as SVGElement).dataset?.step;
      if (step) {
        event.preventDefault();
        void goToStep(Number(step));
      } else if (sel) {
        event.preventDefault();
        selectFromKey(sel, event.target as Element);
      } else if (gridControl(event.target as Element)) {
        event.preventDefault();
      }
    };
    const onWheel = (event: WheelEvent) => {
      if ((event.target as Element).closest('#machine-source')) return;
      const phone = matchMedia('(max-width:760px)').matches;
      if (phone && !event.ctrlKey && !event.metaKey) return;
      event.preventDefault();
      if (event.ctrlKey || event.metaKey) {
        const rect = canvas.getBoundingClientRect();
        zoomBy(Math.exp(-event.deltaY * 0.01), event.clientX - rect.left, event.clientY - rect.top);
      } else {
        panCamera(event.deltaX, event.deltaY);
      }
    };

    canvas.addEventListener('pointerdown', onDown);
    window.addEventListener('pointermove', onMove);
    window.addEventListener('pointerup', onEnd);
    window.addEventListener('pointercancel', onEnd);
    canvas.addEventListener('lostpointercapture', onEnd);
    window.addEventListener('contextmenu', finishDrag);
    window.addEventListener('blur', finishDrag);
    canvas.addEventListener('click', onClick);
    canvas.addEventListener('dblclick', onDouble);
    canvas.addEventListener('keydown', onKey);
    canvas.addEventListener('wheel', onWheel, { passive: false });
    const measureBars = () => {
      const cRect = canvas.getBoundingClientRect();
      const bEl = bottomRef.current;
      const bRect = bEl?.getBoundingClientRect();
      const span = bRect && bRect.height > 0 ? Math.max(0, Math.ceil(cRect.bottom - bRect.top)) : 0;
      setSize({ w: canvas.clientWidth, h: canvas.clientHeight });
      setBars({
        // The error box is not counted: a save that does not compile must not move the drawing.
        top: (topRef.current?.querySelector<HTMLElement>('.toolbar')?.offsetHeight ?? 0) + FLOAT_SPACE,
        bottom: span > 0 ? span + 12 : FLOAT_SPACE,
        bottomSpan: span,
      });
    };
    const measureCards = () => {
      const box = cardsRef.current;
      const cardsFloat = box && getComputedStyle(box).position !== 'static';
      const open = cardsFloat && box.querySelector('.card[data-docked]:not(.folded)');
      const docked = cardsFloat && box.querySelector('.card[data-docked]');
      const next = box && open ? box.offsetWidth + FLOAT_SPACE : 0;
      const nextTop = box && docked ? box.offsetWidth + FLOAT_SPACE : 0;
      const foldedTrace =
        box && cardsFloat && !open ? box.querySelector<HTMLElement>('.trace-card[data-docked].folded') : null;
      const cRectCards = canvasRef.current?.getBoundingClientRect();
      const nextFoldedTop =
        foldedTrace && cRectCards
          ? Math.max(0, Math.ceil(foldedTrace.getBoundingClientRect().bottom - cRectCards.top) + 12)
          : 0;
      setReserve((prev) => (prev === next ? prev : next));
      setTopReserve((prev) => (prev === nextTop ? prev : nextTop));
      setFoldedTop((prev) => (prev === nextFoldedTop ? prev : nextFoldedTop));
    };
    const resize = new ResizeObserver(() => {
      measureBars();
      measureCards();
    });
    resize.observe(canvas);
    resize.observe(topRef.current?.querySelector('.toolbar') as Element);
    resize.observe(bottomRef.current as HTMLDivElement);
    if (cardsRef.current) resize.observe(cardsRef.current);
    const cardsObserver =
      cardsRef.current && typeof MutationObserver === 'function' ? new MutationObserver(measureCards) : null;
    if (cardsRef.current && cardsObserver) {
      cardsObserver.observe(cardsRef.current, {
        attributes: true,
        subtree: true,
        attributeFilter: ['data-docked', 'class'],
      });
    }
    return () => {
      canvas.removeEventListener('pointerdown', onDown);
      window.removeEventListener('pointermove', onMove);
      window.removeEventListener('pointerup', onEnd);
      window.removeEventListener('pointercancel', onEnd);
      canvas.removeEventListener('lostpointercapture', onEnd);
      window.removeEventListener('contextmenu', finishDrag);
      window.removeEventListener('blur', finishDrag);
      canvas.removeEventListener('click', onClick);
      canvas.removeEventListener('dblclick', onDouble);
      canvas.removeEventListener('keydown', onKey);
      canvas.removeEventListener('wheel', onWheel);
      resize.disconnect();
      cardsObserver?.disconnect();
    };
  }, []);

  return (
    <>
      <div className="float float-top" ref={topRef} style={topReserve ? { right: topReserve } : undefined}>
        {children}
      </div>
      <div className="rail-slot" ref={leftRef} style={{ top: bars.top, bottom: 12 }}>
        <Rail compact={compact} />
      </div>
      {cards && (
        <div className="cards" ref={cardsRef} style={{ bottom: insets.bottom }}>
          {!compact && cards}
        </div>
      )}
      <div className="canvas" id="canvas" ref={canvasRef}>
        <svg
          id="world"
          aria-label="Canvas"
          style={
            phone && phoneBottomH > 0
              ? { height: `calc(100% - ${phoneBottomH}px)` }
              : !phone && bars.bottomSpan > 0
                ? { height: `calc(100% - ${bars.bottomSpan + 4}px)` }
                : undefined
          }
        >
          <g id="cam" ref={worldRef}>
            {(
              [
                ['decision', decision.box && decision.body],
                ['overview', overview.box && overview.body],
                ['machines', machinesView.box && machinesView.body],
                ['claims', claims.box && claims.body],
                ['refinement', refinement.box && refinement.body],
                ['graph', graph.box && graph.body],
                ['states', grid.box && <g className="grid-in">{grid.body}</g>],
                ['sequence', sequence.box && sequence.body],
                ['timeline', timeline.box && timeline.body],
                ['matrix', matrix.box && matrix.body],
              ] as [Region, ReactNode][]
            ).map(([name, body]) =>
              body && regions[name] ? (
                <g key={name} data-region={name} transform={place(regions[name])}>
                  {drawings > 1 && <MoveHandle region={name} label={LABELS[name]} />}
                  {body}
                </g>
              ) : null,
            )}
          </g>
        </svg>
        <div className="message" id="message" hidden={!message}>
          {message}
        </div>
        {showPhoneReadout && <PhoneReadout bottomOffset={showPhoneJump ? PHONE_JUMP_H : 0} />}
        {showPhoneJump && (
          <nav ref={jumpRef} className="phone-jump" data-more={jumpMore} aria-label="Views on canvas">
            {phoneJumpItems.map((item) => (
              <button key={item.key} type="button" className="phone-jump-link" onClick={item.onClick}>
                {item.label}
              </button>
            ))}
          </nav>
        )}
      </div>
      <div
        className="float float-bottom"
        ref={bottomRef}
        style={leftReserve ? { left: leftReserve } : undefined}
      >
        <div className="float-left">
          <AgentSign />
          {note && (
            <p className="chip canvas-note" id="canvas-note">
              {note}
            </p>
          )}
          {(grid.box || s.model) && (
            <div className="chip grid-tools" id="grid-tools">
              {grid.box && grid.top}
              <button
                className="add-grid"
                type="button"
                aria-haspopup="listbox"
                aria-expanded={picking?.pick === 'add' ? 'true' : 'false'}
                onClick={(event) => {
                  const reopening =
                    closed.current.pick === 'add' && performance.now() - closed.current.at < 300;
                  if (!reopening) setPicking({ pick: 'add', at: event.currentTarget });
                }}
              >
                Add view
              </button>
            </div>
          )}
        </div>
        {box && (
          <div className="zoom-box" id="zoom-box">
            {!phone && ((decision.box && drawings > 1) || (overview.box && grid.box)) && (
              <fieldset className="flow" aria-label="Zoom to view">
                {decision.box && (
                  <button
                    className="zoom wide"
                    type="button"
                    aria-keyshortcuts="7"
                    onClick={() => focusRegion('decision')}
                  >
                    Flow <kbd>7</kbd>
                  </button>
                )}
                {overview.box && (
                  <button
                    className="zoom wide"
                    type="button"
                    aria-keyshortcuts="6"
                    onClick={() => focusRegion('overview')}
                  >
                    Overview <kbd>6</kbd>
                  </button>
                )}
                {grid.box && (
                  <button
                    className="zoom wide"
                    type="button"
                    aria-keyshortcuts="2"
                    onClick={() => focusRegion('states')}
                  >
                    States <kbd>2</kbd>
                  </button>
                )}
              </fieldset>
            )}
            {machinesView.box && (s.selection?.kind === 'node' || s.selection?.kind === 'action') && (
              <button
                className="zoom wide"
                type="button"
                aria-pressed={s.isolate}
                aria-keyshortcuts="i"
                title="Hide unrelated arrows for the selected state or action (I)"
                onClick={() => setIsolate(!s.isolate)}
              >
                Isolate
                <kbd aria-hidden="true">I</kbd>
              </button>
            )}
            {machinesView.box && (
              <fieldset className="flow" aria-label="Machine direction">
                <button
                  className="zoom wide"
                  type="button"
                  aria-pressed={!machinesView.down}
                  title="Draw the machines left to right"
                  onClick={() => setFlow('across')}
                >
                  Horizontal
                </button>
                <button
                  className="zoom wide"
                  type="button"
                  aria-pressed={!!machinesView.down}
                  title="Draw the machines top to bottom"
                  onClick={() => setFlow('down')}
                >
                  Vertical
                </button>
              </fieldset>
            )}
            <button className="zoom" type="button" aria-label="Zoom out" onClick={() => zoomBy(0.8)}>
              −
            </button>
            <button className="zoom" type="button" aria-label="Zoom in" onClick={() => zoomBy(1.25)}>
              +
            </button>
            {Object.keys(s.placed).length > 0 && (
              <button className="zoom wide" type="button" onClick={tidyDrawings}>
                Tidy
              </button>
            )}
            <button className="zoom wide" type="button" aria-keyshortcuts="f" onClick={fitCamera}>
              Fit
              <kbd aria-hidden="true">F</kbd>
            </button>
          </div>
        )}
      </div>
      {picking && axisMenu && (
        <PopupMenu
          key={picking.pick}
          anchor={picking.at}
          {...axisMenu}
          onClose={() => {
            closed.current = { pick: picking.pick, at: performance.now() };
            setPicking(null);
          }}
        />
      )}
      <Output />
    </>
  );
}
