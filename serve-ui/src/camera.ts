import { embedded } from './mode';
/* The canvas camera. Dragging and zooming happen on every pointer event, so they set the transform directly and never
   re-render the page. */

import { union } from './arrange';
import { type Cam, type CameraEvent, initialCamera, step } from './camera-state';

export type Box = { w: number; h: number };
export type Area = Box & { x: number; y: number };
export type Region =
  | 'decision'
  | 'overview'
  | 'machines'
  | 'claims'
  | 'states'
  | 'refinement'
  | 'graph'
  | 'sequence'
  | 'timeline'
  | 'matrix';
export type Rect = { left: number; right: number; top: number; bottom: number };
/** The canvas area that a fitted drawing leaves free, for the floating bars and panes around its edges. */
export type Insets = {
  top: number;
  bottom: number;
  left: number;
  right: number;
};
type Point = { x: number; y: number };

let cam: Cam | null = null;
let content: Area | null = null;
let state = initialCamera;
let regions: Partial<Record<Region, Area>> = {};
let insets: Insets = { top: 24, bottom: 24, left: 0, right: 0 };
let canvas: HTMLElement | null = null;
let world: SVGGElement | null = null;
let moved: (() => void) | null = null;
let glideFrame = 0;

function send(event: CameraEvent): void {
  state = step(state, event);
}

/** The room left around a fitted drawing, in both directions. */
export const MARGIN = 48;
/** The share of that room a fitted drawing fills, so it does not touch the edge of the room. */
const FIT_ROOM = 0.96;
/** How far a drawing's move handle reaches left of the drawing, in canvas units. */
export const HANDLE_REACH = embedded ? 0 : 40;
const GLIDE_MS = 250;
/** Below this scale the 12px labels of a drawing are too small to read. */
const READABLE = 0.8;

/** The disclosure can only grow within the space reserved at layout time. */
const NOTE_MAX_CSS_PX = 13;

function apply(): void {
  if (!cam) return;
  world?.setAttribute('transform', `translate(${cam.x} ${cam.y}) scale(${cam.k})`);
  if (world) {
    for (const el of world.querySelectorAll<SVGGElement>('[data-machines-note]')) {
      const baseFs = Number(el.dataset.baseFs || '11');
      const rendered = baseFs * cam.k;
      const scale = Math.min(
        Number(el.dataset.maxScale ?? 1),
        Math.max(1, 10.5 / rendered),
        NOTE_MAX_CSS_PX / rendered,
      );
      if (scale === 1) el.removeAttribute('transform');
      else el.setAttribute('transform', `scale(${scale})`);
    }
  }
}

/** Calls back when the drawing moves on screen. */
export function onCameraMove(listener: () => void): () => void {
  moved = listener;
  return () => {
    moved = null;
  };
}

export function attachCamera(canvasElement: HTMLElement, worldElement: SVGGElement): void {
  canvas = canvasElement;
  world = worldElement;
}

/** The camera moves by itself here, so nothing that follows a hand on the camera hears about it. Keyboard work gets no
    motion, unless `always`: a grid arriving after a long wait is not a repeated key. */
function glide(to: Cam, done?: () => void, always = false): void {
  cancelAnimationFrame(glideFrame);
  const from = cam;
  const still =
    !from ||
    (!always && document.documentElement.dataset.input === 'key') ||
    matchMedia('(prefers-reduced-motion: reduce)').matches;
  if (still) {
    send({ type: 'arrived' });
    cam = to;
    apply();
    done?.();
    return;
  }
  const start = performance.now();
  const frame = (now: number) => {
    const t = Math.min(1, (now - start) / GLIDE_MS);
    const eased = t < 0.5 ? 4 * t * t * t : 1 - (-2 * t + 2) ** 3 / 2;
    cam = {
      k: from.k + (to.k - from.k) * eased,
      x: from.x + (to.x - from.x) * eased,
      y: from.y + (to.y - from.y) * eased,
    };
    apply();
    if (t < 1) {
      glideFrame = requestAnimationFrame(frame);
      return;
    }
    send({ type: 'arrived' });
    done?.();
  };
  glideFrame = requestAnimationFrame(frame);
}

/** A hand on the camera: any glide ends, and this is now the place to stay. */
function takeCamera(): void {
  cancelAnimationFrame(glideFrame);
  send({ type: 'hand' });
}

/** Makes a part of the drawing readable, given in screen coordinates. It stays still if it already is, and otherwise
    goes there, leaving `reserve` free on the right. */
export function focusRect(part: Rect, reserve: number, done: () => void): void {
  const rect = canvas?.getBoundingClientRect();
  if (!cam || !rect) {
    done();
    return;
  }
  const visible =
    part.left >= rect.left + insets.left &&
    part.right <= rect.right - insets.right &&
    part.top >= rect.top + insets.top - MARGIN / 4 &&
    part.bottom <= rect.bottom - insets.bottom + MARGIN / 4;
  if (visible && cam.k >= READABLE) {
    done();
    return;
  }
  send({ type: 'focus', from: cam });
  const width = (part.right - part.left) / cam.k;
  const height = (part.bottom - part.top) / cam.k;
  const worldX = (part.left - rect.left - cam.x) / cam.k;
  const worldY = (part.top - rect.top - cam.y) / cam.k;
  const roomW = rect.width - insets.left - insets.right - MARGIN - reserve;
  const roomH = rect.height - insets.top - insets.bottom;
  const k = Math.max(0.2, Math.min(1.3, roomW / width, roomH / height));
  glide(
    {
      k,
      x: insets.left + MARGIN / 2 + (roomW - width * k) / 2 - worldX * k,
      y: insets.top + (roomH - height * k) / 2 - worldY * k,
    },
    done,
  );
}

/** Goes back to where the camera was before the focus, if nothing has moved it since. */
export function restoreCamera(): void {
  const to = state.saved;
  if (!to) return;
  send({ type: 'restore' });
  glide(to);
}

function fitted(drawing: Area): Cam | null {
  const rect = canvas?.getBoundingClientRect();
  if (!rect?.width) return null;
  // Reserve the overview's handle before a saved result adds a second drawing.
  const reach = regions.overview || Object.keys(regions).length > 1 ? HANDLE_REACH : 0;
  const area = { ...drawing, x: drawing.x - reach, w: drawing.w + reach };
  const room = rect.height - insets.top - insets.bottom;
  // Floating panes at the left and right edges cover the canvas there, so a fitted drawing stays between them.
  const roomW = Math.max(120, rect.width - insets.left - insets.right);
  // On a phone, keep scale >= 1 so every drawing stays readable and pannable.
  // On desktop, fit Refinement and State graph to the free canvas width between open panes without letting 11px text drop below 10px.
  const phone = typeof innerWidth === 'number' && innerWidth <= 760;
  const minK = phone && !embedded ? 1 : regions.refinement || regions.graph ? 10.1 / 11 : 0.2;
  const k = Math.max(minK, Math.min(1.3, (FIT_ROOM * (roomW - MARGIN)) / area.w, (FIT_ROOM * room) / area.h));
  return {
    k,
    x:
      area.w * k > roomW
        ? insets.left + MARGIN / 2 - area.x * k
        : insets.left + (roomW - area.w * k) / 2 - area.x * k,
    y: area.h * k > room ? insets.top + 8 - area.y * k : insets.top + (room - area.h * k) / 2 - area.y * k,
  };
}

/** Keep the overview in place when the trace arrives. Explicit Fit still shows both. */
function automaticArea(area: Area): Area {
  if (regions.decision && regions.overview && regions.states && Object.keys(regions).length === 3) {
    const pair = union(regions.decision, regions.overview);
    if (regions.states.y >= pair.y + pair.h) return pair;
  }
  if (regions.overview && regions.states && Object.keys(regions).length === 2) return regions.overview;
  return area;
}

function fitArea(area: Area): void {
  const to = fitted(area);
  if (!to) return;
  const gliding = state.arranging;
  send({ type: 'fit' });
  if (gliding) {
    glide(to, undefined, true);
    return;
  }
  cancelAnimationFrame(glideFrame);
  cam = to;
  apply();
  moved?.();
}

export function fitCamera(): void {
  if (content) fitArea(content);
}

/** Zooms to one drawing. */
export function focusRegion(region: Region): void {
  const area = regions[region];
  if (area) fitArea(area);
}

/** Pans directly to a world coordinate without zooming below readable scale (used by the phone view-jump bar). */
export function panToPoint(wx: number, wy: number, reach = 0): void {
  const rect = canvas?.getBoundingClientRect();
  if (!rect?.width) return;
  const phone = typeof innerWidth === 'number' && innerWidth <= 760;
  const k = phone ? Math.max(1, cam?.k ?? 1) : (cam?.k ?? 1);
  const to: Cam = {
    k,
    x: insets.left + MARGIN / 2 - (wx - reach) * k,
    y: insets.top + 8 - wy * k,
  };
  takeCamera();
  glide(to, moved ?? undefined, true);
}

/** Pans directly to the top-left of one drawing without zooming below readable scale (used by the phone view-jump bar). */
export function panToRegion(region: Region): void {
  const area = regions[region];
  if (!area) return;
  const reach = Object.keys(regions).length > 1 ? HANDLE_REACH : 0;
  panToPoint(area.x, area.y, reach);
}

/** After a render: a drawing of a new size fits itself, and otherwise the camera stays where it is. A drawing that was
    already there starts from where it was on screen and glides, so the canvas never jumps. */
export function syncCamera(
  box: Area | null,
  nextRegions: Partial<Record<Region, Area>>,
  nextInsets: Insets,
): void {
  const before = content;
  const beforeRegions = regions;
  content = box;
  regions = nextRegions;
  insets = nextInsets;
  if (!box) return;
  const same = before && before.x === box.x && before.y === box.y && before.w === box.w && before.h === box.h;
  if (cam && (same || state.holding)) {
    send({ type: 'kept' });
    apply();
    return;
  }
  const names: Region[] = [
    'decision',
    'overview',
    'machines',
    'claims',
    'states',
    'refinement',
    'graph',
    'sequence',
    'timeline',
    'matrix',
  ];
  const kept = names.find((name) => beforeRegions[name] && nextRegions[name]) ?? 'states';
  const from = beforeRegions[kept];
  const at = nextRegions[kept];
  const target = automaticArea(box);
  const to = fitted(target);
  if (!cam || !before || !from || !at || !to) {
    fitArea(target);
    return;
  }
  cancelAnimationFrame(glideFrame);
  cam = {
    k: cam.k,
    x: cam.x + (from.x - at.x) * cam.k,
    y: cam.y + (from.y - at.y) * cam.k,
  };
  apply();
  moved?.();
  send({ type: 'arrange' });
  glide(
    to,
    undefined,
    names.some((name) => Boolean(beforeRegions[name]) !== Boolean(nextRegions[name])),
  );
}

/** The next arrangement moves one drawing by hand: keep the camera, so the other drawings stay put on screen. */
export function holdCamera(): void {
  send({ type: 'hold' });
}

/** The room for the drawing changed: fit again, unless a hand placed the view. */
export function refitCamera(): void {
  if (content && state.placedBy === 'page') fitArea(automaticArea(content));
}

/** Where each drawing is now, in canvas units. */
export function currentRegions(): Partial<Record<Region, Area>> {
  return regions;
}

/** Screen pixels for one canvas unit. */
export function cameraScale(): number {
  return cam?.k ?? 1;
}

export function resetCamera(): void {
  cam = null;
}

export function zoomBy(factor: number, cx?: number, cy?: number): void {
  const rect = canvas?.getBoundingClientRect();
  if (!cam || !rect) return;
  takeCamera();
  const px = cx ?? rect.width / 2;
  const py = cy ?? rect.height / 2;
  const k = Math.max(0.2, Math.min(4, cam.k * factor));
  cam.x = px - ((px - cam.x) * k) / cam.k;
  cam.y = py - ((py - cam.y) * k) / cam.k;
  cam.k = k;
  apply();
  moved?.();
}

export function cameraPosition(): Point {
  return { x: cam?.x ?? 0, y: cam?.y ?? 0 };
}

export function moveCamera(x: number, y: number): void {
  if (!cam) return;
  takeCamera();
  cam.x = x;
  cam.y = y;
  apply();
  moved?.();
}

export function panCamera(dx: number, dy: number): void {
  if (cam) moveCamera(cam.x - dx, cam.y - dy);
}
