/* The part of a state-machine diagram that the site (site/lib/diagram-route.ts) and the workbench
   (serve-ui/src/diagram-route.ts) share: the drawing's nine numbers, the sizes of the text, and version 2 of the
   layout engine's output (src/view/diagram_layout/route.rs; docs/reference/layout.md). The two files are the same,
   and serve-ui/build.test.ts keeps them so. All sizes are viewbox units: the SVG is drawn 1:1. */

/** The version of the engine's output that this page reads. */
export const ENGINE_VERSION = 2;

/** The drawing's numbers (the owner's defaults): `rows` between two states across the flow, `port` between two arrows on
    one side of a state, `label` and `state` the type sizes, `wrap` the most characters on a line of a label, `lane`
    between two level runs, `track` between two upright runs in one gap, `corner` the radius of a corner, `weight` the
    width of a line. */
export const KNOBS = {
  rows: 46,
  port: 16,
  label: 14,
  state: 17,
  wrap: 12,
  lane: 9,
  track: 14,
  corner: 7,
  weight: 1.5,
} as const;

/** JetBrains Mono: a character is 0.6 of the type size wide. */
export const charWidth = (size: number) => size * 0.6;
export const lineHeight = (size: number) => size + 3;
/** The height of one line of a label. */
export const LABEL_H = lineHeight(KNOBS.label);

/** A name on lines of at most `most` characters, broken after an underscore. */
export function wrap(name: string, most: number = KNOBS.wrap): string[] {
  const lines: string[] = [];
  for (const p of name.split(/(?<=_)/)) {
    const last = lines[lines.length - 1];
    if (last !== undefined && last.length + p.length <= most) lines[lines.length - 1] = last + p;
    else lines.push(p);
  }
  return lines.length ? lines : [''];
}

const tenths = (v: number) => String(Math.round(v * 10));

/** The `route` line of the engine's input: the nine numbers in tenths. */
export const routeLine = () =>
  `route ${[KNOBS.rows, KNOBS.port, KNOBS.label, KNOBS.state, KNOBS.wrap, KNOBS.lane, KNOBS.track, KNOBS.corner, KNOBS.weight].map(tenths).join(' ')}`;

/** The first lines of every request: the version that this page speaks, then the `route` line. The engine refuses a
    request of another version, so a page and a Talia of different releases stop with a message. */
export const requestHead = () => [`v ${ENGINE_VERSION}`, routeLine()];

export type Pt = { x: number; y: number };
export type Box = { x0: number; y0: number; x1: number; y1: number };
/** One arrow of the engine's output: its corner points, its two ends (side, state, place on the side), whether it is a
    return (it runs back on a lane under the drawing), and its label box. */
export type EngineRoute = {
  out: { side: string; state: number; slot: number };
  in: { side: string; state: number; slot: number };
  back: boolean;
  lane: number;
  points: Pt[];
  label: Box | null;
};
/** The engine's output: its size, every node's box (states, then frame points, then the start dot, as in the input),
    the start dot and the start arrow it made room for, and each arrow by its line in the input. */
export type EngineLayout = {
  width: number;
  height: number;
  nodes: Box[];
  dot: Pt | null;
  start: Pt[] | null;
  routes: Map<number, EngineRoute>;
};

/** Reads version 2 of the engine's output; a page and an engine of other versions stop here with a message. */
export function readLayout(out: string): EngineLayout {
  const rows = out
    .trim()
    .split('\n')
    .map((l) => l.split(' '));
  const head = rows[0]?.join(' ') ?? '';
  if (head !== `v ${ENGINE_VERSION}`)
    throw new Error(
      `the layout engine answered in another version (${head.startsWith('v ') ? head : 'version 1'}); this page reads version ${ENGINE_VERSION}: use a page and a Talia of the same release`,
    );
  const refused = rows[1]?.[0] === 'error' ? rows[1] : null;
  if (refused) {
    const why = refused.slice(2).join(' ');
    throw new Error(`the layout engine refused the request at line ${refused[1]}: ${why}`);
  }
  const n = (s: string | undefined) => Number(s ?? 0) / 10;
  const L: EngineLayout = { width: 0, height: 0, nodes: [], dot: null, start: null, routes: new Map() };
  for (const r of rows.slice(1)) {
    switch (r[0]) {
      case 'size':
        L.width = n(r[1]);
        L.height = n(r[2]);
        break;
      case 'node':
        L.nodes.push({ x0: n(r[1]), y0: n(r[2]), x1: n(r[3]), y1: n(r[4]) });
        break;
      case 'dot':
        L.dot = { x: n(r[1]), y: n(r[2]) };
        break;
      case 'start': {
        const c = Number(r[1]);
        L.start = Array.from({ length: c }, (_, i) => ({ x: n(r[2 + 2 * i]), y: n(r[3 + 2 * i]) }));
        break;
      }
      case 'route': {
        const c = Number(r[10]);
        L.routes.set(Number(r[1]), {
          out: { side: r[2], state: Number(r[3]), slot: Number(r[4]) },
          in: { side: r[5], state: Number(r[6]), slot: Number(r[7]) },
          back: r[8] === '1',
          lane: Number(r[9]),
          points: Array.from({ length: c }, (_, i) => ({ x: n(r[11 + 2 * i]), y: n(r[12 + 2 * i]) })),
          label: null,
        });
        break;
      }
      case 'label': {
        const a = L.routes.get(Number(r[1]));
        if (a) a.label = { x0: n(r[2]), y0: n(r[3]), x1: n(r[4]), y1: n(r[5]) };
        break;
      }
    }
  }
  return L;
}

/** Straight runs through the corner points, each corner rounded with radius `corner` (less on a short run). */
export function roundedPath(points: Pt[], corner: number = KNOBS.corner): string {
  if (points.length === 0) return '';
  const f = (p: Pt) => `${+p.x.toFixed(2)},${+p.y.toFixed(2)}`;
  let d = `M${f(points[0])}`;
  for (let i = 1; i < points.length - 1; i++) {
    const [a, p, b] = [points[i - 1], points[i], points[i + 1]];
    const la = Math.hypot(p.x - a.x, p.y - a.y);
    const lb = Math.hypot(b.x - p.x, b.y - p.y);
    const r = Math.min(corner, la / 2, lb / 2);
    if (r <= 0 || la === 0 || lb === 0) {
      d += ` L${f(p)}`;
      continue;
    }
    const before = { x: p.x - ((p.x - a.x) / la) * r, y: p.y - ((p.y - a.y) / la) * r };
    const after = { x: p.x + ((b.x - p.x) / lb) * r, y: p.y + ((b.y - p.y) / lb) * r };
    d += ` L${f(before)} Q${f(p)} ${f(after)}`;
  }
  if (points.length > 1) d += ` L${f(points[points.length - 1])}`;
  return d;
}

/** Points along a path of M, L, Q and C pieces, `per` to each piece. */
export function pathPoints(d: string, per = 12): Pt[] {
  const out: Pt[] = [];
  let at: Pt = { x: 0, y: 0 };
  for (const [, cmd, args] of d.matchAll(/([MLQC])([^MLQC]*)/g)) {
    const q = (args.match(/-?[\d.]+/g) ?? []).map(Number);
    const pts: Pt[] = [];
    for (let i = 0; i + 1 < q.length; i += 2) pts.push({ x: q[i], y: q[i + 1] });
    if (cmd === 'M') {
      at = pts[pts.length - 1] ?? at;
      out.push(at);
      continue;
    }
    const to = pts[pts.length - 1] ?? at;
    for (let i = 1; i <= per; i++) {
      const t = i / per;
      const u = 1 - t;
      if (cmd === 'Q' && pts.length >= 2) {
        const c = pts[0];
        out.push({
          x: u * u * at.x + 2 * u * t * c.x + t * t * to.x,
          y: u * u * at.y + 2 * u * t * c.y + t * t * to.y,
        });
      } else if (cmd === 'C' && pts.length >= 3) {
        const [c1, c2] = pts;
        out.push({
          x: u * u * u * at.x + 3 * u * u * t * c1.x + 3 * u * t * t * c2.x + t * t * t * to.x,
          y: u * u * u * at.y + 3 * u * u * t * c1.y + 3 * u * t * t * c2.y + t * t * t * to.y,
        });
      } else {
        out.push({ x: at.x + (to.x - at.x) * t, y: at.y + (to.y - at.y) * t });
      }
    }
    at = to;
  }
  return out;
}

export const insideBox = (p: Pt, b: Box) => p.x > b.x0 && p.x < b.x1 && p.y > b.y0 && p.y < b.y1;

/** The straight runs from where they first leave the box (they start inside it); null if they never leave. */
export function clipPoints(points: Pt[], b: Box): Pt[] | null {
  for (let i = 0; i + 1 < points.length; i++) {
    const [p, q] = [points[i], points[i + 1]];
    if (!insideBox(p, b)) return points.slice(i);
    if (!insideBox(q, b)) {
      if (p.x === q.x) return [{ x: p.x, y: q.y > p.y ? b.y1 : b.y0 }, ...points.slice(i + 1)];
      return [{ x: q.x > p.x ? b.x1 : b.x0, y: p.y }, ...points.slice(i + 1)];
    }
  }
  return null;
}

/** The corner points with the frame's edge put before the first one, for an arrow that starts on the frame: the
    first run is extended to the frame (left to right) or the first point gets a run from the frame's top (top to
    bottom). */
export function fromFrameEdge(points: Pt[], frame: Box, vertical: boolean): Pt[] {
  if (points.length === 0) return points;
  const p0 = points[0];
  const first = vertical ? { x: p0.x, y: frame.y0 } : { x: frame.x0, y: p0.y };
  const same = points.length > 1 && (vertical ? points[1].x === p0.x : points[1].y === p0.y);
  return [first, ...(same ? points.slice(1) : points)];
}
