'use client';

import { Fragment, type ReactNode, useCallback, useEffect, useRef, useState } from 'react';
import { actions, type Edge, type PhotoAction, PhotoGraph, PhotoGrid, photos, remember, trace } from './photo-graph';

function excerpt(source: string, declaration: string, assignment?: string) {
  const lines = source.split('\n');
  const first = lines.findIndex((line) => line.startsWith(declaration));
  if (first < 0) throw new Error(`Missing declaration: ${declaration}`);
  const last = lines.indexOf('', first);
  const body = lines.slice(first, last < 0 ? undefined : last);
  const highlight = body.findIndex((line) => line.trim().replace(/\s+/g, ' ') === assignment);
  if (assignment && highlight < 0) throw new Error(`Missing assignment: ${assignment}`);
  return { body, first: first + 1, line: first + 1 + highlight };
}

function Listing({ block, inert }: { block: ReturnType<typeof excerpt>; inert?: boolean }) {
  return (
    <pre inert={inert}>
      <code>
        {block.body.map((line, i) => {
          const number = i + block.first;
          return (
            <Fragment key={number}>
              {i > 0 && '\n'}
              <span data-line={number} className={number === block.line ? 'taken' : undefined}>
                {line
                  .split(/\b(state|action|init|next|require|if|else|invariant|reach|Bool|False|True)\b/)
                  .map((word, index) => {
                    if (index % 2 === 0) return word;
                    const role = word === 'Bool' ? 'type' : /True|False/.test(word) ? 'literal' : 'keyword';
                    return (
                      // biome-ignore lint/suspicious/noArrayIndexKey: immutable source token offsets
                      <span key={index} style={{ color: `var(--code-${role})` }}>
                        {word}
                      </span>
                    );
                  })}
              </span>
            </Fragment>
          );
        })}
      </code>
    </pre>
  );
}

// Two inks on a 130 × 75 grid. Both frames reference the same print.
function landscape() {
  const width = 130,
    height = 75;
  const pixels = Array.from({ length: height }, () => new Uint8Array(width));
  const bayer = [0, 8, 2, 10, 12, 4, 14, 6, 3, 11, 1, 9, 15, 7, 13, 5];
  function dot(x: number, y: number, tone: number, ink = 1) {
    if (x >= 0 && x < width) pixels[y][x] = tone * 16 > bayer[(y & 3) * 4 + (x & 3)] + 0.5 ? ink : 0;
  }
  // Interpolate a hand-drawn silhouette, then shade each column below it.
  function ridge(points: number[], shade: (x: number, y: number, h: number) => number) {
    for (let i = 2; i < points.length; i += 2) {
      const [a, b, c, d] = points.slice(i - 2, i + 2);
      for (let x = a; x < c; x++) {
        const top = Math.round(b + ((d - b) * (x - a)) / (c - a));
        for (let y = top; y < height; y++) dot(x, y, shade(x, y, y - top));
      }
    }
  }
  // Dusk, a gold sun and streaks of cloud.
  for (let y = 0; y < 49; y++)
    for (let x = 0; x < width; x++) {
      const r = Math.hypot(x - 85, y - 19);
      dot(x, y, (y / 42) ** 2 * 0.83);
      if (r < 9.2) dot(x, y, 1, 2);
      else if (r < 14) dot(x, y, (14 - r) * 0.039, 2);
    }
  for (const [x, y, w] of [
    [0, 13, 21],
    [6, 12, 9],
    [18, 15, 11],
    [0, 19, 9],
    [68, 24, 14],
    [75, 26, 15],
    [104, 10, 24],
    [110, 9, 12],
    [99, 12, 10],
    [116, 17, 14],
  ]) {
    for (let i = x; i < x + w; i++) dot(i, y, i > 74 && i < 95 ? 0 : 1);
  }
  ridge(
    [0, 37, 12, 27, 21, 32, 34, 23, 49, 33, 60, 25, 65, 30, 69, 28, 78, 36, 87, 32, 97, 38, 117, 24, 130, 34],
    (_x, _y, h) => (h === 0 ? 1 : 0.34),
  );
  // Snow fields break along the descending spurs of the peaks.
  ridge(
    [
      0, 44, 12, 36, 16, 37, 24, 27, 29, 25, 34, 20, 36, 21, 44, 12, 51, 21, 56, 22, 65, 32, 69, 31, 76, 38, 83, 40, 92,
      33, 96, 34, 105, 25, 108, 28, 111, 28, 120, 36, 130, 33,
    ],
    (x, y, h) => {
      const peak = x < 80 ? 44 : 105;
      const z = y - (peak === 44 ? 12 : 25);
      const side = x - peak + z * 0.32 + Math.sin(y * 0.75) * 1.3;
      const fold = Math.cos(side * 0.86 + z * 0.58) + Math.sin(side * 1.65 + z * 0.47);
      if (h === 0) return 1;
      if (side < 0) return 1.15 - h * 0.039 + fold * 0.27;
      return 0.43 - h * 0.026 + 0.26 * Math.sin(side * 0.98 - z * 0.92);
    },
  );
  ridge([0, 34, 15, 37, 36, 47, 57, 45, 68, 48, 84, 46, 102, 42, 130, 35], (_x, _y, h) =>
    h === 0 ? 1 : 0.89 - h * 0.025,
  );
  // The lake reflects broken strips of sky and sunlight.
  for (let y = 50; y < height; y++) {
    const v = y - 50;
    for (let x = 0; x < width; x++) {
      const wave = Math.sin(x * 0.25 + y * 13) + Math.sin(x * 0.16 - y * 2);
      const sun = Math.abs(x - 85 + wave * 2) < 6 + v * 0.19;
      const tone = v === 0 ? 1 : 0.28 + 0.22 * wave + (y % 3 === 0 ? 0.36 : 0);
      dot(x, y, sun ? tone + 0.09 : tone, sun ? 2 : 1);
    }
  }
  // Dark shoreline with sunlit tips on the pines.
  ridge([0, 56, 14, 62, 27, 64, 40, 69, 58, 75, 73, 76, 91, 76, 114, 67, 130, 60], () => 0);
  for (const [x, y, h] of [
    [0, 61, 14],
    [9, 61, 35],
    [18, 65, 19],
    [25, 66, 29],
    [34, 69, 14],
    [39, 71, 20],
    [107, 71, 11],
    [114, 69, 23],
    [125, 65, 33],
  ]) {
    for (let i = 0; i < h; i++) {
      const w = Math.floor((i + 1) * 0.25 * (0.46 + (i % 6) * 0.12));
      for (let j = -w; j <= w; j++) dot(x + j, y - h + i, 0);
      if (i % 6 === 5) dot(x + (x < 65 ? w : -w), y - h + i, 1, 2);
    }
  }
  // Coalesce adjacent pixels into horizontal runs instead of thousands of SVG nodes.
  const paths = ['', '', ''];
  pixels.forEach((row, y) => {
    for (let x = 0; x < width; ) {
      const start = x,
        ink = row[x++];
      while (row[x] === ink) x++;
      if (ink) paths[ink] += `M${start} ${y}h${x - start}v1H${start}z`;
    }
  });
  return paths;
}

const lake = landscape();

type PhotoState = (typeof photos.states)[number];
function Copies({ state, description }: { state: PhotoState; description: string }) {
  return (
    <svg viewBox="0 0 810 212" role="img" aria-label={description}>
      <defs>
        <g id="lake" transform="scale(2)" shapeRendering="crispEdges">
          <path fill="currentColor" d={lake[1]} />
          <path fill="var(--pen)" d={lake[2]} />
        </g>
      </defs>
      {(['phone', 'cloud'] as const).map((name, i) => (
        <g
          data-copy={name}
          key={name}
          className={state[name] === 'False' ? 'absent' : undefined}
          transform={`translate(${i ? 526 : 24} 15)`}
        >
          <use href="#lake" />
          <rect className="print-frame" width="260" height="150" />
          <path
            d="M-7 0h-8M0-7v-8M267 0h8M260-7v-8M-7 150h-8M0 157v8M267 150h8M260 157v8"
            stroke="currentColor"
            opacity=".6"
          />
          <path className="missing" d="M122 67l16 16m0-16-16 16" />
          <text x="130" y="187">
            {i ? 'In the cloud' : 'On the phone'}
          </text>
        </g>
      ))}
      <g className="connection">
        <path d="M284 90H526" />
        <circle cx="284" cy="90" r="3" />
        <circle cx="526" cy="90" r="3" />
        <text x="405" y="76">
          {state.online === 'True' ? 'Online' : 'Offline'}
        </text>
      </g>
    </svg>
  );
}

const notes: Record<PhotoAction, ReactNode> = {
  go_offline: 'While the phone is offline, it misses any deletion in the cloud.',
  reconnect: 'Reconnecting lets the phone sync again. The copies haven’t changed yet.',
  delete_in_cloud: (
    <>
      Deleting the cloud copy also clears the phone’s copy <em>if the phone is online</em>.
      <p>
        The prime in <code>phone&#39;</code> means the value after this action.
      </p>
    </>
  ),
  sync: 'If the copies disagree, the phone uploads its copy. It has no way to tell that someone deleted the photo.',
};
const variants = Object.entries(notes).map(([name, note]) => ({
  name,
  note,
  block: excerpt(photos.source, `action ${name}`),
}));
const initial = {
  state: excerpt(photos.source, 'state online'),
  init: excerpt(photos.source, 'init {'),
  invariant: excerpt(photos.source, 'invariant stays_deleted'),
};

function describe(id: number, action?: PhotoAction) {
  const state = photos.states[id];
  const online = state.online === 'True';
  if (state.failed) return 'The phone uploaded its copy. The deleted photo is back.';
  if (state.phone === 'False') return 'The phone received the deletion. Both copies are gone.';
  if (state.cloud === 'True')
    return online ? 'The photo is now in both places.' : 'The phone is offline. It won’t see changes in the cloud.';
  if (!online)
    return action === 'delete_in_cloud'
      ? 'The cloud copy is gone. The phone still has its copy.'
      : 'The only copy is on the offline phone.';
  return id === 0 ? 'The new photo is on your phone.' : 'The phone is back online. The cloud copy is missing.';
}

export function PhotoModel() {
  const [history, setHistory] = useState([0]);
  const [open, setOpen] = useState(false);
  const next = useRef<HTMLButtonElement>(null);
  const more = useRef<HTMLButtonElement>(null);
  const id = history[history.length - 1];
  const state = photos.states[id];
  const last = photos.edges.find(([from, to]) => from === history.at(-2) && to === id)?.[2];
  const description = describe(id, last);
  const lesson = last ?? 'delete_in_cloud';

  // Resume the checked trace whenever a detour returns to a state on that path.
  const available = photos.edges.filter(([from]) => from === id);
  const suggested = trace[photos.sequence.indexOf(id)];
  const done = state.failed || state.phone === 'False';
  const primary = done ? null : (available.find(([, , name]) => name === suggested) ?? available[0]);
  const alternatives: (Edge | null)[] = available.filter((edge) => edge !== primary);
  if (primary && history.length > 1) alternatives.push(null);

  function offer(edge: Edge | null) {
    const action = edge?.[2] ?? 'reset';
    const title = action === 'reset' ? 'Start over' : action === 'sync' && id === 0 ? 'Upload photo' : actions[action];
    return (
      <button
        type="button"
        key={edge === primary ? 'primary' : action}
        data-next={edge === primary || undefined}
        ref={edge === primary ? next : undefined}
        data-action={action}
        onClick={() => {
          setHistory(edge ? [...history, edge[1]] : [0]);
          setOpen(false);
          next.current?.focus({ preventScroll: true });
        }}
      >
        {title}
      </button>
    );
  }

  return (
    <section id="model" className="photo-study">
      <h2>Describe a system</h2>
      <p className="standfirst">
        You take a photo and upload it. If you delete it from the cloud while your phone is offline, what happens when
        they sync again?
      </p>
      <figure className={state.online === 'False' ? 'copies offline' : 'copies'}>
        <Copies state={state} description={description} />
        <figcaption>
          <output aria-live="polite">{description}</output>
          {/* biome-ignore lint/a11y/useSemanticElements: inline action group in a figure caption */}
          <div
            className="walk"
            role="group"
            aria-label="Try the photo model"
            onKeyDown={(event) => {
              if (event.key === 'Escape' && open) {
                setOpen(false);
                more.current?.focus();
              }
            }}
          >
            <button
              type="button"
              data-back
              hidden={history.length === 1}
              onClick={() => {
                setHistory(history.slice(0, -1));
                setOpen(false);
                if (history.length === 2) next.current?.focus({ preventScroll: true });
              }}
            >
              ← Back
            </button>
            {offer(primary)}
            <button
              type="button"
              ref={more}
              hidden={!alternatives.length}
              aria-expanded={open}
              aria-controls="photo-options"
              onClick={() => setOpen(!open)}
            >
              Other actions
            </button>
            <div id="photo-options" hidden={!open}>
              {alternatives.map(offer)}
            </div>
          </div>
        </figcaption>
      </figure>
      <div className="lesson state-lesson">
        <div>
          <h3>
            <i>i.</i> State and initialization
          </h3>
          <Listing block={initial.state} />
          <Listing block={initial.init} />
        </div>
        <PhotoGrid key={history.length} ids={history} />
      </div>
      {/* Inactive listings still size the grid so stepping never moves the next section. */}
      <div className="lesson action-lesson">
        <div>
          <h3>
            <i>ii.</i> Actions
          </h3>
          <div className="excerpt">
            {variants.map(({ name, block }) => (
              <Listing key={name} block={block} inert={name !== lesson} />
            ))}
          </div>
        </div>
        <aside>
          {variants.map(({ name, note }) => (
            <div key={name} inert={lesson !== name}>
              {note}
            </div>
          ))}
        </aside>
      </div>
      <div className="lesson check-lesson">
        <div>
          <h3>
            <i>iii.</i> An invariant
          </h3>
          <Listing block={initial.invariant} />
        </div>
        <aside>
          Once deleted, the photo must stay out of the cloud. Only the checker reads <code>deleted</code> to test this
          rule.
        </aside>
      </div>
      <div className="study-links">
        <a href="#check">Check all reachable states ↓</a>
        <a href="/models/photos.tal">photos.tal</a>
      </div>
    </section>
  );
}

export function PhotoIcon() {
  return (
    <>
      <rect x="-39" y="-25" width="78" height="50" />
      <circle cx="16" cy="-10" r="6" />
      <path d="M-39 6l11-6 13-12L4 5l12-7 12 8 11-3M-39 10H39" />
      <path
        d="M-31 8l16-20M-25 8l12-16M-19 8l9-12M-13 8l6-8M-7 8l3-4M7 8l9-10M14 8l5-6M-32 15h26m8 0h17m6 0h7M-20 20h28m5 0h9"
        opacity=".65"
      />
    </>
  );
}

function Prints({ state }: { state: PhotoState }) {
  const absent = (
    <>
      <rect x="-39" y="-25" width="78" height="50" strokeDasharray="5 6" />
      <path d="M-8 -8L8 8M-8 8L8 -8" />
    </>
  );
  return (
    <svg viewBox="0 0 208 56" aria-hidden="true">
      <path className="link" d="M81 28H127" strokeDasharray={state.online === 'False' ? '4 7' : undefined} />
      <g transform="translate(42 28)">{state.phone === 'True' ? <PhotoIcon /> : absent}</g>
      <g transform="translate(166 28)">{state.cloud === 'True' ? <PhotoIcon /> : absent}</g>
    </svg>
  );
}

// Each numeral has its own pen gesture. Vary the control points only when
// entering a step, so a pause or a graph redraw never disturbs the ink.
const gestures = [
  'M15 3 C6 4 1 18 6 25 C11 32 23 29 27 20 C32 10 25 2 16 4 C9 5 5 11 5 16',
  'M20 4 C12 3 6 14 6 22 C6 32 16 31 22 23 C29 14 27 2 20 3 C17 3 14 6 12 9',
  'M5 13 C11 4 24 2 28 10 C34 21 19 29 9 27 C1 25 1 16 6 10 C9 6 15 4 20 4',
  'M25 24 C19 30 5 28 3 19 C1 10 12 3 20 4 C29 5 32 14 27 22 C23 28 16 31 10 30',
  'M24 8 C20 2 10 5 5 13 C0 21 6 30 14 29 C24 28 31 17 28 9 C26 2 16 1 8 7',
];

const strokes = gestures.map((d) => ({ d, width: 1.2 }));
function freshStroke(index: number) {
  const d = gestures[index].replace(/\d+/g, (value) => (Number(value) + Math.random() * 1.8 - 0.9).toFixed(2));
  return { d, width: 1.06 + Math.random() * 0.27 };
}

export function PhotoCheck() {
  const [fixed, setFixed] = useState(false);
  const [step, setStep] = useState(trace.length);
  const [playing, setPlaying] = useState(false);
  const [ink, setInk] = useState(strokes);
  const graph = fixed ? remember : photos;
  const report = graph.check;
  const notes = [
    'The phone uploads the new photo.',
    'Both copies still exist.',
    fixed ? 'The cloud stores a tombstone.' : 'The phone misses the deletion.',
    'The two copies disagree.',
    fixed ? 'The phone deletes its copy.' : 'The phone uploads its copy.',
  ];
  const readout = [
    'The new photo is on the phone.',
    'The photo is in both places.',
    'The phone is offline.',
    'The cloud copy is gone.',
    'The phone is online again.',
    fixed ? 'Both copies are gone. The rule holds.' : 'The photo returns. The rule breaks.',
  ][step];
  const continuing = step > 0 && step < trace.length;
  const deletion = excerpt(graph.source, 'action delete_in_cloud', fixed ? "tombstone' = True" : "cloud' = False");
  const sync = excerpt(graph.source, 'action sync', fixed ? "phone' = False" : "cloud' = phone");

  const select = useCallback(
    (n: number, play = false) => {
      setPlaying(play && n < trace.length);
      setStep(n);
      if (n > 0 && n !== step) {
        const mark = freshStroke(n - 1);
        setInk((old) => old.with(n - 1, mark));
      }
    },
    [step],
  );
  useEffect(() => {
    if (!playing) return;
    const timer = window.setTimeout(() => select(step + 1, true), 1100);
    return () => window.clearTimeout(timer);
  }, [playing, step, select]);

  function toggle() {
    if (playing) setPlaying(false);
    else select(step === trace.length ? 0 : step, true);
  }
  function version(fix: boolean) {
    setFixed(fix);
    select(trace.length);
  }

  return (
    <section id="check" className="photo-study">
      <h2>Find what can go wrong</h2>
      <p className="standfirst">
        Talia checks every state the model can reach. In the original model, the shortest path to a broken rule takes
        five steps.
      </p>
      <figure className="reach" id="canvas">
        <div className="graph-plate">
          <div className="graph-title">
            <strong>State graph</strong>
            <span>
              {report.states} states, {report.transitions} transitions
            </span>
          </div>
          <div className="paths">
            <PhotoGraph fixed={fixed} step={step} select={select} />
          </div>
        </div>
        <figcaption className="trace-steps">
          <h3>
            {fixed ? (
              <>
                The same five steps, <em>with the fix</em>
              </>
            ) : (
              <>
                Five steps to a <em>counterexample</em>
              </>
            )}
          </h3>
          <div className="trace-controls">
            <button type="button" className="replay" onClick={toggle}>
              <svg viewBox="0 0 16 16" aria-hidden="true">
                <path d={playing ? 'M5 3v10M11 3v10' : continuing ? 'M4 2v12l9-6Z' : 'M2 7A6 6 0 1 1 3.3 12M2 2v5h5'} />
              </svg>
              <span>{playing ? 'Pause' : continuing ? 'Continue' : 'Replay'}</span>
            </button>
            <span className="print-labels" aria-hidden="true">
              <i>Phone</i>
              <i>Cloud</i>
            </span>
          </div>
          <ol>
            {trace.map((name, i) => (
              <li key={graph.sequence[i + 1]}>
                <button type="button" data-step={i + 1} aria-pressed={step === i + 1} onClick={() => select(i + 1)}>
                  <i>
                    {i + 1}
                    <svg viewBox="0 0 32 32" aria-hidden="true">
                      <path d={ink[i].d} pathLength="1" strokeWidth={ink[i].width} />
                    </svg>
                  </i>
                  <span className="trace-action">{i === 0 ? 'First sync' : actions[name]}</span>
                  <span className="prints">
                    <Prints state={graph.states[graph.sequence[i + 1]]} />
                  </span>
                  <span className="trace-note">{notes[i]}</span>
                </button>
              </li>
            ))}
          </ol>
          <output aria-live="polite">{readout}</output>
        </figcaption>
      </figure>
      <div className="solution" id="sync">
        <div className="sync-heading">
          <h3>Change the sync rule</h3>
          {/* biome-ignore lint/a11y/useSemanticElements: a pair of buttons comparing two sources */}
          <div className="versions" role="group" aria-label="Compare deletion and sync rules">
            <button type="button" data-version="forget" onClick={() => version(false)} aria-pressed={!fixed}>
              Original
            </button>
            <button type="button" data-version="remember" onClick={() => version(true)} aria-pressed={fixed}>
              With the fix
            </button>
          </div>
        </div>
        <p>
          To the phone, a deleted photo looks just like a new one waiting to upload. The fix leaves a deletion record,
          called a <em>tombstone</em>, in the cloud for the phone to check.
        </p>
        <div className="lesson">
          <div className="delete-code">
            <Listing block={deletion} />
          </div>
          <div className="sync-code">
            <Listing block={sync} />
          </div>
        </div>
        <output aria-live="polite">
          {report.verdict === 'Holds' ? (
            <>
              Line {deletion.line} records the deletion. On sync, line {sync.line} removes the phone’s copy.{' '}
              <em>The rule holds in all {report.states} states.</em>
            </>
          ) : (
            <>
              Line {deletion.line} deletes the cloud copy. On sync, line {sync.line} uploads the phone’s copy.{' '}
              <em>The photo reappears in the cloud.</em>
            </>
          )}
        </output>
      </div>
      <div className="study-links to-bench">
        <a href="#workbench">Inside the Workbench ↓</a>
        <a href={`/models/${graph.filename}`}>{graph.filename}</a>
      </div>
    </section>
  );
}
