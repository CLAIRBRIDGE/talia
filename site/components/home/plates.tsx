'use client';

import { useState } from 'react';
import graphs from './atlas-data.json';
import { PhotoIcon } from './photo-study';

type Point = [number, number];
type Options = { fixed: boolean };
type Graph = { edges: (number | string)[][] };
function next(graph: Graph, id: number, action: string) {
  const edge = graph.edges.find(([from, , name]) => from === id && name === action);
  if (!edge || typeof edge[1] !== 'number') throw new Error('Missing recorded edge for ' + action);
  return edge[1];
}
function Arrow({ from: [x, y], to: [a, b], lit }: { from: Point; to: Point; lit: boolean }) {
  const angle = (Math.atan2(b - y, a - x) * 180) / Math.PI;
  const className = lit ? 'lit' : 'mesh';
  return (
    <>
      <path className={className} d={`M${x} ${y}L${a} ${b}`} />
      <path className={className} transform={`translate(${a} ${b}) rotate(${angle})`} d="M-10 -5L0 0 -10 5" />
    </>
  );
}
function Search({ fixed }: Options) {
  const model = fixed ? graphs.searchFixed : graphs.search;
  const end = ['type_car', 'type_cart', 'reply_cart', 'reply_car'].reduce((id, a) => next(model, id, a), 0);
  const shown = model.states[end].shown.toLowerCase();
  return (
    <svg viewBox="0 0 304 290" role="img" aria-label={`The reply for cart arrives first. The page shows ${shown}.`}>
      {[65, 239].map((x) => (
        <g key={x}>
          <text x={x} y={22} className="axis">
            {x === 65 ? 'Typed' : 'Results'}
          </text>
          <path className="hair" d={`M${x} 40v204`} />
          {Array.from({ length: 17 }, (_, i) => 44 + i * 12).map((y) => (
            <path key={y} className="wire" d={`M${x - 3} ${y}h6`} />
          ))}
        </g>
      ))}
      {(
        [
          ['car', 56, 224],
          ['cart', 116, 164],
        ] as const
      ).map(([query, y, arrival]) => {
        const on = query === shown;
        return (
          <g key={query}>
            <Arrow from={[65, y]} to={[232, arrival]} lit={on} />
            <circle cx="65" cy={y} r="6" className={on ? 'filled' : 'spot'} />
            <circle cx="239" cy={arrival} r="6" className={on ? 'filled' : 'spot'} />
            <text x="30" y={y + 5} className={on ? 'gold' : ''}>
              {query}
            </text>
            <text x="274" y={arrival + 5} className={on ? 'gold' : ''}>
              {query}
            </text>
          </g>
        );
      })}
      {fixed && <path className="lit" d="M255 226L294 218" />}
      <text x="152" y="277" className="axis gold">
        Showing “{shown}”
      </text>
    </svg>
  );
}

function Stock({ fixed }: Options) {
  const { states, edges } = fixed ? graphs.atomic : graphs.stock;
  const depth = [0],
    previous: number[] = [];
  const paths = edges.map(([from, to]) => [Number(from), Number(to)] as const);
  for (const [a, b] of paths) {
    depth[b] = depth[a] + 1;
    previous[b] ??= a;
  }
  let last = states.findIndex((s) => s.failed);
  if (last < 0) last = depth.indexOf(Math.max(...depth));
  const trace: number[] = [];
  for (let i = last; i !== undefined; i = previous[i]) trace.unshift(i);
  const positions: Point[] = [];
  const span = fixed ? [0, 124, 224, 126] : [0, 92, 176, 248, 206, 84, 0];
  span.forEach((width, row) => {
    const ids = depth.flatMap((d, i) => (d === row ? [i] : []));
    ids.forEach((i, j) => {
      positions[i] = [152 - width / 2 + (width * j) / Math.max(1, ids.length - 1), 44 + row * (fixed ? 63 : 32)];
    });
  });
  const count = states[last].reserved.match(/True/g)?.length;
  return (
    <svg
      viewBox="0 0 304 290"
      role="img"
      aria-label={`Checkout paths through ${states.length} states. ${count} reservations confirmed.`}
    >
      <text x="152" y="20" className="axis">
        One in stock
      </text>
      {paths.map(([a, b]) => (
        <path key={a + '-' + b} className="mesh" d={`M${positions[a]}L${positions[b]}`} />
      ))}
      {trace.slice(1).map((id, i) => (
        <path key={id} className="lit" d={`M${positions[trace[i]]}L${positions[id]}`} />
      ))}
      {positions.map(([x, y], i) => (
        <circle key={x + '-' + y} cx={x} cy={y} r="6" className={trace.includes(i) ? 'filled' : 'spot'} />
      ))}
      <circle className="ring" cx={positions[last][0]} cy={positions[last][1]} r="12" />
      <text x="152" y="277" className="axis gold">
        {count === 2 ? 'Two confirmed' : 'One confirmed'}
      </text>
    </svg>
  );
}

function Review({ fixed }: Options) {
  const model = fixed ? graphs.latest : graphs.review;
  const first = next(model, 0, 'approve');
  const pushed = next(model, first, 'push');
  const last = fixed ? next(model, pushed, 'approve') : pushed;
  const merged = next(model, last, 'merge');
  return (
    <svg
      viewBox="0 0 304 290"
      role="img"
      aria-label={`A second commit lands after approval. Version two merges ${fixed ? 'after' : 'without'} a new review.`}
    >
      <text x="75" y="21" className="axis">
        Code
      </text>
      <text x="225" y="21" className="axis">
        Review
      </text>
      <path className="hair" d="M75 51V243 M225 99V195" />
      <path className="mesh" d="M75 51C170 51 130 99 225 99 M75 147C170 147 130 195 225 195" />
      <path className="lit" d={fixed ? 'M225 195C130 195 170 243 75 243' : 'M225 99C155 99 224 243 75 243'} />
      <circle className="spot" cx="75" cy="51" r="6" />
      <text x="40" y="56">
        v1
      </text>
      <circle className="filled" cx="225" cy="99" r="6" />
      <text x="265" y="104" className="gold">
        v{model.states[first].approved}
      </text>
      <circle className="spot" cx="75" cy="147" r="6" />
      <text x="40" y="152">
        v{model.states[pushed].revision}
      </text>
      <circle className={fixed ? 'filled' : 'spot'} cx="225" cy="195" r="6" />
      <text x="265" y="200" className={fixed ? 'gold' : ''}>
        {fixed ? 'v' + model.states[last].approved : '?'}
      </text>
      <circle className="filled" cx="75" cy="243" r="7" />
      <circle className="ring" cx="75" cy="243" r="12" />
      <text x="29" y="248">
        merge
      </text>
      <text x="152" y="277" className="axis gold">
        {model.states[merged].failed ? 'Unreviewed v2' : 'Reviewed v2'}
      </text>
    </svg>
  );
}

function Photo({ fixed }: Options) {
  const model = fixed ? graphs.remember : graphs.photos;
  const end = graphs.photos.check.trace.reduce((id, action) => next(model, id, action), 0);
  const restored = model.states[end].cloud === 'True';
  const title = restored ? 'The photo returns' : 'It stays deleted';
  return (
    <svg
      viewBox="0 0 304 290"
      role="img"
      aria-label={`The cloud copy is deleted while the phone is offline. After sync, ${title.toLowerCase()}.`}
    >
      <text x="152" y="21" className="axis">
        One photo
      </text>
      <path
        className="mesh"
        d="M113 77C93 99 37 94 37 140S93 183 113 205M191 77C211 99 267 94 267 140S211 183 191 205"
      />
      <path
        className="photo-route"
        d={restored ? 'M267 140C267 186 211 183 191 205' : 'M37 140C37 186 93 183 113 205'}
        pathLength="1"
      />
      <g className="snapshot" transform="translate(152 62)">
        <PhotoIcon />
      </g>
      <text x="97" y="131">
        cloud
      </text>
      <text x="97" y="152" className={restored ? '' : 'gold'}>
        deleted
      </text>
      <text x="207" y="131">
        phone
      </text>
      <text x="207" y="152" className={restored ? 'gold' : ''}>
        offline
      </text>
      <g className={restored ? 'snapshot' : 'snapshot kept'} transform="translate(37 140)">
        <circle r="10" />
        <path d="M-4 -4L4 4M-4 4L4 -4" />
      </g>
      <circle cx="267" cy="140" r="7" className={restored ? 'filled' : 'spot'} />
      <g className="snapshot kept" transform="translate(152 220)">
        {restored ? (
          <PhotoIcon />
        ) : (
          <>
            <rect x="-39" y="-25" width="78" height="50" strokeDasharray="4 5" />
            <path d="M-8 -8L8 8M-8 8L8 -8" />
          </>
        )}
      </g>
      <text x="152" y="277" className="axis gold">
        {title}
      </text>
    </svg>
  );
}
const studies = [
  [
    'search',
    'Live search',
    'You type “car”, then “cart”. Can the slower reply replace the newer results?',
    Search,
    'Ignore stale replies',
    'Accept every reply',
    'Only results for “cart” remain.',
    'The page shows “car” again.',
  ],
  [
    'reserve',
    'The last item',
    'Two shoppers see one left in stock. Can they both get a confirmation?',
    Stock,
    'Reserve in one step',
    'Split the stock check',
    'Only one shopper succeeds.',
    'Both get a confirmation.',
  ],
  [
    'review',
    'Code review',
    'You approve a pull request. Can a later commit slip in without review?',
    Review,
    'Require fresh approval',
    'Keep the old approval',
    'The new commit needs review.',
    'The old approval lets v2 through.',
  ],
  [
    'photos',
    'Offline photos',
    'You delete a photo. Can it come back when your phone reconnects?',
    Photo,
    'Remember deletions',
    'Copy missing photos',
    'The phone removes its copy.',
    'The phone uploads its copy.',
  ],
] as const;
function Plate({ study, numeral }: { study: (typeof studies)[number]; numeral: string }) {
  const [id, title, question, Drawing, action, undo, result, original] = study;
  const [choice, setChoice] = useState<boolean | null>(null);
  const filename = id + (choice ? '-fixed' : '') + '.tal';
  return (
    <figure id={id}>
      <div className="engraving">
        <Drawing key={filename} fixed={!!choice} />
      </div>
      <figcaption>
        <div>
          <em>{numeral}.</em> {title}
        </div>
        <p>{question}</p>
        <button type="button" onClick={() => setChoice(!choice)}>
          {choice ? undo : action}
        </button>
        <a className="model-source" href={'/models/' + filename}>
          {filename}
        </a>
        <output aria-live="polite">{choice === null ? '' : choice ? result : original}</output>
      </figcaption>
    </figure>
  );
}
export function Plates() {
  return (
    <section className="plates" id="studies" aria-label="Four systems checked with Talia">
      {studies.map((study, i) => (
        <Plate key={study[0]} study={study} numeral={['i', 'ii', 'iii', 'iv'][i]} />
      ))}
    </section>
  );
}
