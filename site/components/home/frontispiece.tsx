'use client';
import { useEffect, useRef } from 'react';
import { preload } from 'react-dom';

const states = [
  [70, 300],
  [215, 205],
  [215, 395],
  [370, 300],
  [530, 195],
];
const routes = [
  'M88 271Q121 219 178 210',
  'M215 239V358',
  'M249 390Q313 382 349 330',
  'M392 274Q434 222 494 205',
  'M88 329Q121 381 178 390',
  'M249 210Q313 218 349 270',
  'M352 271C330 200 410 200 389 269',
  'M8 222Q14 262 43 273',
];
const labels = [
  [119, 223],
  [119, 387],
  [197, 305],
  [313, 222],
  [313, 387],
  [427, 237],
  [367, 211],
];
// Each pass through the graph takes a different branch from S0.
const targets = [1, 2, 3, 4, 2, 3, 3, 0];
const walk = [2, 6, 3, 7, 0, 5, 3, 7, 4, 2, 3, 7, 0, 1];

export function Frontispiece() {
  preload('/home-page/talia-engraved.webp', { as: 'image', crossOrigin: 'anonymous', fetchPriority: 'high' });
  const ref = useRef<HTMLButtonElement>(null);
  useEffect(() => {
    const cover = ref.current;
    if (!cover) return;
    const hubs = cover.querySelectorAll('.hub');
    const edges = cover.querySelectorAll<SVGPathElement>('.thread path');
    const token = cover.querySelector<SVGCircleElement>('.pulse');
    if (!token) return;
    const reduced = matchMedia('(prefers-reduced-motion: reduce)');
    let step = 0,
      visible = false,
      timer = 0,
      frame = 0;
    const schedule = () => {
      clearTimeout(timer);
      if (visible && !document.hidden && !reduced.matches && !cover.matches(':focus') && !frame)
        timer = window.setTimeout(advance, 1100);
    };
    const advance = () => {
      if (frame) return;
      clearTimeout(timer);
      const index = walk[step];
      step = (step + 1) % walk.length;
      const edge = edges[index];
      const length = edge.getTotalLength();
      const from = performance.now();
      const tick = (now: number) => {
        const t = Math.max(0, (now - from) / 450);
        if (t >= 1 || reduced.matches) {
          frame = 0;
          hubs.forEach((hub, i) => {
            hub.classList.toggle('active', i === targets[index]);
          });
          token.setAttribute('visibility', 'hidden');
          schedule();
          return;
        }
        const p = edge.getPointAtLength(length * t);
        token.setAttribute('cx', String(p.x));
        token.setAttribute('cy', String(p.y));
        token.setAttribute('visibility', 'visible');
        frame = requestAnimationFrame(tick);
      };
      tick(from);
    };
    const observer = new IntersectionObserver(([entry]) => {
      visible = entry.isIntersecting;
      schedule();
    });
    observer.observe(cover);
    document.addEventListener('visibilitychange', schedule);
    reduced.addEventListener('change', schedule);
    cover.addEventListener('focus', schedule);
    cover.addEventListener('blur', schedule);
    cover.addEventListener('click', advance);
    return () => {
      clearTimeout(timer);
      cancelAnimationFrame(frame);
      observer.disconnect();
      document.removeEventListener('visibilitychange', schedule);
      reduced.removeEventListener('change', schedule);
      cover.removeEventListener('focus', schedule);
      cover.removeEventListener('blur', schedule);
      cover.removeEventListener('click', advance);
    };
  }, []);
  return (
    <button
      ref={ref}
      type="button"
      className="frontispiece"
      aria-label="Step through the state diagram. Focus to pause autoplay."
    >
      <svg viewBox="0 90 600 420" aria-hidden="true" fill="none" stroke="currentColor">
        <defs>
          <marker id="s-arrow" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="9" markerHeight="9" orient="auto">
            <path d="M1 1 9 5 1 9" />
          </marker>
        </defs>
        <g opacity=".36">
          <path d="M20 300H760" />
          <circle cx="370" cy="300" r="96" />
        </g>
        <g className="dial">
          <circle cx="370" cy="300" r="190" />
          {Array.from({ length: 36 }, (_, i) => i * 10).map((angle) => (
            <path key={angle} transform={`rotate(${angle} 370 300)`} d={`M560 300h-${angle % 30 ? 6 : 12}`} />
          ))}
        </g>
        <g className="thread" markerEnd="url(#s-arrow)">
          {routes.map((d) => (
            <path key={d} d={d} />
          ))}
        </g>
        <circle cx="8" cy="222" r="3" fill="currentColor" />
        {states.map(([x, y], i) => (
          <g key={x + '-' + y} className={i === 2 ? 'hub active' : 'hub'}>
            <circle cx={x} cy={y} r="34" />
            {i === 3 && <circle className="inside" cx={x} cy={y} r="28" />}
            <text className="letter" x={x} y={y + 5} textAnchor="middle">
              S{i}
            </text>
          </g>
        ))}
        <g className="letter">
          {labels.map(([x, y], i) => (
            <text key={x + '-' + y} x={x} y={y} textAnchor="middle">
              {'abcdefg'[i]}
            </text>
          ))}
        </g>
        <circle className="pulse" r="5" fill="currentColor" visibility="hidden" />
      </svg>
      <span aria-hidden className="p-hero-mark pointer-events-none absolute" />
    </button>
  );
}
