'use client';

import { type MouseEvent, type ReactNode, useLayoutEffect, useRef } from 'react';
import './reading-transition.css';

// The two layouts share Next's client router. Keep only the geometry of the
// departing page. The link still owns navigation, history and scroll restoration.
let departure: { mark?: DOMRect; path: string; top: number; width: number } | undefined;

function rememberPage(event: MouseEvent<HTMLElement>) {
  if (event.button || event.metaKey || event.ctrlKey || event.altKey || event.shiftKey) return;
  const link = event.target instanceof Element ? event.target.closest('a') : null;
  if (!link || link.target || link.origin !== location.origin || !link.pathname.startsWith('/docs/')) return;
  const cover = event.currentTarget.querySelector('.cover')?.getBoundingClientRect();
  if (!cover) return;
  const mark = event.currentTarget.querySelector('.p-hero-mark')?.getBoundingClientRect();
  departure = {
    path: link.pathname,
    mark: mark && mark.top >= 0 && mark.bottom <= innerHeight ? mark : undefined,
    top: Math.max(0, cover.top),
    width: cover.width,
  };
}

export function Report({ children }: { children: ReactNode }) {
  return (
    <main id="main" onClickCapture={rememberPage}>
      {children}
    </main>
  );
}

// Only the first entrance from the report plays. The docs layout persists
// across chapters, so ordinary reading and direct visits are unaffected.
export function ReadingTransition() {
  const overlay = useRef<HTMLDivElement>(null);
  useLayoutEffect(() => {
    const from = departure;
    const layer = overlay.current;
    if (!from || from.path !== location.pathname || !layer) return;
    const area = layer.parentElement;
    const mark = area?.querySelector<HTMLElement>('.moving-mark');
    const paper = layer.querySelector<HTMLElement>('.opening-paper');
    if (!mark || !area || !paper) return;
    const target = Array.from(area.querySelectorAll<SVGSVGElement>('header a[href="/"] > svg')).find(
      (svg) => svg.getBoundingClientRect().width,
    );
    const to = target?.getBoundingClientRect();
    const small = matchMedia('(max-width: 800px)').matches;
    const reduced = matchMedia('(prefers-reduced-motion: reduce)').matches;
    const duration = small ? 320 : 420;
    const animations: Animation[] = [];
    const ease = 'cubic-bezier(0.32,0.72,0,1)';
    const fade = (el: Element, delay: number, ms: number) => {
      animations.push(
        el.animate([{ opacity: 0 }, { opacity: 1 }], { duration: ms, delay, fill: 'backwards', easing: 'ease-out' }),
      );
    };
    if (reduced) fade(area, 0, 140);
    else {
      const side = Math.max(0, (document.documentElement.clientWidth - from.width) / 2);
      if (!small)
        animations.push(
          paper.animate([{ clipPath: `inset(${from.top}px ${side}px 0)` }, { clipPath: 'inset(0px 0px 0px)' }], {
            duration,
            easing: ease,
          }),
        );
      animations.push(
        layer.animate([{ opacity: 1 }, { opacity: 0 }], {
          duration: 180,
          delay: small ? 55 : 110,
          fill: 'backwards',
          easing: 'ease-out',
        }),
      );
      if (from.mark && target && to) {
        const start = from.mark;
        const transform = (r: DOMRect) => `translate3d(${r.x}px,${r.y}px,0) scale(${r.width / start.width})`;
        mark.style.width = start.width + 'px';
        animations.push(
          mark.animate([{ transform: transform(start) }, { transform: transform(to) }], { duration, easing: ease }),
        );
        animations.push(
          mark.animate([{ opacity: 1 }, { opacity: 0 }], { duration: 110, delay: duration - 110, fill: 'backwards' }),
        );
        fade(target, duration - 110, 110);
      }
      for (const rail of area.querySelectorAll('#nd-toc, #nd-sidebar, header.t-grain, #nd-subnav'))
        fade(rail, small ? 120 : 190, small ? 180 : 220);
    }
    const frame = requestAnimationFrame(() => {
      if (departure === from) departure = undefined;
    });
    return () => {
      cancelAnimationFrame(frame);
      for (const anim of animations) anim.cancel();
    };
  }, []);
  return (
    <>
      <div ref={overlay} className="opening-desk" aria-hidden="true">
        <div className="opening-paper" />
      </div>
      <div className="moving-mark" aria-hidden="true" />
    </>
  );
}
