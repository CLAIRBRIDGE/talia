'use client';

// The ruler table of contents. The page reads as a scale: a column of minor ticks on a fixed 6px pitch, the title as
// the zero mark, every heading as a longer tick (h2 longer than h3). Longer sections leave more empty pitch before the
// next heading, one step per screenful or so. The section being read gets the long amber tick and the highlighter,
// and the ticks above the reading point darken, so the column doubles as a gauge. Styles: .t-ruler and .t-gauge in
// app/global.css.
import { useTOCItems } from 'fumadocs-ui/components/toc';
import { Collapsible, CollapsibleContent, CollapsibleTrigger } from 'fumadocs-ui/components/ui/collapsible';
import { type ReactNode, type RefObject, useEffect, useLayoutEffect, useMemo, useRef, useState } from 'react';
import { withTaliaName } from '@/components/talia-name';

// A heading counts as reached once it passes this line: 30% down the window, and never above 128px, so a heading
// scrolled to by its link (112px down, Fumadocs' scroll-m-28) is always current.
const readLine = () => Math.max(128, innerHeight * 0.3);
// The ruler's pitch (keep in step with .t-ruler in app/global.css), and one extra pitch of space per this much section.
const PITCH = 6;
const PX_PER_STEP = 600;

type Item = { id: string; url: string; title: ReactNode; depth: number };

type Reading = {
  /** Index of the section being read; -1 while still above the first heading. */
  current: number;
  /** How far through the current section, 0 to 1. */
  progress: number;
  /** Extra pitches of space after the title (index 0) and after each heading (index i + 1), 0 to 5. */
  minors: number[];
};

function useItems(): Item[] {
  const toc = useTOCItems();
  return useMemo(
    () =>
      toc.flatMap((item) =>
        item.url.startsWith('#')
          ? [{ id: decodeURIComponent(item.url.slice(1)), url: item.url, title: item.title, depth: item.depth }]
          : [],
      ),
    [toc],
  );
}

function sameReading(a: Reading, b: Reading) {
  return (
    a.current === b.current &&
    Math.abs(a.progress - b.progress) < 0.01 &&
    a.minors.length === b.minors.length &&
    a.minors.every((n, i) => n === b.minors[i])
  );
}

/** Tracks the section being read from live heading positions in each animation frame, so route transitions,
    fonts, and dynamic blocks can never leave cached offsets stale. After a click in the ruler the clicked section
    stays current until the reader scrolls. */
function useReading(items: Item[]) {
  const [reading, setReading] = useState<Reading>(() => ({
    current: -1,
    progress: 0,
    minors: Array(items.length + 1).fill(1),
  }));
  const pinned = useRef<number | null>(null);
  const refresh = useRef<() => void>(() => {});

  useLayoutEffect(() => {
    pinned.current = null;
    let frame = 0;
    let settleFrame = 0;

    const update = () => {
      frame = 0;
      const root = document.documentElement;
      const y = scrollY;
      const maxScroll = Math.max(0, root.scrollHeight - innerHeight);
      const page = document.getElementById('nd-page')?.getBoundingClientRect();
      const start = page ? page.top + y : 0;
      const end = page ? page.bottom + y : root.scrollHeight;
      const tops = items.map((item) => {
        const el = document.getElementById(item.id);
        return el ? el.getBoundingClientRect().top + y : Number.POSITIVE_INFINITY;
      });
      const bounds = [start, ...tops.map((t) => (Number.isFinite(t) ? t : end)), end];
      const minors = bounds.slice(1).map((b, i) => Math.min(5, Math.max(0, Math.round((b - bounds[i]) / PX_PER_STEP))));

      // The reading line sits 30% down the window. Short closing sections never reach it before the page runs out of
      // scroll, so over the last screen of scroll the line slides down to the window's bottom edge: each heading on
      // that screen becomes current in turn, and the last one exactly at the bottom.
      const rest = readLine();
      const travel = innerHeight - rest;
      const slide = travel > 0 ? Math.min(1, Math.max(0, (y - (maxScroll - travel)) / travel)) : 0;
      const line = y + rest + slide * travel;
      let current = -1;
      for (let i = 0; i < tops.length; i++) if (tops[i] <= line) current = i;
      // At the very top nothing has been scrolled yet: the title is current, even when the first headings sit above
      // the reading line on a page with a short opening.
      if (y <= 2) current = -1;
      if (pinned.current !== null) current = pinned.current;
      const from = current === -1 ? start : tops[current];
      const to = Math.min(current + 1 < tops.length ? tops[current + 1] : end, maxScroll + innerHeight);
      const progress = to > from ? Math.min(1, Math.max(0, (line - from) / (to - from))) : 1;
      const next = { current, progress, minors };
      setReading((prev) => (sameReading(prev, next) ? prev : next));
    };

    const schedule = () => {
      if (!frame) frame = requestAnimationFrame(update);
    };
    // Any input ends a pin. Update as well: a wheel at the very top or bottom moves nothing, so no scroll event follows.
    const unpin = () => {
      if (pinned.current === null) return;
      pinned.current = null;
      schedule();
    };

    refresh.current = update;
    update();
    // Re-run after the first paint so headings settled by client-side route transitions update the tick scale.
    settleFrame = requestAnimationFrame(update);
    const observer = new ResizeObserver(schedule);
    const pageEl = document.getElementById('nd-page');
    if (pageEl) observer.observe(pageEl);
    addEventListener('scroll', schedule, { passive: true });
    addEventListener('resize', schedule);
    for (const type of ['wheel', 'touchstart', 'pointerdown', 'keydown'] as const)
      addEventListener(type, unpin, { passive: true });
    return () => {
      cancelAnimationFrame(frame);
      cancelAnimationFrame(settleFrame);
      observer.disconnect();
      removeEventListener('scroll', schedule);
      removeEventListener('resize', schedule);
      for (const type of ['wheel', 'touchstart', 'pointerdown', 'keydown'] as const) removeEventListener(type, unpin);
    };
  }, [items]);

  const pin = (index: number) => {
    pinned.current = index;
    refresh.current();
  };
  return { reading, pin };
}

function RulerList({
  title,
  items,
  reading,
  pin,
  onNavigate,
}: {
  title: string;
  items: Item[];
  reading: Reading;
  pin: (index: number) => void;
  onNavigate?: () => void;
}) {
  const { current, progress, minors } = reading;
  const list = useRef<HTMLOListElement>(null);

  // The reading point on the ruler: the current heading's tick, plus the share of the way to the next one.
  // biome-ignore lint/correctness/useExhaustiveDependencies: items/minors shift tick positions when the page changes.
  useLayoutEffect(() => {
    const ol = list.current;
    // Not laid out (the desktop ruler under 1280px, the drop-down while closed): nothing to place.
    if (!ol || ol.offsetParent === null) return;
    const marks = [...ol.querySelectorAll<HTMLElement>('.t-ruler-tick')].map(
      (tick) => ((tick.offsetParent as HTMLElement | null)?.offsetTop ?? 0) + tick.offsetTop,
    );
    const from = marks[current + 1] ?? 0;
    const to = marks[current + 2] ?? ol.offsetHeight;
    ol.style.setProperty('--read-y', `${Math.round(from + progress * (to - from))}px`);
  }, [current, progress, items, minors]);

  return (
    <ol ref={list} className="t-ruler">
      <li data-depth="1" style={{ marginBottom: (minors[0] ?? 0) * PITCH }}>
        {/* biome-ignore lint/a11y/useValidAnchor: a real link to the article; the handler only swaps the jump for a
            scroll to the very top (the sticky bars would cover the title) and keeps the URL free of a hash. */}
        <a
          href="#nd-page"
          aria-current={current === -1 ? 'location' : undefined}
          onClick={(e) => {
            e.preventDefault();
            pin(-1);
            const smooth = !matchMedia('(prefers-reduced-motion: reduce)').matches;
            scrollTo({ top: 0, behavior: smooth ? 'smooth' : 'instant' });
            history.replaceState(null, '', location.pathname + location.search);
            onNavigate?.();
          }}
        >
          <span className="t-ruler-tick" aria-hidden="true" />
          <span className="t-ruler-label">{withTaliaName(title)}</span>
        </a>
      </li>
      {items.map((item, i) => (
        <li
          key={item.url}
          data-depth={Math.min(item.depth, 3)}
          data-read={i <= current ? '' : undefined}
          style={i < items.length - 1 ? { marginBottom: (minors[i + 1] ?? 0) * PITCH } : undefined}
        >
          <a
            href={item.url}
            aria-current={i === current ? 'location' : undefined}
            onClick={() => {
              pin(i);
              onNavigate?.();
            }}
          >
            <span className="t-ruler-tick" aria-hidden="true" />
            <span className="t-ruler-label">{item.title}</span>
          </a>
        </li>
      ))}
    </ol>
  );
}

/** Keeps the current entry in view inside a scrolling list, without scrolling the page. */
function useKeepInView(container: RefObject<HTMLElement | null>, current: number) {
  // biome-ignore lint/correctness/useExhaustiveDependencies: runs again whenever the current entry changes.
  useEffect(() => {
    const box = container.current;
    const link = box?.querySelector<HTMLElement>('[aria-current="location"]');
    if (!box || !link || box.scrollHeight <= box.clientHeight) return;
    const top = link.offsetTop - box.offsetTop;
    const margin = 48;
    let target: number | null = null;
    if (top < box.scrollTop + margin) target = top - margin;
    else if (top + link.offsetHeight > box.scrollTop + box.clientHeight - margin)
      target = top + link.offsetHeight - box.clientHeight + margin;
    if (target === null) return;
    const smooth = !matchMedia('(prefers-reduced-motion: reduce)').matches;
    box.scrollTo({ top: target, behavior: smooth ? 'smooth' : 'instant' });
  }, [container, current]);
}

/** Desktop: the right-hand column, where Fumadocs puts "On this page" (hidden below 1280px, as theirs is). */
export function RulerToc({ title }: { title: string }) {
  const items = useItems();
  const { reading, pin } = useReading(items);
  const scroller = useRef<HTMLElement>(null);
  useKeepInView(scroller, reading.current);

  if (items.length === 0) return <div id="nd-toc-placeholder" className="hidden xl:layout:[--fd-toc-width:268px]" />;
  return (
    <div
      id="nd-toc"
      className="sticky top-(--fd-docs-row-1) h-[calc(var(--fd-docs-height)-var(--fd-docs-row-1))] flex flex-col [grid-area:toc] w-(--fd-toc-width) pt-12 pe-4 pb-2 xl:layout:[--fd-toc-width:268px] max-xl:hidden"
    >
      <nav
        ref={scroller}
        aria-label="On this page"
        className="relative min-h-0 overflow-y-auto overscroll-contain py-3 [scrollbar-width:none]"
      >
        <RulerList title={title} items={items} reading={reading} pin={pin} />
      </nav>
    </div>
  );
}

/** Below 1280px: a bar under the header with the ruler laid flat, and the full ruler when opened. */
export function RulerTocPopover({ title }: { title: string }) {
  const items = useItems();
  const { reading, pin } = useReading(items);
  const [open, setOpen] = useState(false);
  const root = useRef<HTMLDivElement>(null);
  const trigger = useRef<HTMLButtonElement>(null);
  const scroller = useRef<HTMLElement>(null);
  useKeepInView(scroller, open ? reading.current : -2);

  useEffect(() => {
    if (!open) return;
    const onPointer = (e: PointerEvent) => {
      if (root.current && !root.current.contains(e.target as Node)) setOpen(false);
    };
    const onKey = (e: KeyboardEvent) => {
      if (e.key !== 'Escape') return;
      setOpen(false);
      trigger.current?.focus();
    };
    const onFocusIn = (e: FocusEvent) => {
      if (root.current && e.target instanceof Node && !root.current.contains(e.target)) {
        setOpen(false);
      }
    };
    document.addEventListener('pointerdown', onPointer);
    document.addEventListener('keydown', onKey);
    document.addEventListener('focusin', onFocusIn);
    return () => {
      document.removeEventListener('pointerdown', onPointer);
      document.removeEventListener('keydown', onKey);
      document.removeEventListener('focusin', onFocusIn);
    };
  }, [open]);

  if (items.length === 0) return null;
  const { current } = reading;
  return (
    <Collapsible
      ref={root}
      open={open}
      onOpenChange={setOpen}
      onBlur={(e) => {
        if (open && !e.currentTarget.contains(e.relatedTarget as Node | null)) setOpen(false);
      }}
      className="sticky top-(--fd-docs-row-2) z-10 [grid-area:toc-popover] h-(--fd-toc-popover-height) xl:hidden max-xl:layout:[--fd-toc-popover-height:--spacing(11)]"
    >
      <header className="t-grain border-b bg-fd-background">
        <CollapsibleTrigger
          ref={trigger}
          className="flex h-11 w-full items-center gap-3 px-4 text-start text-sm md:px-6"
        >
          <span className="t-gauge" aria-hidden="true">
            <i data-depth="1" data-read="" data-current={current === -1 ? '' : undefined} />
            {items.map((item, i) => (
              <i
                key={item.url}
                data-depth={Math.min(item.depth, 3)}
                data-read={i <= current ? '' : undefined}
                data-current={i === current ? '' : undefined}
              />
            ))}
          </span>
          <span className="min-w-0 flex-1 truncate">
            <span className="sr-only">On this page: </span>
            {current === -1 ? withTaliaName(title) : items[current]?.title}
          </span>
          <svg
            viewBox="0 0 16 16"
            aria-hidden="true"
            className="size-4 shrink-0 text-fd-muted-foreground transition-transform duration-200 ease-out motion-reduce:transition-none"
            style={{ transform: open ? 'rotate(180deg)' : undefined }}
          >
            <path d="M4 6l4 4 4-4" fill="none" stroke="currentColor" strokeWidth="1.5" />
          </svg>
        </CollapsibleTrigger>
        <CollapsibleContent className="motion-reduce:transition-none">
          <nav
            ref={scroller}
            aria-label="On this page"
            className="max-h-[50vh] overflow-y-auto overscroll-contain px-4 pb-4 pt-1 md:px-6"
          >
            <RulerList title={title} items={items} reading={reading} pin={pin} onNavigate={() => setOpen(false)} />
          </nav>
        </CollapsibleContent>
      </header>
    </Collapsible>
  );
}
