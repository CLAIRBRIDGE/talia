import { useEffect, useLayoutEffect, useRef } from 'react';
import { useShallow } from 'zustand/react/shallow';
import { onCameraMove, restoreCamera } from '../camera';
import { type Anchor, popoverFields, select, useApp } from '../store';
import { SelectionDetails } from './Details';

const GAP = 8;

/** Beside the thing that was clicked: to its right, else its left, else under it. It stays over the canvas. */
export function placePopover(box: HTMLElement, at: Anchor): void {
  const area = document.getElementById('canvas')?.getBoundingClientRect();
  const min = (area?.left ?? 0) + GAP;
  const max = (area?.right ?? innerWidth) - GAP - box.offsetWidth;
  let left = at.right + GAP;
  let top = at.top;
  let origin = 'left top';
  if (left > max) {
    left = at.left - GAP - box.offsetWidth;
    origin = 'right top';
  }
  if (left < min) {
    left = Math.max(min, Math.min(max, at.left));
    top = at.bottom + GAP;
    origin = 'left top';
    if (top + box.offsetHeight > innerHeight - GAP) top = at.top - GAP - box.offsetHeight;
  }
  box.style.left = `${left}px`;
  box.style.top = `${Math.max(GAP, Math.min(innerHeight - GAP - box.offsetHeight, top))}px`;
  box.style.transformOrigin = origin;
}

export function Popover() {
  const box = useRef<HTMLDivElement>(null);
  const selection = useApp((s) => s.selection);
  const anchor = useApp((s) => s.anchor);
  // While open, the popover renders again whenever its content can change size, so that it is placed again.
  useApp(useShallow(popoverFields));
  const open = Boolean(selection && anchor);

  useLayoutEffect(() => {
    if (box.current && anchor) placePopover(box.current, anchor);
  });

  useEffect(() => {
    if (!open) {
      restoreCamera();
      return;
    }
    const close = () => select(null);
    // React adds this while the click that opened the popover is still on its way up, so that click is ignored.
    const opened = performance.now();
    const onClick = (event: MouseEvent) => {
      if (event.timeStamp <= opened) return;
      if (
        !(event.target as Element).closest?.(
          '.popover, [data-sel], #actions, .overview, #checks, .machines-note',
        )
      )
        close();
    };
    // Scrolling the page or the rail moves what it points at. The step list scrolls by itself during a walk.
    const onScroll = (event: Event) => {
      const target = event.target as Element | Document;
      if (target === document || (target as Element).closest?.('.rail')) close();
    };
    const keyboard = document.documentElement.dataset.input === 'key';
    const before = document.activeElement as HTMLElement | null;
    if (keyboard) box.current?.focus();
    const stopCamera = onCameraMove(close);
    document.addEventListener('click', onClick);
    window.addEventListener('scroll', onScroll, true);
    window.addEventListener('resize', close);
    return () => {
      stopCamera();
      document.removeEventListener('click', onClick);
      window.removeEventListener('scroll', onScroll, true);
      window.removeEventListener('resize', close);
      if (keyboard && document.activeElement === document.body) before?.focus({ preventScroll: true });
    };
  }, [open]);

  if (!open) return null;
  return (
    <div className="popover" id="popover" role="dialog" aria-label="Details" tabIndex={-1} ref={box}>
      <SelectionDetails />
    </div>
  );
}
