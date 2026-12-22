'use client';

import { useSidebar } from 'fumadocs-ui/components/sidebar/base';
import { useEffect, useRef } from 'react';

const FOCUSABLE =
  'a[href], button:not([disabled]), input:not([disabled]), select:not([disabled]), textarea:not([disabled]), [tabindex]:not([tabindex="-1"])';

function focusablesIn(root: HTMLElement): HTMLElement[] {
  return [...root.querySelectorAll<HTMLElement>(FOCUSABLE)].filter((el) => {
    if (el.hasAttribute('hidden') || el.getAttribute('aria-hidden') === 'true') return false;
    const style = getComputedStyle(el);
    return style.display !== 'none' && style.visibility !== 'hidden';
  });
}

/** Manages modal focus, background inertness, and focus restoration for the mobile docs sidebar drawer. */
export function DocsDrawerA11y() {
  const { open, setOpen, mode } = useSidebar();
  const returnFocusRef = useRef<HTMLElement | null>(null);
  const wasOpenRef = useRef(false);

  useEffect(() => {
    const activeDrawer = open && mode === 'drawer';
    if (!activeDrawer) {
      if (wasOpenRef.current) {
        wasOpenRef.current = false;
        const target = returnFocusRef.current;
        returnFocusRef.current = null;
        if (target?.isConnected) {
          const cur = document.activeElement;
          const drawer = document.getElementById('nd-sidebar-mobile');
          if (!cur || cur === document.body || drawer?.contains(cur)) {
            requestAnimationFrame(() => target.focus());
          }
        }
      }
      return;
    }

    wasOpenRef.current = true;
    const prev = document.activeElement;
    if (prev instanceof HTMLElement && prev !== document.body) {
      returnFocusRef.current = prev;
    }

    const drawer = document.getElementById('nd-sidebar-mobile');
    if (!drawer) return;

    const prevRole = drawer.getAttribute('role');
    const prevModal = drawer.getAttribute('aria-modal');
    const prevLabel = drawer.getAttribute('aria-label');
    const prevTabIndex = drawer.getAttribute('tabindex');
    drawer.setAttribute('role', 'dialog');
    drawer.setAttribute('aria-modal', 'true');
    if (!prevLabel) drawer.setAttribute('aria-label', 'Documentation navigation');
    if (!prevTabIndex) drawer.setAttribute('tabindex', '-1');

    // Mark every sibling branch outside the drawer inert so Tab / Shift+Tab cannot reach covered controls.
    const madeInert: HTMLElement[] = [];
    let current: HTMLElement | null = drawer;
    while (current && current !== document.body) {
      const parent: HTMLElement | null = current.parentElement;
      if (!parent) break;
      for (const child of [...parent.children]) {
        if (child === current || !(child instanceof HTMLElement)) continue;
        if (!child.inert) {
          child.inert = true;
          madeInert.push(child);
        }
      }
      current = parent;
    }

    let frame = 0;
    let attempts = 0;
    const focusDrawer = () => {
      if (drawer.contains(document.activeElement)) return;
      if (getComputedStyle(drawer).visibility === 'hidden' && attempts < 6) {
        attempts += 1;
        frame = requestAnimationFrame(focusDrawer);
        return;
      }
      const items = focusablesIn(drawer);
      (items[0] ?? drawer).focus({ preventScroll: true });
      if (!drawer.contains(document.activeElement) && attempts < 6) {
        attempts += 1;
        frame = requestAnimationFrame(focusDrawer);
      }
    };
    frame = requestAnimationFrame(focusDrawer);

    const onKeyDown = (e: KeyboardEvent) => {
      if (e.key === 'Escape') {
        e.preventDefault();
        setOpen(false);
        return;
      }
      if (e.key !== 'Tab') return;
      const items = focusablesIn(drawer);
      if (items.length === 0) {
        e.preventDefault();
        drawer.focus();
        return;
      }
      const first = items[0];
      const last = items[items.length - 1];
      const active = document.activeElement;
      if (e.shiftKey) {
        if (active === first || !drawer.contains(active)) {
          e.preventDefault();
          last.focus();
        }
      } else if (active === last || !drawer.contains(active)) {
        e.preventDefault();
        first.focus();
      }
    };

    document.addEventListener('keydown', onKeyDown, true);
    return () => {
      cancelAnimationFrame(frame);
      document.removeEventListener('keydown', onKeyDown, true);
      for (const el of madeInert) el.inert = false;
      if (prevRole === null) drawer.removeAttribute('role');
      else drawer.setAttribute('role', prevRole);
      if (prevModal === null) drawer.removeAttribute('aria-modal');
      else drawer.setAttribute('aria-modal', prevModal);
      if (prevLabel === null) drawer.removeAttribute('aria-label');
      else drawer.setAttribute('aria-label', prevLabel);
      if (prevTabIndex === null) drawer.removeAttribute('tabindex');
      else drawer.setAttribute('tabindex', prevTabIndex);
    };
  }, [open, setOpen, mode]);

  return null;
}
