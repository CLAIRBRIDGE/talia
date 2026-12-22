/* Standalone lightweight store for active sheet readouts (State graph & Refinement) mirrored on phones.
   Kept completely outside Canvas state so hovering, focusing, or pinning an arrow, state, label, or group
   NEVER re-renders Canvas or triggers a layout/camera refit. */

import { useEffect, useState } from 'react';

const entries = new Map<string, string>();
const listeners = new Set<() => void>();

function notify(): void {
  for (const fn of listeners) fn();
}

export function setSheetReadout(source: string, text: string | null): void {
  if (text == null) {
    if (!entries.has(source)) return;
    entries.delete(source);
    notify();
    return;
  }
  if (entries.get(source) === text) return;
  entries.set(source, text);
  notify();
}

export function useSheetReadout(source: string, text: string | null): void {
  useEffect(() => {
    setSheetReadout(source, text);
    return () => setSheetReadout(source, null);
  }, [source, text]);
}

export function useActiveSheetReadout(): string | null {
  const [text, setText] = useState<string | null>(() => entries.values().next().value ?? null);
  useEffect(() => {
    const sync = () => {
      const next = entries.values().next().value ?? null;
      setText((prev) => (prev === next ? prev : next));
    };
    sync();
    listeners.add(sync);
    return () => {
      listeners.delete(sync);
    };
  }, []);
  return text;
}
