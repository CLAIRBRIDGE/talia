'use client';

import { type ReactNode, useState } from 'react';

export function TicketCompareClient({ joined, split }: { joined: ReactNode; split: ReactNode }) {
  const [separate, setSeparate] = useState(false);
  return (
    <div className="t-ticket-compare not-prose my-7 overflow-hidden rounded-xl border border-(--rule) bg-(--surface) text-sm text-(--ink)">
      <div className="flex flex-wrap items-center justify-between gap-x-4 gap-y-2 border-b border-(--rule) p-4">
        <div>
          <div className="font-mono text-xs text-(--ink-2)">one_sale</div>
          <strong className="text-base">One ticket, at most one buyer.</strong>
        </div>
        <button
          type="button"
          role="switch"
          aria-checked={separate}
          onClick={() => setSeparate(!separate)}
          className="flex min-h-11 cursor-pointer items-center gap-3 rounded-lg border border-(--rule) bg-(--sunk) px-3 font-medium hover:border-(--ink-2) focus-visible:outline-2 focus-visible:outline-offset-2"
        >
          Split check and buy
          <span
            aria-hidden="true"
            className={`flex h-5 w-9 items-center rounded-full p-1 ${separate ? 'justify-end bg-(--ink)' : 'bg-(--muted)'}`}
          >
            <span className="size-3 rounded-full bg-(--paper)" />
          </span>
        </button>
      </div>
      <div aria-live="polite" aria-atomic="true">
        <div className={separate ? 'hidden' : ''}>{joined}</div>
        <div className={separate ? '' : 'hidden'}>{split}</div>
      </div>
    </div>
  );
}
