'use client';

import { Check, Copy } from 'lucide-react';
import { useEffect, useRef, useState } from 'react';

const cache = new Map<string, string>();

async function fetchMarkdown(url: string): Promise<string> {
  const cached = cache.get(url);
  if (cached !== undefined) return cached;
  const res = await fetch(url);
  if (!res.ok) throw new Error(`Failed to fetch ${url}: ${res.status}`);
  const content = await res.text();
  cache.set(url, content);
  return content;
}

function copyFallback(text: string): boolean {
  const area = document.createElement('textarea');
  area.value = text;
  area.setAttribute('readonly', '');
  area.style.position = 'fixed';
  area.style.opacity = '0';
  document.body.appendChild(area);
  area.select();
  let ok = false;
  try {
    ok = document.execCommand('copy');
  } finally {
    document.body.removeChild(area);
  }
  return ok;
}

export function MarkdownCopyButton({ markdownUrl }: { markdownUrl: string }) {
  const [loading, setLoading] = useState(false);
  const [copied, setCopied] = useState(false);
  const timer = useRef<ReturnType<typeof setTimeout> | null>(null);

  useEffect(
    () => () => {
      if (timer.current) clearTimeout(timer.current);
    },
    [],
  );

  const prefetch = () => {
    if (!cache.has(markdownUrl)) {
      void fetchMarkdown(markdownUrl).catch(() => {});
    }
  };

  const onClick = async () => {
    // Synchronous fallback path for non-secure HTTP origins (e.g. Tailscale/LAN preview) so
    // document.execCommand('copy') runs inside the click's user gesture when prefetched.
    if (typeof navigator === 'undefined' || !navigator.clipboard) {
      const cached = cache.get(markdownUrl);
      if (cached !== undefined) {
        if (copyFallback(cached)) {
          setCopied(true);
          if (timer.current) clearTimeout(timer.current);
          timer.current = setTimeout(() => setCopied(false), 1500);
        }
        return;
      }
    }

    setLoading(true);
    try {
      if (typeof navigator !== 'undefined' && navigator.clipboard) {
        const cached = cache.get(markdownUrl);
        if (cached !== undefined) {
          await navigator.clipboard.writeText(cached);
        } else if (typeof ClipboardItem !== 'undefined' && 'write' in navigator.clipboard) {
          await navigator.clipboard.write([
            new ClipboardItem({
              'text/plain': fetchMarkdown(markdownUrl).then((t) => new Blob([t], { type: 'text/plain' })),
            }),
          ]);
        } else {
          await navigator.clipboard.writeText(await fetchMarkdown(markdownUrl));
        }
      } else {
        const text = await fetchMarkdown(markdownUrl);
        if (!copyFallback(text)) return;
      }
      setCopied(true);
      if (timer.current) clearTimeout(timer.current);
      timer.current = setTimeout(() => setCopied(false), 1500);
    } finally {
      setLoading(false);
    }
  };

  return (
    <button
      type="button"
      disabled={loading}
      aria-live="polite"
      onPointerEnter={prefetch}
      onFocus={prefetch}
      onClick={onClick}
      className="inline-flex cursor-pointer items-center justify-center gap-2 rounded-md border bg-fd-secondary px-2.5 py-1.5 text-xs font-medium text-fd-secondary-foreground transition-colors disabled:pointer-events-none disabled:opacity-50 [&_svg]:size-3.5 [&_svg]:text-fd-muted-foreground"
    >
      {copied ? <Check aria-hidden /> : <Copy aria-hidden />}
      {copied ? 'Copied Markdown' : 'Copy Markdown'}
    </button>
  );
}
