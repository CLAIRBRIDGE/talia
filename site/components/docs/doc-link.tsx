'use client';

import type { ComponentPropsWithoutRef } from 'react';

/** Plain anchor for same-page `#fragment` links. Next.js `<Link>` swallows repeated
 *  clicks when `location.hash` already matches `href`, so scrolling back to an
 *  earlier heading would do nothing without a native anchor. */
export function SamePageAnchor({ href, onClick, ...props }: ComponentPropsWithoutRef<'a'>) {
  return (
    <a
      href={href}
      onClick={(e) => {
        onClick?.(e);
        if (e.defaultPrevented || !href?.startsWith('#')) return;
        if (window.location.hash === href) {
          const target = document.getElementById(decodeURIComponent(href.slice(1)));
          if (target) {
            e.preventDefault();
            target.scrollIntoView();
          }
        }
      }}
      {...props}
    />
  );
}
