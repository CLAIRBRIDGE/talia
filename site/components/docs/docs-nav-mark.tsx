'use client';

import { usePathname } from 'next/navigation';
import { useEffect, useRef } from 'react';

/** Sets html[data-docs-nav] once the reader moves to another docs page in the browser, so the sidebar's current-page
    mark animates on navigation but not on the first page load (app/global.css, Drawing look). */
export function DocsNavMark() {
  const pathname = usePathname();
  const first = useRef(pathname);
  useEffect(() => {
    if (pathname !== first.current) document.documentElement.dataset.docsNav = '';
  }, [pathname]);
  return null;
}
