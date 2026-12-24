'use client';

import Link from 'next/link';
import { type ComponentProps, useState } from 'react';

// Eight chapters are visible on the cover. Warm just the one the reader approaches.
export function ReadingLink(props: Pick<ComponentProps<typeof Link>, 'href' | 'children' | 'className' | 'title'>) {
  const [interested, setInterested] = useState(false);
  const prepare = () => setInterested(true);
  return (
    <Link
      {...props}
      prefetch={interested ? null : false}
      onPointerEnter={prepare}
      onFocus={prepare}
      onTouchStart={prepare}
    />
  );
}
