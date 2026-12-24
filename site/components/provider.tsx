'use client';
import type { SharedProps } from 'fumadocs-ui/components/dialog/search';
import { RootProvider } from 'fumadocs-ui/provider/next';
import { lazy, type ReactNode, useState } from 'react';

const Search = lazy(() => import('@/components/search'));

// Fumadocs mounts its dialog even when closed. Load the search client on first use.
function SearchDialog(props: SharedProps) {
  const [mounted, setMounted] = useState(false);
  if (props.open && !mounted) setMounted(true);
  return mounted ? <Search {...props} /> : null;
}

export function Provider({ children }: { children: ReactNode }) {
  return (
    <RootProvider search={{ SearchDialog }} theme={{ enabled: false, hotKey: false }}>
      {children}
    </RootProvider>
  );
}
