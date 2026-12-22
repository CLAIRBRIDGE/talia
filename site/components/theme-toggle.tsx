'use client';

import { Moon, Sun } from 'lucide-react';
import { useTheme } from 'next-themes';

// Light/dark switch for the site nav. The theme comes from next-themes (via components/provider.tsx): dark until
// the visitor picks one. Both icons are rendered and CSS shows the right one (.t-theme-* in
// global.css), so the server and client markup match before the theme is known.
export function ThemeToggle() {
  const { resolvedTheme, setTheme } = useTheme();
  return (
    <button
      type="button"
      aria-label="Switch between light and dark theme"
      onClick={() => setTheme(resolvedTheme === 'dark' ? 'light' : 'dark')}
      className="t-icon-btn grid size-11 place-items-center rounded-lg text-(--ink-2)"
    >
      <Moon aria-hidden className="t-theme-light size-[18px]" strokeWidth={1.75} />
      <Sun aria-hidden className="t-theme-dark size-[18px]" strokeWidth={1.75} />
    </button>
  );
}
