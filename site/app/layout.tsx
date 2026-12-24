import type { Metadata } from 'next';
import { JetBrains_Mono, Schibsted_Grotesk, Source_Serif_4 } from 'next/font/google';
import { CodeColorsPanel } from '@/components/dev/code-colors-panel';
import { Provider } from '@/components/provider';
import './global.css';
import { SITE_URL } from '@/lib/shared';

// Headlines in the serif, reading and UI in the sans, anything a machine wrote or reads in the mono.
// Italic for the handwritten note in the model view and the maker's line of the footer; font-synthesis is off, so it
// must load.
const serif = Source_Serif_4({
  subsets: ['latin'],
  weight: ['400', '600'],
  style: ['normal', 'italic'],
  variable: '--font-talia-serif',
});
const sans = Schibsted_Grotesk({
  preload: false,
  subsets: ['latin'],
  weight: ['400', '500', '600'],
  style: ['normal', 'italic'],
  variable: '--font-talia-sans',
});
// JetBrains Mono: its ligatures are on by default and cover every Talia operator, |-> && || .. included (Paper Mono
// was tried and dropped for lacking those).
const mono = JetBrains_Mono({
  preload: false,
  subsets: ['latin'],
  style: ['normal', 'italic'],
  variable: '--font-talia-mono',
});

export const metadata: Metadata = {
  metadataBase: new URL(SITE_URL),
  title: { default: 'Talia: a human-friendly, type-safe language for modeling systems', template: '%s | Talia' },
  description:
    'A statically typed specification language and Rust model checker for concurrent and distributed systems.',
  icons: { icon: { url: '/brand/favicon.svg', type: 'image/svg+xml' } },
};

export default function Layout({ children }: LayoutProps<'/'>) {
  return (
    <html lang="en" className={`dark t-drawing ${serif.variable} ${sans.variable} ${mono.variable}`}>
      <body className="flex min-h-screen flex-col font-sans">
        <Provider>{children}</Provider>
        {/* Dev-only code colour panel, kept for future tuning. Never in production builds. */}
        {process.env.NODE_ENV === 'development' && <CodeColorsPanel />}
      </body>
    </html>
  );
}
