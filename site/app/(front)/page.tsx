import { readFileSync } from 'node:fs';
import path from 'node:path';
import type { Metadata } from 'next';
import { HomePaper } from '@/components/home/paper';
import { handshakeChart } from '@/lib/home-handshake';
import type { Machine } from '@/lib/model-view';
import { recorded, recordOf } from '@/lib/recorded';

const title = 'Talia 0.7';

export const metadata: Metadata = {
  title: { absolute: title },
  description:
    'A statically typed specification language and Rust model checker for concurrent and distributed systems.',
  alternates: { canonical: '/' },
  openGraph: {
    type: 'website',
    url: '/',
    title,
    description:
      'A statically typed specification language and Rust model checker for concurrent and distributed systems.',
    images: [
      {
        url: '/home-page/talia.gif',
        width: 1440,
        height: 756,
        type: 'image/gif',
        alt: 'TALIA — A human-friendly, type-safe language for modeling systems, with an animated state diagram.',
      },
    ],
  },
  twitter: {
    card: 'summary_large_image',
    title,
    description:
      'A statically typed specification language and Rust model checker for concurrent and distributed systems.',
    images: ['/home-page/talia.gif'],
  },
};

/** The machine with only the action names on its arrows: no guard and no effect lines. */
const namesOnly = (m: Machine): Machine => ({
  ...m,
  edges: m.edges.map((e) => ({ ...e, actions: e.actions.map((a) => ({ ...a, guard: [], effects: [] })) })),
});

// The home page has its own bar and footer at its own width (components/home/paper.tsx), so it is outside the (home)
// layout.
export default function HomePage() {
  const source = readFileSync(path.join(process.cwd(), 'lib/docs-models/tcp.tal'), 'utf8');
  const tcp = recordOf(recorded('docs-tcp'), source, 'lib/docs-models/tcp.tal');
  return (
    <HomePaper
      tcp={{ machine: namesOnly(tcp.view.machines[0]), actions: tcp.view.actions, layouts: tcp.layouts, source }}
      run={handshakeChart(source)}
    />
  );
}
