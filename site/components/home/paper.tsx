import { PhotoCheck, PhotoModel } from './photo-study';
import { Plates } from './plates';
import { TcpStudy } from './tcp';
import { Workbench } from './workbench';
import '../../../serve-ui/src/styles/canvas.css';
import '../../../serve-ui/src/styles/sequence.css';
import type { ReactNode } from 'react';
import { Report } from '@/components/reading-transition';
import { MakerMark, SiteFooter } from '@/components/site-footer';
import { TaliaName } from '@/components/talia-name';
import { Wordmark } from '@/components/wordmark';
import { INSTALL } from '@/lib/demo/model';
import type { ActionCard, Machine } from '@/lib/model-view';
import { CommandExamples, CopyButton, DevelopmentTools } from './commands';
import { Frontispiece } from './frontispiece';
import { ReadingLink as Link } from './reading-link';
import { TopBar } from './top-bar';
import './home.css';
import './atlas.css';

export type Diagram = { machine: Machine; actions: ActionCard[]; layouts: Record<string, string>; source: string };
const READ_NEXT = [
  { label: 'The tutorial', note: 'can a paid order wait forever?', href: '/docs/learn/tutorial' },
  { label: 'Why Talia', note: 'what a model is for', href: '/docs/learn/why-talia' },
  { label: 'Set up your agent', note: 'skills and MCP for coding agents', href: '/docs/learn/set-up-your-agent' },
  { label: 'Migrate to Talia', note: 'moving from TLA+ or Quint', href: '/docs/learn/migrate' },
  { label: 'The command line', note: 'every command and flag', href: '/docs/reference/cli' },
  { label: 'The language', note: 'types, actions and properties', href: '/docs/reference/language' },
];

function Install({ text, label }: { text: string; label: string }) {
  return (
    <div className="mt-4 font-sans flex min-h-11 items-center gap-1 rounded-lg border border-(--rule-strong) pl-3">
      <code className="t-mono min-w-0 flex-1 py-2 leading-[1.45]">
        <span className="text-(--muted) select-none">$ </span>
        <span>{text}</span>
      </code>
      <CopyButton command={text} label={label} />
    </div>
  );
}

function Cover() {
  return (
    <>
      <TopBar />
      <header className="p-title relative isolate">
        <Frontispiece />
        <div className="relative z-10 font-serif">
          <h1>A human‑friendly, type‑safe language for modeling systems</h1>
          <p className="max-w-[46rem]">
            <TaliaName /> is a language for modeling systems of any kind, whether distributed protocols, concurrent
            apps, CI pipelines or business logic. It verifies your design, visualizes its behavior, and makes complex
            systems understandable to humans.
          </p>
        </div>
      </header>
      <div className="p-next">
        <div id="install" className="install-lines">
          <Install text={INSTALL} label="install command" />
          <p className="font-sans text-[13px] leading-[1.45] text-(--muted) text-left! [hyphens:manual]!">
            macOS (Apple silicon) and Linux.{' '}
            <Link
              href="/docs/reference/install"
              className="inline-flex items-center underline decoration-(--rule-strong) underline-offset-4 pointer-coarse:min-h-11"
            >
              Install guide
            </Link>
          </p>
          <Install text="npx skills add CLAIRBRIDGE/talia" label="agent skills install command" />
          <p className="font-sans text-[13px] leading-[1.45] text-(--muted) text-left! [hyphens:manual]!">
            Modeling and audit skills.{' '}
            <Link
              href="/docs/learn/set-up-your-agent"
              className="inline-flex items-center underline decoration-(--rule-strong) underline-offset-4 pointer-coarse:min-h-11"
            >
              Agent setup
            </Link>
          </p>
        </div>
        <nav aria-label="Read next">
          <ol className="font-sans text-[15px] leading-[1.5]">
            {READ_NEXT.map((r, i) => (
              <li key={r.href}>
                <Link
                  href={r.href}
                  className="grid grid-cols-[2.4em_1fr] py-1 pointer-coarse:min-h-11 pointer-coarse:items-center"
                >
                  <span className="p-next-n t-mono t-num text-[13px] text-(--muted)">[{i + 1}]</span>
                  <span>
                    <span className="p-next-name font-medium">{r.label}</span>
                    <span className="text-(--ink-2)">
                      , {r.note}
                      {/[?.!]$/.test(r.note) ? '' : '.'}
                    </span>
                  </span>
                </Link>
              </li>
            ))}
          </ol>
        </nav>
      </div>
    </>
  );
}

function Sheet({ page, title, children }: { page: number; title?: string; children: ReactNode }) {
  return (
    <article className={page === 1 ? 'sheet cover' : 'sheet'} id={'leaf-' + page}>
      {title && (
        <div className="running">
          <Wordmark />
          <span>{title}</span>
        </div>
      )}
      {children}
      <div className="folio">
        <MakerMark />
        <a href={'#leaf-' + page}>{page}</a>
      </div>
    </article>
  );
}

export function HomePaper({ tcp }: { tcp: Diagram }) {
  return (
    <>
      <a
        href="#main"
        className="sr-only focus:not-sr-only focus:fixed focus:top-3 focus:left-3 focus:z-50 focus:bg-(--ink) focus:px-3 focus:py-2 focus:text-(--on-ink)"
      >
        Skip to content
      </a>
      <div className="p-paper mx-auto w-full pb-32">
        <Report>
          <Sheet page={1}>
            <Cover />
            <Plates />
          </Sheet>
          <Sheet page={2} title="A photo library">
            <PhotoModel />
          </Sheet>
          <Sheet page={3} title="Checking the model">
            <PhotoCheck />
          </Sheet>
          <Sheet page={4} title="The Workbench">
            <Workbench />
          </Sheet>
          <Sheet page={5} title="A TCP connection">
            <TcpStudy tcp={tcp} />
          </Sheet>
          <Sheet page={6} title="TCP examples">
            <CommandExamples />
          </Sheet>
          <Sheet page={7} title="Development tools">
            <DevelopmentTools />
          </Sheet>
        </Report>
      </div>
      <SiteFooter width="max-w-[1520px] px-4 sm:px-10" />
    </>
  );
}
