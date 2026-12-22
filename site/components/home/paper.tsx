'use client';

import Link from 'next/link';
import { type ReactNode, useRef } from 'react';
import { InstallCommand, tokens } from '@/components/demo/parts';
import { SiteFooter } from '@/components/site-footer';
import { TaliaName } from '@/components/talia-name';
import { Commands, type Tool } from './commands';
import { WideFigure } from './figure';
import { SequenceChart } from './sequence';
import { TopBar } from './top-bar';
import './home.css';
import type { HandshakeChart } from '@/lib/home-handshake';
import { GOAL } from '@/lib/home-handshake-goal';
import type { ActionCard, Machine } from '@/lib/model-view';

/* The home page, set as the first page of a paper: title, opening paragraph, the docs as a reading list, two figures
   and one listing of the TCP model, and the commands. Every line is text or a link. */

/** The TCP model of the page. `machine`: its state machine with only the action names on the arrows; `layouts`: the
    recorded layouts of its diagram; `source`: the text of the model. */
export type Diagram = { machine: Machine; actions: ActionCard[]; layouts: Record<string, string>; source: string };

const TOOLS: Tool[] = [
  {
    id: 'check',
    cmds: [{ label: 'talia check', href: '/docs/reference/cli#check' }],
    does: 'Check the selected properties in one run and get the shortest trace for each invariant violation. Add --json for machine-readable output.',
  },
  {
    id: 'lsp',
    cmds: [{ label: 'talia lsp', href: '/docs/reference/cli#lsp' }],
    does: 'See compiler diagnostics, hover types, and go-to-definition in any LSP editor.',
  },
  {
    id: 'mcp',
    cmds: [{ label: 'talia mcp', href: '/docs/reference/cli#mcp' }],
    does: 'Let coding agents inspect models and run checks over the Model Context Protocol.',
  },
  {
    id: 'view',
    cmds: [
      { label: 'talia view', href: '/docs/reference/cli#view' },
      { label: 'talia serve', href: '/docs/reference/cli#serve' },
    ],
    // docs/reference/cli.md, View and Serve: `view` draws the state machines; `view --graph` gives the state graph as
    // text or JSON, not as a drawing; the workbench draws the reachable states after a check.
    does: 'Use talia view for state machines or talia view --graph to list reachable states. Start the local workbench with talia serve.',
  },
  {
    id: 'compile',
    cmds: [{ label: 'talia compile', href: '/docs/reference/cli#compile' }],
    does: 'Compile the model to a plain TLA+ module with a TLC configuration for each check.',
  },
  {
    id: 'init',
    cmds: [
      { label: 'talia init', href: '/docs/reference/cli#init' },
      { label: 'talia fmt', href: '/docs/reference/cli#format' },
    ],
    does: 'Start a project with talia init and format its files with talia fmt. Add locked Git dependencies with talia add.',
  },
];

const READ_NEXT = [
  { label: 'The tutorial', note: 'can a paid order wait forever?', href: '/docs/learn/tutorial' },
  { label: 'Why Talia', note: 'what a model is for', href: '/docs/learn/why-talia' },
  { label: 'Set up your agent', note: 'skills and MCP for coding agents', href: '/docs/learn/set-up-your-agent' },
  { label: 'Migrate to Talia', note: 'moving from TLA+ or Quint', href: '/docs/learn/migrate' },
  { label: 'The command line', note: 'every command and flag', href: '/docs/reference/cli' },
  { label: 'The language', note: 'types, actions and properties', href: '/docs/reference/language' },
];

/** The parts of tcp.tal in the listing, by their first and last line: the states, one action, the action `user`. */
const LISTING = [
  [9, 21],
  [89, 98],
  [158, 173],
] as const;

/** `run`: the chart of the recorded witness of the goal (lib/home-handshake.ts). */
export function HomePaper({ tcp, run }: { tcp: Diagram; run: HandshakeChart }) {
  const inspectOpen = useRef<(() => void) | null>(null);
  const openReference = (
    <button type="button" className="p-ref t-mono text-[0.86em]" onClick={() => inspectOpen.current?.()}>
      active_open
    </button>
  );
  const lines = tcp.source.replace(/\n$/, '').split('\n');

  return (
    <>
      <a
        href="#main"
        className="sr-only focus:not-sr-only focus:fixed focus:top-3 focus:left-3 focus:z-50 focus:rounded-md focus:bg-(--ink) focus:px-3 focus:py-2 focus:text-[14px] focus:text-(--on-ink)"
      >
        Skip to content
      </a>
      <div className="p-paper mx-auto w-full max-w-[1520px] overflow-x-clip px-4 pb-32 sm:px-10">
        <TopBar />
        <main id="main">
          <header className="p-title relative isolate grid grid-cols-[minmax(0,1fr)] items-center gap-x-14 gap-y-8 pt-10 sm:pt-20 lg:grid-cols-[minmax(0,46rem)_minmax(0,1fr)]">
            <div
              aria-hidden
              className="p-hero-mark pointer-events-none absolute top-2 -left-1 -z-10 sm:top-6 sm:-left-2"
            />
            <div className="relative z-10 font-serif">
              <h1 className="t-balance text-[32px] leading-[1.15] font-semibold tracking-[-0.01em] sm:text-[42px]">
                A human‑friendly, type‑safe language for modeling systems
              </h1>
              <p className="mt-7 max-w-[46rem] text-[16.5px] leading-[1.6]">
                <TaliaName /> brings formal methods into everyday engineering and system design, catering to caring
                practitioners and agents alike. Specifications in <TaliaName /> are designed to be simple to read,
                understand, and verify by anyone without much prior training.
              </p>
              <p className="mt-4 max-w-[46rem] text-[16.5px] leading-[1.6]">
                <TaliaName /> is in beta. The language and command line may change before 1.0.{' '}
                <Link
                  href="/docs/development/changelog"
                  className="block w-fit underline decoration-(--rule-strong) underline-offset-4"
                >
                  See what’s in <TaliaName /> 0.7
                </Link>
              </p>
            </div>
            <div className="p-next relative lg:justify-self-end">
              <nav aria-label="Read next">
                {/* A note by hand: which of the six to open first. */}
                <p
                  aria-hidden
                  className="p-annotation pointer-events-none absolute -top-9 left-[9.5rem] flex items-start gap-1 font-serif leading-none whitespace-nowrap italic max-lg:hidden"
                >
                  <svg aria-hidden="true" width="40" height="38" viewBox="0 0 40 38" fill="none" className="mt-2">
                    <path
                      d="M36 5 C 22 3, 10 10, 7 30 M7 30 L3 20 M7 30 L16 24"
                      stroke="currentColor"
                      strokeWidth="1.5"
                      strokeLinecap="round"
                      strokeLinejoin="round"
                    />
                  </svg>
                  <span className="-rotate-2">new here? begin with this one</span>
                </p>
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
              {/* Under the list, for the reader who wants the binary or agent skills first. */}
              <InstallCommand className="mt-8 font-sans" />
              {/* docs/reference/install.md: "macOS ARM64, Linux x86-64, or Linux ARM64". */}
              <p
                className="mt-2.5 font-sans text-[13px] leading-[1.45] text-(--muted)"
                style={{ textAlign: 'left', hyphens: 'manual' }}
              >
                For macOS on Apple silicon and Linux on x86-64 or ARM64.{' '}
                <Link
                  href="/docs/reference/install"
                  className="inline-flex items-center underline decoration-(--rule-strong) underline-offset-4 pointer-coarse:min-h-11"
                >
                  Other ways to install
                </Link>
              </p>
              <InstallCommand
                className="mt-4 font-sans"
                text="npx skills add CLAIRBRIDGE/talia"
                label="agent skills install command"
              />
              <p
                className="mt-2.5 font-sans text-[13px] leading-[1.45] text-(--muted)"
                style={{ textAlign: 'left', hyphens: 'manual' }}
              >
                Choose the modeling and audit skills for your coding agent.{' '}
                <Link
                  href="/docs/learn/set-up-your-agent"
                  className="inline-flex items-center underline decoration-(--rule-strong) underline-offset-4 pointer-coarse:min-h-11"
                >
                  Set up your agent
                </Link>
              </p>
            </div>
          </header>

          <figure className="mt-10">
            <WideFigure
              machine={tcp.machine}
              actions={tcp.actions}
              layouts={tcp.layouts}
              source={tcp.source}
              readFrom="Closed"
              inspectOpen={inspectOpen}
            />
            <Caption label="Figure 1">
              TCP connection states drawn by <code className="t-mono text-[0.92em]">talia.wasm</code> from{' '}
              <code className="t-mono text-[0.92em]">tcp.tal</code>.
            </Caption>
          </figure>

          <div className="mt-16 font-serif text-[16.5px] leading-[1.6]">
            <section aria-labelledby="section-model">
              <h2 id="section-model" className="sr-only">
                TCP connection states
              </h2>
              <p className="max-w-[46rem]">
                In Figure 1, {openReference} moves a connection from Closed to SynSent. Listing 1 shows three excerpts
                from the {lines.length}-line <TaliaName /> model: the connection states, {openReference}, and{' '}
                <code className="t-mono text-[0.86em]">user</code>, which picks two peers and chooses whether to open,
                close, or send.
              </p>
              <figure className="mt-7">
                <div className="t-mono grid gap-x-10 gap-y-8 text-[13.5px] leading-[1.7] xl:grid-cols-3">
                  {LISTING.map(([from, to]) => (
                    <pre
                      key={from}
                      // biome-ignore lint/a11y/noNoninteractiveTabindex: keyboard-scrollable source excerpt
                      tabIndex={0}
                      className="overflow-x-auto outline-none focus-visible:outline-2 focus-visible:outline-(--focus)"
                    >
                      {lines.slice(from - 1, to).map((line, i) => (
                        <div
                          // biome-ignore lint/suspicious/noArrayIndexKey: immutable source line numbers
                          key={from + i}
                          className="grid grid-cols-[3ch_1fr] gap-x-[2ch]"
                          data-open-line={(from === 89 && i === 0) || undefined}
                        >
                          <span aria-hidden className="t-num text-right text-(--muted) select-none">
                            {from + i}
                          </span>
                          <span>{line === '' ? ' ' : tokens(line)}</span>
                        </div>
                      ))}
                    </pre>
                  ))}
                </div>
                <Caption label="Listing 1">
                  <code className="t-mono text-[0.92em]">tcp.tal</code>, lines{' '}
                  {LISTING.map(([from, to], i) => `${i === LISTING.length - 1 ? 'and ' : ''}${from}–${to}`).join(', ')}.
                </Caption>
              </figure>
            </section>

            <section aria-labelledby="section-handshake" className="mt-16">
              <h2 id="section-handshake" className="sr-only">
                A three-way handshake
              </h2>
              <div className="grid grid-cols-[minmax(0,1fr)] items-center gap-x-14 gap-y-6 xl:grid-cols-[minmax(0,42rem)_minmax(0,1fr)]">
                <p>
                  Can both peers reach Established? The <code className="t-mono text-[0.86em]">both_established</code>{' '}
                  <code className="t-mono text-[0.86em]">reach</code> goal asks <TaliaName /> to find such a run. The
                  shortest witness takes {run.labels.length - 1} model steps and exchanges three messages: Syn, SynAck,
                  and Ack.
                </p>
                {/* The goal, in the frame that the docs give a code block. */}
                <pre
                  // biome-ignore lint/a11y/noNoninteractiveTabindex: keyboard-scrollable code block
                  tabIndex={0}
                  className="t-corner-frame t-mono max-w-full min-w-0 overflow-x-auto px-5 py-4 text-[13.5px] leading-[1.7] outline-none focus-visible:outline-2 focus-visible:outline-(--focus) xl:justify-self-end"
                >
                  {GOAL.map((line) => (
                    <div key={line}>{tokens(line)}</div>
                  ))}
                </pre>
              </div>
              <figure className="mt-7">
                <SequenceChart chart={run} />
                <div className="p-annotation p-pair font-serif italic">
                  <span className="sr-only">At step four, </span>
                  <span>
                    <i>A</i> “As far as I’m concerned, we’re done.”
                  </span>
                  <span>
                    <i>B</i> “Nobody’s told me yet.”
                  </span>
                </div>
                <Caption label="Figure 2">
                  The witness trace <code className="t-mono text-[0.92em]">talia check</code> returns for{' '}
                  <code className="t-mono text-[0.92em]">both_established</code>. Read from left to right: boxes show
                  each peer&rsquo;s state and arrows show messages sent between peers.
                </Caption>
              </figure>
            </section>

            <section aria-labelledby="section-commands" className="mt-16">
              <h2 id="section-commands" className="sr-only">
                Command examples
              </h2>
              <Commands tools={TOOLS} />
            </section>
          </div>
        </main>
      </div>
      <SiteFooter width="max-w-[1520px] px-4 sm:px-10" />
    </>
  );
}

function Caption({ label, children }: { label: string; children: ReactNode }) {
  return (
    <figcaption className="t-pretty mt-2 font-sans text-[13px] leading-[1.45] text-(--muted)">
      <span className="font-semibold text-(--ink-2)">{label}.</span> {children}
    </figcaption>
  );
}
