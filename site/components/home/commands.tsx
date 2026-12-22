'use client';

import Link from 'next/link';
import type { ReactNode } from 'react';
import { tokens } from '@/components/demo/parts';
import { type OutputKind, tokenizeOutputLines } from '../../../serve-ui/src/output-lines';
import DATA from './commands-data.json';

/* The commands of the home page: one row for each, with the command and what it does at the left and a specimen of
   its output on the TCP model at the right. The text specimens are a record (commands-data.json, made and compared by
   scripts/record-home-commands.ts); the picture of the workbench is a capture. PROVENANCE.md beside this file says how
   each is made and what is cut. */

export type Tool = { id: string; cmds: { label: string; href: string }[]; does: ReactNode };

function Item({ t }: { t: Tool }) {
  return (
    <>
      <div className="flex flex-wrap items-baseline gap-x-2">
        {t.cmds.map((c, i) => (
          <span key={c.href} className="inline-flex items-baseline gap-x-2">
            {i > 0 && <span className="text-(--muted)">·</span>}
            <Link
              href={c.href}
              className="t-mono inline-flex min-h-8 items-center text-[13.5px] font-semibold underline decoration-(--rule-strong) underline-offset-4 pointer-coarse:min-h-11"
            >
              {c.label}
            </Link>
          </span>
        ))}
      </div>
      <p className="mt-2 text-[14.5px] leading-[1.5] text-(--ink-2)" style={{ textAlign: 'left', hyphens: 'manual' }}>
        {t.does}
      </p>
    </>
  );
}

const Frame = ({ children, className = '', label }: { children: ReactNode; className?: string; label: string }) => (
  // biome-ignore lint/a11y/useSemanticElements: scrollable code specimen container, not a page section
  <div
    role="region"
    // biome-ignore lint/a11y/noNoninteractiveTabindex: keyboard-scrollable code specimen on narrow viewports
    tabIndex={0}
    aria-label={label}
    className={`t-corner-frame t-mono overflow-x-auto px-5 py-4 text-[13px] leading-[1.65] outline-none focus-visible:outline-2 focus-visible:outline-(--focus) ${className}`}
  >
    {children}
  </div>
);
const Prompt = ({ children }: { children: string }) => (
  <div className="whitespace-pre">
    <span className="text-(--muted) select-none">$ </span>
    {children}
  </div>
);
const Plain = ({ lines, className = '' }: { lines: string[]; className?: string }) => (
  <div className={`whitespace-pre ${className}`}>
    {lines.map((l, i) => (
      // biome-ignore lint/suspicious/noArrayIndexKey: the lines of a fixed capture
      <div key={i}>{l === '' ? ' ' : l}</div>
    ))}
  </div>
);
const Note = ({ children }: { children: ReactNode }) => (
  <p
    className="mt-3 font-sans text-[13px] leading-[1.45] text-(--muted)"
    style={{ textAlign: 'left', hyphens: 'manual' }}
  >
    {children}
  </p>
);

function outputSpanClass(kind: OutputKind): string | undefined {
  switch (kind) {
    case 'ok':
      return 'text-(--holds)';
    case 'bad':
      return 'text-(--violation)';
    case 'bad-bold':
      return 'font-semibold text-(--violation)';
    case 'info':
      return 'text-(--mark-ink)';
    case 'bold':
      return 'font-semibold text-(--ink)';
    case 'dim':
      return 'text-(--muted)';
    default:
      return undefined;
  }
}

const CHECK_ROWS = tokenizeOutputLines(DATA.check.lines.join('\n'));

function CheckSpecimen() {
  return (
    <>
      <Frame label="talia check output">
        <Prompt>{DATA.check.command}</Prompt>
        <div className="mt-2 whitespace-pre text-(--ink-2)">
          {CHECK_ROWS.map((spans, rowIdx) => (
            // biome-ignore lint/suspicious/noArrayIndexKey: the lines of a fixed capture
            <div key={rowIdx}>
              {spans.length === 0
                ? ' '
                : spans.map((span, spanIdx) => {
                    const cls = outputSpanClass(span.kind);
                    return cls ? (
                      // biome-ignore lint/suspicious/noArrayIndexKey: spans within a fixed capture line
                      <span key={spanIdx} className={cls}>
                        {span.text}
                      </span>
                    ) : (
                      span.text
                    );
                  })}
            </div>
          ))}
        </div>
      </Frame>
      <Note>
        <code className="t-mono">handshake.tal</code> adds the handshake goal and its spec at the start of{' '}
        <code className="t-mono">tcp.tal</code>. Talia found the witness before reaching the 100,000-state limit. The
        excerpt shows only that spec.
      </Note>
    </>
  );
}

function LspSpecimen() {
  const { lines, first, changed, diagnostic, hover } = DATA.lsp;
  const last = first + lines.length - 1;
  return (
    <>
      <Frame label="talia lsp diagnostic and hover output">
        {lines.map((line, i) => {
          const n = first + i;
          return (
            // biome-ignore lint/suspicious/noArrayIndexKey: the lines of a fixed capture
            <div key={i}>
              <div className="grid grid-cols-[3ch_1fr] gap-x-[2ch] whitespace-pre">
                <span aria-hidden className="text-right text-(--muted) select-none">
                  {n}
                </span>
                <span>{tokens(line)}</span>
              </div>
              {n === hover.line && (
                <div className="ml-[5ch] whitespace-pre text-(--muted)">
                  {' '.repeat(line.indexOf(hover.word))}↑ hover: {hover.text}
                </div>
              )}
              {n === diagnostic.line && (
                <div className="ml-[5ch] whitespace-pre text-(--violation)">
                  {' '.repeat(diagnostic.column - 1)}↑ {diagnostic.message}
                </div>
              )}
            </div>
          );
        })}
      </Frame>
      <Note>
        Lines {first}–{last} of <code className="t-mono">tcp.tal</code>. Replacing{' '}
        <code className="t-mono">{changed.from}</code> with <code className="t-mono">{changed.to}</code> on line{' '}
        {changed.line} produces the type error; the annotation on line {hover.line} shows the hover type of{' '}
        <code className="t-mono">{hover.word}</code> in the original file.
      </Note>
    </>
  );
}

function McpSpecimen() {
  const req = JSON.parse(DATA.mcp.request.join('\n')) as { arguments: { timeout_seconds: number } };
  const res = JSON.parse(DATA.mcp.response.join('\n')) as {
    jobs: { matched: boolean; reason: string; actual: string }[];
  };
  const job = res.jobs[0];
  return (
    <>
      <Frame label="talia mcp request and response">
        <div className="text-(--muted)">tools/call parameters</div>
        <Plain lines={DATA.mcp.request} />
        <div className="mt-3 text-(--muted)">response (abbreviated)</div>
        <Plain lines={DATA.mcp.response} className="text-(--ink-2)" />
      </Frame>
      <Note>
        Talia found the expected {job.actual.toLowerCase()} within {req.arguments.timeout_seconds} seconds, so{' '}
        <code className="t-mono">matched</code> is <code className="t-mono">{String(job.matched)}</code>. Because the
        search hit <code className="t-mono">{JSON.stringify(job.reason)}</code> before finishing, the run still fails.
        This excerpt from <code className="t-mono">talia mcp handshake.tal</code> omits state counts and the trace,
        which can vary between timed runs.
      </Note>
    </>
  );
}

function ViewSpecimen() {
  return (
    <>
      {/* biome-ignore lint/performance/noImgElement: a capture in public/, shown at its own size */}
      <img
        src="/home-page/workbench.png"
        alt="TCP checks and actions appear beside the connection state diagram in the light workbench theme"
        className="t-theme-light block w-full border border-(--rule)"
        width={1280}
        height={800}
      />
      {/* biome-ignore lint/performance/noImgElement: a capture in public/, shown at its own size */}
      <img
        src="/home-page/workbench-dark.png"
        alt="TCP checks and actions appear beside the connection state diagram in the dark workbench theme"
        className="t-theme-dark block w-full border border-(--rule)"
        width={1280}
        height={800}
      />
      <Note>
        Run <code className="t-mono">talia serve tcp.tal</code> to open this local workbench.
      </Note>
    </>
  );
}

function CompileSpecimen() {
  const c = DATA.compile;
  return (
    <>
      <Frame label="talia compile output">
        <Prompt>{c.command}</Prompt>
        <div className="text-(--ink-2)">{c.said}</div>
        <div className="mt-3 text-(--muted)">comp/tcp.tla (line {c.tlaFirst})</div>
        <Plain lines={c.tla} />
        <div className="mt-3 text-(--muted)">comp/{c.cfgName}</div>
        <Plain lines={c.cfg} />
      </Frame>
      <Note>
        Generated files in <code className="t-mono">comp/</code> ({c.files.length} total): {c.files.join(', ')}.
      </Note>
    </>
  );
}

function InitSpecimen() {
  const d = DATA.init;
  return (
    <>
      <Frame label="talia init output">
        <Prompt>{d.command}</Prompt>
        <div className="text-(--ink-2)">{d.said}</div>
        <div className="mt-3 text-(--muted)">proj/talia.toml</div>
        <Plain lines={d.toml} />
        <div className="mt-3 text-(--muted)">proj/model.tal</div>
        <div className="whitespace-pre">
          {d.model.map((l, i) => (
            // biome-ignore lint/suspicious/noArrayIndexKey: the lines of a fixed capture
            <div key={i}>{l === '' ? ' ' : tokens(l)}</div>
          ))}
        </div>
      </Frame>
      <Note>
        <code className="t-mono">talia init</code> creates <code className="t-mono">talia.toml</code> and a starter
        model. Running <code className="t-mono">talia add</code> later writes <code className="t-mono">talia.lock</code>{' '}
        for Git dependencies.
      </Note>
    </>
  );
}

const SPECIMEN: Record<string, () => ReactNode> = {
  check: CheckSpecimen,
  lsp: LspSpecimen,
  mcp: McpSpecimen,
  view: ViewSpecimen,
  compile: CompileSpecimen,
  init: InitSpecimen,
};

/** One row for each command, down the page: the command and what it does at the left, its output at the right. */
export function Commands({ tools }: { tools: Tool[] }) {
  return (
    <ul className="grid gap-y-16 font-sans">
      {tools.map((t) => {
        const Shown = SPECIMEN[t.id];
        return (
          <li
            key={t.id}
            className="grid grid-cols-[minmax(0,1fr)] items-start gap-x-14 gap-y-5 lg:grid-cols-[minmax(0,34fr)_minmax(0,66fr)]"
          >
            {/* The text stays in view while a long specimen passes. */}
            <div className="lg:sticky lg:top-8">
              <Item t={t} />
            </div>
            <div>
              <Shown />
            </div>
          </li>
        );
      })}
    </ul>
  );
}
