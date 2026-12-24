'use client';

import { Copy } from 'lucide-react';
import { Fragment, type ReactNode, useEffect, useRef, useState } from 'react';
import { tokens } from '@/components/demo/parts';
import { tokenizeOutputLine } from '../../../serve-ui/src/output-lines';
import { activeOpen, reading } from './atlas-data.json';
import DATA from './commands-data.json';
import { ReadingLink as Link } from './reading-link';

// On HTTP or when the clipboard permission is denied, select the displayed
// command, leaving it selected for manual copying if the legacy API also fails.
async function copyCommand(command: string, button: HTMLButtonElement) {
  if (navigator.clipboard?.writeText) {
    try {
      await navigator.clipboard.writeText(command);
      return true;
    } catch {}
  }
  const selection = window.getSelection();
  const text = button.parentElement?.querySelector('code > span:last-child');
  if (!selection || !text) return false;
  const range = document.createRange();
  range.selectNodeContents(text);
  selection.removeAllRanges();
  selection.addRange(range);
  try {
    if (document.execCommand('copy')) {
      selection.removeAllRanges();
      return true;
    }
  } catch {}
  return false;
}

export function CopyButton({ command, label, className = '' }: { command: string; label: string; className?: string }) {
  const [feedback, setFeedback] = useState('');
  const timer = useRef<ReturnType<typeof setTimeout> | undefined>(undefined);
  useEffect(() => () => clearTimeout(timer.current), []);
  return (
    <>
      <button
        type="button"
        className={`t-icon-btn grid size-11 shrink-0 place-items-center rounded-lg text-(--muted) ${className}`}
        aria-label={`Copy ${label}`}
        onClick={async (event) => {
          const copied = await copyCommand(command, event.currentTarget);
          clearTimeout(timer.current);
          setFeedback(copied ? 'Copied' : 'Selected for copying');
          timer.current = setTimeout(() => setFeedback(''), 1800);
        }}
      >
        <Copy aria-hidden size={16} />
      </button>
      <span className="copy-status" aria-live="polite">
        {feedback}
      </span>
    </>
  );
}

function Prompt({ command }: { command: string }) {
  return (
    <div className="invocation">
      <code>
        <span aria-hidden="true">$ </span>
        <span>
          {/* Options wrap as a unit with their argument. Preserve spaces for copy by hand. */}
          {command.split(/ (?=--)/).map((part, i) => (
            <Fragment key={part}>
              {i > 0 && ' '}
              <span>{part}</span>
            </Fragment>
          ))}
        </span>
      </code>
      <CopyButton command={command} label={`${command.split(' ').slice(0, 2).join(' ')} command`} />
    </div>
  );
}

function Example({
  tools,
  numeral,
  title,
  reverse,
  children,
  output,
}: {
  tools: string[];
  numeral: string;
  title: string;
  reverse?: boolean;
  children: ReactNode;
  output: ReactNode;
}) {
  return (
    <section className={reverse ? 'command-example reverse' : 'command-example'}>
      <div className="command-text">
        <h3>
          <i>{numeral}.</i> {title}
        </h3>
        {children}
        <div className="command-links">
          {tools.map((tool) => (
            <Link
              key={tool}
              href={`/docs/reference/cli#${tool === 'fmt' ? 'format' : tool}`}
              className="t-mono inline-flex min-h-8 items-center text-[13.5px] font-semibold underline decoration-(--rule-strong) underline-offset-4 pointer-coarse:min-h-11"
            >
              talia {tool}
            </Link>
          ))}
        </div>
      </div>
      <section className="command-output t-corner-frame" data-tool={tools[0]} aria-label={`talia ${tools[0]} output`}>
        {output}
      </section>
    </section>
  );
}

// The bounded recording and the stop-at-first command share the witness.
// Keep just the verdict and trace, excluding the recording's search totals.
const verdict = DATA.check.lines.findIndex((line) => line.includes('both_established is reachable'));
const steps = DATA.check.lines.slice(verdict + 1, -1);

function HandshakeTrace() {
  const [expanded, setExpanded] = useState(false);
  return (
    <>
      <Prompt command="talia check handshake.tal --property both_established --stop-at-first --deterministic --exact" />
      <div id="check-steps" className={expanded ? 'command-trace expanded' : 'command-trace'}>
        <div className="reachable">{DATA.check.lines[verdict].split('handshake.tal')[0].trimEnd()}</div>
        {steps.map((line, i) => (
          // biome-ignore lint/suspicious/noArrayIndexKey: lines in a fixed recording
          <div key={i} className={/^\s*\d+ /.test(line) ? undefined : 'change'}>
            {tokenizeOutputLine(line).map(({ kind, text }, index) => {
              const style = kind === 'bold' ? 'font-semibold text-(--ink)' : kind === 'dim' ? 'text-(--muted)' : '';
              return style ? (
                // biome-ignore lint/suspicious/noArrayIndexKey: spans in a fixed line
                <span key={index} className={style}>
                  {text}
                </span>
              ) : (
                text
              );
            })}
          </div>
        ))}
      </div>
      <button type="button" aria-controls="check-steps" aria-expanded={expanded} onClick={() => setExpanded(!expanded)}>
        {expanded ? 'Hide state changes' : 'Show state changes'}
      </button>
    </>
  );
}

function AgentCheck() {
  const response = JSON.parse(DATA.mcp.response.join('\n'));
  return (
    <>
      <div className="text-(--muted)">tools/call parameters</div>
      <div className="whitespace-pre">{DATA.mcp.request.join('\n')}</div>
      <div className="mt-3 text-(--muted)">Response · first job (excerpt)</div>
      <div className="whitespace-pre text-(--ink-2)">{JSON.stringify(response.jobs[0], null, 2)}</div>
    </>
  );
}

export function CommandExamples() {
  return (
    <>
      <section id="handshake-run" aria-labelledby="section-commands">
        <header className="command-heading">
          <h2 id="section-commands">The command line</h2>
          <Link href="/docs/reference/cli">All commands and flags</Link>
        </header>
        <Example tools={['check']} numeral="i" title="Reproduce the handshake" output={<HandshakeTrace />}>
          <p>
            Download{' '}
            <a href="/models/handshake.tal" download>
              handshake.tal
            </a>{' '}
            and run the check in the same directory.
          </p>
          <p>
            The checker stops as soon as both peers reach <code>Established</code>. The five steps match{' '}
            <a href="#tcp">Figure 1</a>.
          </p>
        </Example>
      </section>
      <Example
        tools={['view', 'serve']}
        numeral="ii"
        title="Inspect an action"
        reverse
        output={
          <>
            <Prompt command="talia view tcp.tal" />
            <pre>{activeOpen.replace(/^ {2}/gm, '')}</pre>
          </>
        }
      >
        <p>
          Run <code>talia view</code> on{' '}
          <a href="/models/tcp.tal" download>
            tcp.tal
          </a>{' '}
          to see what each action reads and writes. Here’s the entry for <code>active_open</code>.
        </p>
        <p>
          For the interactive diagram, run <code>talia serve tcp.tal</code>.
        </p>
      </Example>
      <Example tools={['mcp']} numeral="iii" title="Check with an agent" output={<AgentCheck />}>
        <p>
          A coding agent can run the same check through <code>talia mcp handshake.tal</code>.
        </p>
        <p>
          The agent sets a five-second limit. The checker finds the path, so <code>matched</code> is true. The run still
          fails because the search stops early.
        </p>
        <p>
          <Link href="/docs/learn/set-up-your-agent">Set up your agent</Link>
        </p>
      </Example>
    </>
  );
}

function LspSpecimen() {
  const { lines, first, diagnostic, hover } = DATA.lsp;
  return lines.map((line, i) => {
    const n = first + i;
    return (
      <div key={n}>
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
  });
}

function CompileSpecimen() {
  const c = DATA.compile;
  return (
    <>
      <Prompt command={c.command} />
      <div className="text-(--ink-2)">{c.said}</div>
      <div className="mt-3 text-(--muted)">comp/{c.cfgName}</div>
      <div className="whitespace-pre">{c.cfg.join('\n')}</div>
      <details>
        <summary>Generated TLA+ excerpt</summary>
        <div className="mt-3 text-(--muted)">comp/tcp.tla (line {c.tlaFirst})</div>
        <div className="whitespace-pre">{c.tla.join('\n')}</div>
      </details>
    </>
  );
}

function InitSpecimen() {
  const d = DATA.init;
  return (
    <>
      <Prompt command={d.command} />
      <div className="text-(--ink-2)">{d.said}</div>
      <div className="mt-3 text-(--muted)">proj/talia.toml</div>
      <div className="whitespace-pre">{d.toml.join('\n')}</div>
      <div className="mt-3 text-(--muted)">proj/model.tal</div>
      <div className="whitespace-pre">
        {d.model.map((l, i) => (
          // biome-ignore lint/suspicious/noArrayIndexKey: lines in a fixed recording
          <div key={i}>{l === '' ? ' ' : tokens(l)}</div>
        ))}
      </div>
    </>
  );
}

function Reading() {
  return (
    <section id="reading">
      <nav aria-labelledby="guide-heading">
        <h2 id="guide-heading">Practical guides</h2>
        <ol>
          <li>
            <Link href="/docs/learn/tutorial">Write your first model</Link>
          </li>
          <li>
            <Link href="/docs/learn/read-a-counterexample">Read a counterexample</Link>
          </li>
          <li>
            <Link href="/docs/learn/check-in-ci-and-with-agents">Run checks in CI</Link>
          </li>
        </ol>
      </nav>
      <nav aria-labelledby="ports-heading">
        <div className="reading-title">
          <h2 id="ports-heading">TLA+ ports</h2>
          <a href="https://github.com/CLAIRBRIDGE/talia/tree/main/examples/public/ports">All 88 ports ↗</a>
        </div>
        {reading.map(({ slug, title, lines }) => (
          <a key={slug} className="model-entry" href={`/models/${slug}.tal`}>
            <span>{title}</span>
            <small>{lines} lines</small>
          </a>
        ))}
      </nav>
      <p>
        <Link href="/docs/development/changelog">Talia is in beta.</Link> The language and command line may change
        before 1.0.
      </p>
    </section>
  );
}

export function DevelopmentTools() {
  const { changed, hover } = DATA.lsp;
  return (
    <>
      <Example tools={['lsp']} numeral="iv" title="Catch a type error" reverse output={<LspSpecimen />}>
        <p>
          Change <code>{changed.from}</code> to <code>{changed.to}</code> on line {changed.line} of <code>tcp.tal</code>
          {'. '}
          The language server flags the assignment in your editor.
        </p>
        <p>
          Hover over <code>{hover.word}</code> on line {hover.line} to see its type.
        </p>
      </Example>
      <Example tools={['compile']} numeral="v" title="Export to TLA+" output={<CompileSpecimen />}>
        <p>
          Compile{' '}
          <a href="/models/tcp.tal" download>
            tcp.tal
          </a>{' '}
          into a TLA+ module and a TLC configuration for each check.
        </p>
        <p>
          This excerpt shows the settings for the <code>inv</code> invariant in the <code>aptcp</code> scenario.
        </p>
      </Example>
      <Example tools={['init', 'fmt']} numeral="vi" title="Start a project" reverse output={<InitSpecimen />}>
        <p>
          Create a directory with a project file and a starter model. Edit <code>model.tal</code>, then run{' '}
          <code>talia check model.tal</code> inside the new directory.
        </p>
        <p>
          Use <code>talia fmt --write model.tal</code> to format it.
        </p>
      </Example>
      <Reading />
    </>
  );
}
