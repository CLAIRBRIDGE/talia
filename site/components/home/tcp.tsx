'use client';

import { useRef } from 'react';
import { tokens } from '@/components/demo/parts';
import { TaliaName } from '@/components/talia-name';
import { GOAL } from '@/lib/home-handshake-goal';
import { WideFigure } from './figure';
import type { Diagram } from './paper';
import { Handshake } from './photo-graph';

function Excerpt({ lines, from, to }: { lines: string[]; from: number; to: number }) {
  return (
    <pre
      // biome-ignore lint/a11y/noNoninteractiveTabindex: keyboard-scrollable source excerpt
      tabIndex={0}
      className="t-mono overflow-x-auto outline-none focus-visible:outline-2 focus-visible:outline-(--focus)"
    >
      {lines.slice(from - 1, to).map((line, i) => (
        <div
          // biome-ignore lint/suspicious/noArrayIndexKey: immutable source line numbers
          key={from + i}
          className="grid grid-cols-[3ch_1fr] gap-x-[2ch]"
          data-open-line={from + i === 89 || undefined}
        >
          <span aria-hidden className="t-num text-right text-(--muted) select-none">
            {from + i}
          </span>
          <span>{line === '' ? ' ' : tokens(line)}</span>
        </div>
      ))}
    </pre>
  );
}

export function TcpStudy({ tcp }: { tcp: Diagram }) {
  const inspectOpen = useRef<() => void>(null);
  const lines = tcp.source.split('\n');
  const states = <Excerpt lines={lines} from={9} to={21} />;
  return (
    <div className="font-serif tcp-study" id="tcp">
      <div className="essay tcp-intro">
        <h2>When is a TCP connection open?</h2>
      </div>
      <section aria-labelledby="section-handshake">
        <h2 className="sr-only" id="section-handshake">
          A three-way handshake
        </h2>
        <div className="grid items-center">
          <p>
            One peer can think the connection is open while the other is still waiting. Use <code>reach</code> to ask
            Talia for a path where both peers are in <code>Established</code>.
          </p>
          <pre
            // biome-ignore lint/a11y/noNoninteractiveTabindex: keyboard-scrollable code block
            tabIndex={0}
            className="t-corner-frame t-mono max-w-full min-w-0 overflow-x-auto px-5 py-4 leading-[1.7] outline-none focus-visible:outline-2 focus-visible:outline-(--focus)"
          >
            {GOAL.map((line) => (
              <div key={line}>{tokens(line)}</div>
            ))}
          </pre>
        </div>
        <figure>
          <div className="tcp-sequence">
            <Handshake />
          </div>
          <div className="p-annotation p-pair font-serif italic">
            <span className="sr-only">At step four, </span>
            <span>
              <i>A</i> “I sent the final Ack.”
            </span>
            <span>
              <i>B</i> “I haven’t received it yet.”
            </span>
          </div>
          <figcaption className="t-pretty mt-2 font-sans text-[13px] leading-[1.45] text-(--muted)">
            <strong>Figure 1.</strong> <TaliaName /> drew this sequence diagram automatically from the{' '}
            <a href="#handshake-run">five-step trace</a> it found in the TCP model. A reaches Established at step 4. B
            follows when the final Ack arrives at step 5.
          </figcaption>
        </figure>
      </section>
      <div className="first-action">
        <h3>Where the first message comes from</h3>
        <p>
          At step 1, peer A runs{' '}
          <button type="button" className="p-ref t-mono text-[0.86em]" onClick={() => inspectOpen.current?.()}>
            active_open
          </button>
          . It sends Syn to peer B and moves from Closed to SynSent.
        </p>
      </div>
      <figure>
        <WideFigure {...tcp} readFrom="Closed" inspectOpen={inspectOpen} />
      </figure>
      <section aria-labelledby="section-model">
        <h2 id="section-model" className="sr-only">
          TCP connection states
        </h2>
        <div>
          <figure>
            <div className="t-mono">
              <Excerpt lines={lines} from={89} to={98} />
            </div>
            <figcaption className="t-pretty mt-2 font-sans text-[13px] leading-[1.45] text-(--muted)">
              <strong>Listing 1.</strong> The <code>active_open</code> action in <code>tcp.tal</code>, lines 89–98.
            </figcaption>
          </figure>
          <details className="more-sources">
            <summary>
              Show <span className="max-[820px]:inline hidden">the connection states and </span>the <code>user</code>{' '}
              action
            </summary>
            <div className="min-[821px]:hidden">{states}</div>
            <Excerpt lines={lines} from={158} to={173} />
          </details>
        </div>
        {states}
      </section>
    </div>
  );
}
