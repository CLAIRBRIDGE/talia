'use client';

import { useCallback, useRef, useState } from 'react';
import { ReadingLink as Link } from './reading-link';

// Both placeholders use the coordinates of the corresponding Workbench drawing.
function Sketch({ orders }: { orders: boolean }) {
  function boxes(x: number, y: number, width: number, height: number, n = 1, gap = 0, ragged = false) {
    return Array.from({ length: n }, (_, i) => {
      const top = y + i * gap;
      return <rect key={top} x={x} y={top} width={width - (ragged ? (i * 23) % 54 : 0)} height={height} rx={6} />;
    });
  }
  return (
    <svg role="img" aria-label="Loading Workbench" viewBox={`0 0 834 ${orders ? 794 : 1528}`}>
      {orders ? (
        <>
          {boxes(25, 43, 166, 7, 10, 42, true)}
          {boxes(25, 515, 169, 7, 6, 40, true)}
          {boxes(401, 46, 99, 10)}
          {boxes(517, 154, 92, 36)}
          {boxes(528, 269, 70, 36)}
          {boxes(422, 388, 123, 37)}
          {boxes(592, 388, 101, 37)}
          <path d="M563 117V154 M563 190V269 M530 170H484V388 M591 305V374H643V388 M528 611V677H593" />
          <circle cx="528" cy="611" r="11" />
          <circle cx="528" cy="677" r="11" />
          <circle cx="593" cy="677" r="11" />
        </>
      ) : (
        <>
          {boxes(87, 61, 122, 13)}
          {boxes(109, 98, 130, 28)}
          {boxes(277, 98, 130, 28)}
          <path d="M186 354 C206 354 204 467 224 467 M322 467 Q343 467 359 407 M459 407 C481 407 476 361 496 361 M626 361 C646 361 644 427 664 427" />
          {boxes(87, 338, 99, 33, 4, 42)}
          {boxes(224, 326, 99, 33, 5, 42)}
          {boxes(359, 390, 99, 33, 2, 42)}
          {boxes(664, 410, 99, 33)}
          {boxes(496, 198, 130, 41, 9, 50)}
          {boxes(84, 729, 148, 13)}
          {boxes(92, 800, 125, 7, 9, 18.5, true)}
          {boxes(92, 1012, 125, 7, 23, 18.5, true)}
          {boxes(271, 798, 270, 46, 3, 54)}
          {boxes(278, 998, 204, 7, 15, 27, true)}
          {boxes(591, 800, 135, 7, 34, 18.5, true)}
        </>
      )}
    </svg>
  );
}

type Count = { checked: number; total: number };
function PathCount({ count }: { count: Count }) {
  if (!count.total) return <>No paths match this selection.</>;
  return (
    <>
      <code>linux_checked</code> runs on {count.checked.toLocaleString('en-US')} of{' '}
      {count.total.toLocaleString('en-US')} {count.total === 1 ? 'path.' : 'paths.'}
    </>
  );
}

export function Workbench() {
  const section = useRef<HTMLElement>(null);
  const frame = useRef<HTMLIFrameElement>(null);
  const [orders, setOrders] = useState(false);
  const [reload, setReload] = useState(0);
  const [ready, setReady] = useState(false);
  const [failed, setFailed] = useState(false);
  const [count, setCount] = useState<Count | null>(null);
  const url = `/workbench/example/${orders ? 'orders' : 'ci'}.html`;
  const key = `${url}:${reload}`;

  const attach = useCallback((el: HTMLIFrameElement | null) => {
    frame.current = el;
    if (!el) return;
    let timeout: number | undefined;
    function refresh() {
      const data = el?.contentDocument?.documentElement.dataset;
      if (data?.workbenchReady === 'true') {
        window.clearTimeout(timeout);
        setReady(true);
        setFailed(false);
      }
      if (data?.total) setCount({ checked: Number(data.checked), total: Number(data.total) });
    }
    function loaded() {
      // A lazy frame can be off screen for minutes. Start timing at load, not mount.
      window.clearTimeout(timeout);
      timeout = window.setTimeout(() => setFailed(true), 12000);
      refresh();
    }
    el.addEventListener('workbench-update', refresh);
    el.addEventListener('load', loaded);
    if (el.contentDocument?.URL?.includes('/workbench/example/')) loaded();
    return () => {
      window.clearTimeout(timeout);
      el.removeEventListener('workbench-update', refresh);
      el.removeEventListener('load', loaded);
    };
  }, []);

  function choice(label: string) {
    return (
      <button
        type="button"
        disabled={!ready}
        onClick={() => frame.current?.dispatchEvent(new CustomEvent('workbench-pin', { detail: label }))}
      >
        {label}
      </button>
    );
  }
  function changeModel(next: boolean) {
    setReady(false);
    setFailed(false);
    setCount(null);
    if (next === orders) setReload((n) => n + 1);
    else {
      setOrders(next);
      section.current?.scrollIntoView({ block: 'start' });
    }
  }
  return (
    <section className="bench" id="workbench" ref={section}>
      <div className="essay">
        <div>
          <h2>Inside the Workbench</h2>
          <p className="bench-question">
            {orders ? (
              'Can a paid order wait forever? Play the trace and watch what happens after both shoppers pay.'
            ) : (
              <>
                Can a documentation change trigger a Linux check in Talia’s CI pipeline? Switch the file type in
                Decision flow from {choice('Engine')} to {choice('Docs')}.
              </>
            )}
          </p>
          <output className="bench-count" hidden={orders}>
            {count && <PathCount count={count} />}
          </output>
        </div>
        <aside>
          <a href={url} className="expand-bench" target="_blank" rel="noopener">
            Open in a new tab ↗
          </a>
          <br />
          <Link href="/docs/learn/use-the-workbench">Workbench guide</Link>
        </aside>
      </div>
      <figure>
        <div className="live-bench">
          <iframe
            key={key}
            ref={attach}
            className={orders ? '' : 'pipeline'}
            loading="lazy"
            title={orders ? 'Talia Workbench, order counterexample' : 'Talia Workbench, CI decision flow'}
            src={url}
            inert={!ready}
          />
          {!ready && (
            <div className="bench-sketch" role="status">
              {failed ? (
                <button type="button" onClick={() => changeModel(orders)}>
                  Reload Workbench
                </button>
              ) : (
                <Sketch orders={orders} />
              )}
            </div>
          )}
        </div>
        <figcaption>
          <span>
            {orders ? (
              'The last state can repeat forever. Neither order has to ship.'
            ) : (
              <>
                In System overview, select <code>job_linux_checked</code> under State written to see which action sets
                it.
              </>
            )}
          </span>
          <button type="button" onClick={() => changeModel(!orders)}>
            {orders ? 'Return to the pipeline' : 'Try the order model'}
          </button>
        </figcaption>
      </figure>
      <div className="essay after">
        <div>
          <p>
            Run <code>talia serve</code> to open your own model. The Workbench updates when you save. A coding agent
            connected over <Link href="/docs/learn/set-up-your-agent">MCP</Link> can open the same step in your browser.
          </p>
        </div>
        <aside>
          <Link href="/docs/learn/use-the-workbench#follow-a-coding-agent-live">Follow an agent live</Link>
        </aside>
      </div>
    </section>
  );
}
