import { memo, type PointerEvent as ReactPointerEvent, useEffect, useRef, useState } from 'react';
import { type OutputKind, tokenizeOutputLines } from '../output-lines';
import { copyText } from '../secure';
import { currentReport, setOutput, useApp } from '../store';

function spanClass(kind: OutputKind): string | undefined {
  if (kind === 'ok') return 'ok';
  if (kind === 'bad') return 'bad';
  if (kind === 'bad-bold') return 'bad bold';
  if (kind === 'info') return 'info';
  if (kind === 'bold') return 'bold';
  if (kind === 'dim') return 'dim-text';
  return undefined;
}

function Lines({ text }: { text: string }) {
  const rows = tokenizeOutputLines(text);
  return (
    <>
      {rows.map((spans, rowIdx) => (
        <span key={rowIdx}>
          {spans.map((span, i) => {
            const cls = spanClass(span.kind);
            return cls ? (
              <span key={i} className={cls}>
                {span.text}
              </span>
            ) : (
              span.text
            );
          })}
          {'\n'}
        </span>
      ))}
    </>
  );
}

/** Clamps the dragged pane offset so the header stays reachable inside the viewport. */
function clampOffset(next: { x: number; y: number }, pane: HTMLElement | null): { x: number; y: number } {
  const vw = window.innerWidth;
  const vh = window.innerHeight;
  const w = pane?.offsetWidth ?? Math.min(740, vw - 48);
  const maxX = Math.max(0, Math.floor((vw - w) / 2) + Math.floor(w / 2) - 80);
  const minY = -54;
  const maxY = Math.max(0, vh - 120);
  return {
    x: Math.max(-maxX, Math.min(maxX, next.x)),
    y: Math.max(minY, Math.min(maxY, next.y)),
  };
}

/** Floating draggable pane showing the exact text output of `talia check`. */
export const Output = memo(function Output() {
  const [said, setSaid] = useState('');
  const [offset, setOffset] = useState({ x: 0, y: 0 });
  const paneRef = useRef<HTMLElement>(null);
  const drag = useRef<{ x: number; y: number; from: { x: number; y: number } } | null>(null);
  const output = useApp((s) => s.output);
  const text = useApp((s) => currentReport(s)?.human);

  // Reset position when closed so the pane never re-opens stranded off-screen.
  useEffect(() => {
    if (!output) setOffset({ x: 0, y: 0 });
  }, [output]);

  if (!output || !text) return null;

  const copy = async () => {
    setSaid((await copyText(text)) ? 'Copied' : 'Could not copy');
    setTimeout(() => setSaid(''), 1500);
  };

  const onDown = (event: ReactPointerEvent<HTMLDivElement>) => {
    if (event.button !== 0 || (event.target as Element).closest('button, a')) return;
    drag.current = { x: event.clientX, y: event.clientY, from: offset };
    event.currentTarget.setPointerCapture(event.pointerId);
  };
  const onMove = (event: ReactPointerEvent<HTMLDivElement>) => {
    const start = drag.current;
    if (!start) return;
    setOffset(
      clampOffset(
        { x: start.from.x + event.clientX - start.x, y: start.from.y + event.clientY - start.y },
        paneRef.current,
      ),
    );
  };
  const onUp = () => {
    drag.current = null;
  };

  return (
    <section
      ref={paneRef}
      className="output"
      id="output"
      aria-label="Output of talia check"
      style={{ transform: `translate(calc(-50% + ${offset.x}px), ${offset.y}px)` }}
    >
      <header
        className="output-head"
        title="Drag to move. Double-click to recenter."
        onPointerDown={onDown}
        onPointerMove={onMove}
        onPointerUp={onUp}
        onPointerCancel={onUp}
        onDoubleClick={() => setOffset({ x: 0, y: 0 })}
      >
        <span className="output-title">Check output</span>
        <div className="output-actions">
          <button className="btn output-copy" type="button" onClick={() => void copy()}>
            {said || 'Copy'}
          </button>
          <button
            className="output-close"
            type="button"
            aria-label="Close output"
            title="Close (Esc)"
            onClick={() => setOutput(false)}
          >
            <svg viewBox="0 0 16 16" aria-hidden="true">
              <path d="M4.5 4.5l7 7m0-7l-7 7" />
            </svg>
          </button>
        </div>
      </header>
      <div className="output-body" tabIndex={0}>
        <pre>
          <Lines text={text} />
        </pre>
      </div>
    </section>
  );
});
