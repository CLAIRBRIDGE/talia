import { Collapsible } from '@base-ui/react/collapsible';
import {
  type ReactNode,
  type PointerEvent as ReactPointerEvent,
  useLayoutEffect,
  useRef,
  useState,
} from 'react';
import { currentDecision, currentJob, currentPath, currentReport, stepIndex, useApp } from '../store';
import { Details } from './Details';
import { Trace, TraceTitle } from './Panel';

type Offset = { x: number; y: number };

/** A card that floats over the canvas. Its header folds it, a drag on the header moves it, and a double click on the
    header puts it back. A card in its place has `data-docked`, so the canvas keeps fitted drawings clear of it. */
function Card({
  name,
  title,
  className,
  children,
}: {
  name: string;
  title: ReactNode;
  className: string;
  children: ReactNode;
}) {
  const [open, setOpen] = useState(true);
  const [offset, setOffset] = useState<Offset>({ x: 0, y: 0 });
  const drag = useRef<{ x: number; y: number; from: Offset } | null>(null);
  const docked = offset.x === 0 && offset.y === 0;

  const onDown = (event: ReactPointerEvent<HTMLDivElement>) => {
    if (event.button !== 0 || (event.target as Element).closest('button, a')) return;
    drag.current = { x: event.clientX, y: event.clientY, from: offset };
    event.currentTarget.setPointerCapture(event.pointerId);
  };
  const onMove = (event: ReactPointerEvent<HTMLDivElement>) => {
    const start = drag.current;
    if (!start) return;
    setOffset({ x: start.from.x + event.clientX - start.x, y: start.from.y + event.clientY - start.y });
  };
  const onUp = () => {
    drag.current = null;
  };

  return (
    <Collapsible.Root
      open={open}
      onOpenChange={setOpen}
      render={<section />}
      className={`card ${className}${open ? '' : ' folded'}`}
      data-docked={docked ? 'true' : undefined}
      aria-label={name}
      style={docked ? undefined : { transform: `translate(${offset.x}px, ${offset.y}px)` }}
    >
      <div
        className="card-head"
        title="Drag to move. Double-click to put it back."
        onPointerDown={onDown}
        onPointerMove={onMove}
        onPointerUp={onUp}
        onPointerCancel={onUp}
        onDoubleClick={() => setOffset({ x: 0, y: 0 })}
      >
        <Collapsible.Trigger
          className="card-fold"
          aria-label={open ? `Fold the ${name}` : `Open the ${name}`}
        >
          <svg viewBox="0 0 12 12" aria-hidden="true">
            <path d="M3 4.5 6 7.5 9 4.5" />
          </svg>
        </Collapsible.Trigger>
        <div className="card-title">{title}</div>
      </div>
      <Collapsible.Panel className="card-body">{children}</Collapsible.Panel>
    </Collapsible.Root>
  );
}

/** The trace and the details, as two cards. The canvas puts them at its right edge. */
export function Cards() {
  const showDetails = useApp(
    (s) => !s.views.some((v) => v.kind === 'overview') || Boolean(s.selection || s.walk || currentReport(s)),
  );
  const quiet = useApp(
    (s) =>
      !s.selection &&
      (!s.walk || s.walk.example === true) &&
      s.jobIndex === null &&
      s.views.some((v) => v.kind === 'decision') &&
      Boolean(currentDecision(s)),
  );
  if (quiet) return null;
  return (
    <>
      <Card name="trace card" title={<TraceTitle />} className="inspector trace-card">
        <Trace />
      </Card>
      {showDetails && (
        <Card
          name="details card"
          title={<p className="result-line">Details</p>}
          className="inspector details-card"
        >
          <Details />
        </Card>
      )}
    </>
  );
}

/** On small screens the list and inspector share one edge. Keep Details mounted
    to preserve pins. Mount Steps on demand so it scrolls to the active step. */
export function CompactInspector() {
  const subject = useApp((s) => s.selection);
  const job = useApp(currentJob);
  const path = useApp(currentPath);
  const at = useApp(stepIndex);
  const overview = useApp((s) => s.views.some((v) => v.kind === 'overview'));
  const [tab, setTab] = useState<'steps' | 'details' | null>(null);
  const report = useApp(currentReport);
  const hasDetails = Boolean(subject || report || path.length);
  useLayoutEffect(() => {
    if (
      subject &&
      overview &&
      (subject.kind === 'action' || subject.kind === 'variable' || subject.kind === 'property')
    ) {
      setTab('details');
    } else if (path.length) {
      setTab('steps');
    } else {
      setTab(null);
    }
  }, [subject, path, overview]);
  return (
    <section className="compact-inspector inspector" aria-label="Inspector">
      <div className="compact-switch">
        <button
          type="button"
          aria-expanded={tab === 'steps'}
          aria-controls="compact-steps"
          onClick={() => setTab(tab === 'steps' ? null : 'steps')}
        >
          Steps{' '}
          {path.length > 0 && (
            <span>
              {at}/{path.length - 1}
            </span>
          )}
        </button>
        {hasDetails && (
          <button
            type="button"
            aria-expanded={tab === 'details'}
            aria-controls="compact-details"
            onClick={() => setTab(tab === 'details' ? null : 'details')}
          >
            Details
          </button>
        )}
      </div>
      <div className="compact-body" id="compact-steps" hidden={tab !== 'steps'}>
        {tab === 'steps' && (
          <>
            {job && <TraceTitle />}
            <Trace />
          </>
        )}
      </div>
      <div className="compact-body" id="compact-details" hidden={tab !== 'details'}>
        <Details />
      </div>
    </section>
  );
}
