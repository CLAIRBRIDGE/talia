import {
  type CSSProperties,
  type PointerEvent as ReactPointerEvent,
  useLayoutEffect,
  useRef,
  useState,
} from 'react';
import { useShallow } from 'zustand/react/shallow';
import { setPlayback } from '../playback';
import { openAction } from '../focus';
import { stepChange } from '../format';
import { actionLink, joinLinks, stepLink } from '../hover';
import {
  type AppState,
  currentIndex,
  currentJob,
  currentPath,
  currentRun,
  getState,
  goToStep,
  jobName,
  jobOk,
  nextTransition,
  pressStep,
  stepFails,
  stepFields,
  stepIndex,
  takeTransition,
  transitionName,
  useApp,
  walkFromHere,
} from '../store';
import type { Job, Source } from '../types';
import { guardMatches, SourceRef } from './Details';

function StepRow({
  no,
  label,
  changes = [],
  classes,
  current,
  tag,
  hover,
  labelHover,
  onClick,
}: {
  no?: string;
  label: string;
  changes?: string[];
  classes: string;
  current?: boolean;
  tag?: string;
  /** The hover tokens of the row, and those its label only lights for. */
  hover?: string;
  labelHover?: string;
  onClick: () => void;
}) {
  return (
    <button
      className={`step${classes}`}
      type="button"
      aria-current={current ? 'step' : undefined}
      data-links={hover}
      onClick={onClick}
    >
      {no && <span className="step-no">{no}</span>}
      <b data-links={labelHover} data-passive={labelHover ? '' : undefined}>
        {label}
      </b>
      {tag && <span className="step-next">{tag}</span>}
      {changes.map((text, i) => (
        <small key={i}>{text}</small>
      ))}
    </button>
  );
}

function StepList() {
  const box = useRef<HTMLDivElement>(null);
  const s = useApp(useShallow(stepFields));
  const hasModel = useApp((state) => Boolean(state.model));
  const path = currentPath(s);
  const job = currentJob(s);
  const active = currentIndex(s, path);
  const walk = s.walk;

  // The list scrolls only as far as it must, and the last step of a trace brings the loop row with it. Focus follows
  // the current step.
  useLayoutEffect(() => {
    const list = box.current as HTMLDivElement;
    const row = list.querySelector<HTMLElement>('[aria-current="step"]');
    if (!row) return;
    if (document.activeElement?.matches('.steps .step')) row.focus({ preventScroll: true });
    const top = row.offsetTop;
    const bottom = row.nextElementSibling?.classList.contains('loop')
      ? list.scrollHeight
      : top + row.offsetHeight;
    if (top < list.scrollTop) list.scrollTop = top;
    else if (bottom > list.scrollTop + list.clientHeight) list.scrollTop = bottom - list.clientHeight;
  }, [path, active]);

  if (!path.length) {
    return (
      <div className="steps" id="steps" aria-label="Steps" ref={box}>
        {hasModel && (
          <p className="hint">
            {job
              ? 'This check has no trace. Press Next step to walk the model.'
              : 'Press Run check, or Next step to walk the model.'}
          </p>
        )}
      </div>
    );
  }

  const end = job?.trace?.end && !walk ? job.trace.end : null;
  const all = walk?.transitions || [];
  const moving = all.filter((item) => item.changes.length);
  // Steps of one action that change nothing all end in this state, so they share a row.
  const still = new Map<string, typeof all>();
  for (const item of all) {
    if (!item.changes.length) still.set(item.action, [...(still.get(item.action) ?? []), item]);
  }
  const following = walk?.history[active + 1];
  const nextOption =
    walk && all.length > 1
      ? following
        ? all.find((item) => item.successor === following.id && item.action === following.action)
        : nextTransition(walk, all)
      : null;
  return (
    <>
      <div
        className="steps"
        id="steps"
        aria-label="Steps"
        ref={box}
        style={{ '--no': `${Math.max(2, String(path.length).length)}ch` } as CSSProperties}
      >
        {path.map((item, index) => (
          <StepRow
            key={`step:${index}`}
            no={String(index)}
            label={item.label}
            changes={index ? item.changes.map(stepChange) : []}
            classes={`${index > active ? ' later' : ''}${stepFails(s, index) ? ' bad' : ''}`}
            current={index === active}
            hover={stepLink(index)}
            labelHover={joinLinks(item.action && actionLink(item.action))}
            onClick={() => void goToStep(index)}
          />
        ))}
        {end && (
          <StepRow
            key="loop"
            no="↺"
            label={end.kind === 'loop' ? `Back to step ${end.step}` : `Repeats step ${end.step} forever`}
            classes=" later loop"
            onClick={() => void goToStep(end.step)}
          />
        )}
      </div>
      {walk && (
        <div className="choices">
          <h3>Can happen after step {active}</h3>
          {!all.length && (
            <>
              <p className="hint">The step cannot take any action here.</p>
              <BlockedSummary />
            </>
          )}
          {all.length > 0 && !moving.length && <p className="hint">No step from here changes the state.</p>}
          {moving.map((item, index) => (
            <StepRow
              key={`choice:${index}`}
              label={transitionName(s, item)}
              changes={item.changes.map(stepChange)}
              classes=" choice"
              tag={item === nextOption ? 'Next' : undefined}
              hover={actionLink(item.action)}
              onClick={() => void takeTransition(item)}
            />
          ))}
          {[...still].map(([action, items]) => {
            const first = items[0] as (typeof all)[number];
            return (
              <StepRow
                key={`still:${action}`}
                label={items.length > 1 ? action : transitionName(s, first)}
                changes={[items.length > 1 ? `no change ×${items.length}` : 'no change']}
                classes=" choice"
                tag={nextOption && items.includes(nextOption) ? 'Next' : undefined}
                hover={actionLink(action)}
                onClick={() => void takeTransition(first)}
              />
            );
          })}
        </div>
      )}
    </>
  );
}

/** The result of the check on show, in one line. */
function resultLine(
  s: Pick<AppState, 'reportId' | 'acceptViews'>,
  job: Job,
  last: number,
): { text: string; cls: string } {
  const ok = jobOk(s, job);
  const end = job.trace?.end;
  if (job.actual === 'NotChecked' || ok == null) return { text: `: ${job.actual}`, cls: '' };
  if (ok) {
    return job.actual === 'Holds'
      ? { text: ' holds', cls: ' ok-text' }
      : { text: `: ${job.actual}, as expected`, cls: ' ok-text' };
  }
  if (end?.kind === 'loop') return { text: ` fails: a loop back to step ${end.step}`, cls: ' bad-text' };
  if (end?.kind === 'stuttering') return { text: ` fails: stays at step ${end.step}`, cls: ' bad-text' };
  if (job.actual === 'Deadlock') return { text: `: deadlock at step ${last}`, cls: ' bad-text' };
  if (job.trace) return { text: ` fails at step ${last}`, cls: ' bad-text' };
  return { text: `: ${job.actual}`, cls: ' bad-text' };
}

function Result({ job }: { job: Job }) {
  const reportId = useApp((s) => s.reportId);
  const acceptViews = useApp((s) => s.acceptViews);
  const stale = useApp((s) => {
    const run = currentRun(s);
    return Boolean(run && run.gen !== s.gen);
  });
  const { text, cls } = resultLine({ reportId, acceptViews }, job, (job.trace?.steps.length ?? 1) - 1);
  return (
    <div className="result" data-stale={stale ? '1' : undefined}>
      <p className={`result-line${stale ? ' stale-text' : cls}`}>
        <b>{jobName(job)}</b>
        {stale ? ' — model changed' : text}
      </p>
      <SourceRef source={job.source} />
    </div>
  );
}

/** Leaves the trace on show at the current step. A long trace takes a moment to replay. */
function WalkFrom() {
  const [busy, setBusy] = useState(false);
  const start = async () => {
    setBusy(true);
    await walkFromHere();
    setBusy(false);
  };
  return (
    <div className="walk-from">
      <button className="btn" id="walk-from" type="button" disabled={busy} onClick={() => void start()}>
        {busy ? 'Replaying the trace…' : 'Walk from here'}
      </button>
    </div>
  );
}

/** Lists each blocked action and its first failing `require` clause on a deadlock step during a walk. */
function BlockedSummary() {
  const walk = useApp((s) => s.walk);
  const actions = useApp((s) => s.model?.actions);
  const blocked = walk?.blocked?.filter((item) => walk.step_takes?.[item.action] === false);
  if (!blocked?.length) return null;
  const guardText = (actionName: string, guard: Source): string | null => {
    const act = actions?.find((a) => a.name === actionName);
    const req = act?.card.find(
      (item) => item.kind === 'requires' && guardMatches(guard, item.condition?.span),
    );
    return req?.condition?.source ?? null;
  };
  return (
    <ul className="blocked-list" aria-label="Blocked actions">
      {blocked.map((item) => {
        const firstGuard = item.guards[0];
        const text = firstGuard ? guardText(item.action, firstGuard) : null;
        return (
          <li key={item.action}>
            <button
              type="button"
              className="blocked-row"
              data-links={actionLink(item.action)}
              onClick={(event) => openAction(item.action, event.currentTarget)}
            >
              <b>{item.action}</b>
              <small>{text ? `false: ${text}` : `blocked at line ${firstGuard?.line ?? '?'}`}</small>
            </button>
          </li>
        );
      })}
    </ul>
  );
}

/** Live draggable step scrubber for traces of 3+ steps (`Home` = init, `End` = last step). */
function StepScrubber() {
  const path = useApp(currentPath);
  const at = useApp(stepIndex);
  const job = useApp(currentJob);
  const walk = useApp((s) => s.walk);
  const trackRef = useRef<HTMLDivElement>(null);
  const dragging = useRef(false);
  const failing = useApp((s) => stepFails(s, path.length - 1));
  if (path.length <= 2) return null;
  const last = path.length - 1;
  const pct = (at / last) * 100;
  const loopStep = !walk && job?.trace?.end ? job.trace.end.step : null;

  const scrubTo = (clientX: number) => {
    const rect = trackRef.current?.getBoundingClientRect();
    if (!rect || rect.width <= 0) return;
    const ratio = Math.max(0, Math.min(1, (clientX - rect.left) / rect.width));
    const target = Math.round(ratio * last);
    if (target !== stepIndex(getState())) void goToStep(target);
  };

  const onDown = (event: ReactPointerEvent<HTMLDivElement>) => {
    if (event.button !== 0) return;
    dragging.current = true;
    event.currentTarget.setPointerCapture(event.pointerId);
    scrubTo(event.clientX);
  };
  const onMove = (event: ReactPointerEvent<HTMLDivElement>) => {
    if (dragging.current) scrubTo(event.clientX);
  };
  const onUp = () => {
    dragging.current = false;
  };

  return (
    <div className="step-scrubber">
      <div
        ref={trackRef}
        className="scrubber-track"
        role="slider"
        tabIndex={0}
        aria-label="Trace step"
        aria-valuemin={0}
        aria-valuemax={last}
        aria-valuenow={at}
        aria-valuetext={`Step ${at} of ${last}`}
        title="Drag or click to scrub steps (Home / End)"
        onPointerDown={onDown}
        onPointerMove={onMove}
        onPointerUp={onUp}
        onPointerCancel={onUp}
        onKeyDown={(e) => {
          if (e.key === 'Home') {
            e.preventDefault();
            void goToStep(0);
          } else if (e.key === 'End') {
            e.preventDefault();
            void goToStep(last);
          }
        }}
      >
        <div className="scrubber-rail" />
        <div className="scrubber-fill" style={{ width: `${pct}%` }} />
        {loopStep != null && (
          <span
            className="scrubber-mark loop"
            style={{ left: `${(loopStep / last) * 100}%` }}
            aria-hidden="true"
          />
        )}
        {failing && <span className="scrubber-mark bad" style={{ left: '100%' }} aria-hidden="true" />}
        <span
          className={`scrubber-thumb${failing && at === last ? ' bad' : ''}`}
          style={{ left: `${pct}%` }}
        />
      </div>
      <span className="scrubber-count">
        {at}/{last}
      </span>
    </div>
  );
}

/** The body of the trace card: the step buttons, the steps of the trace or walk on show, and a way to walk on. */
export function Trace() {
  const path = useApp(currentPath);
  const at = useApp(stepIndex);
  const walk = useApp((s) => s.walk);
  const playing = useApp((s) => s.playing);
  const atEnd = !walk && path.length > 0 && at >= path.length - 1;
  return (
    <div className="walk">
      <div className="step-buttons">
        <button
          className="btn"
          id="back-step"
          type="button"
          aria-label="Previous step"
          aria-keyshortcuts="ArrowUp"
          title="Previous step (↑). Next is ↓."
          disabled={at <= 0}
          onClick={() => void goToStep(stepIndex(getState()) - 1)}
        >
          ←
        </button>
        <button
          className="btn"
          id="start-step"
          type="button"
          disabled={Boolean(walk && at >= path.length - 1 && !nextTransition(walk, walk.transitions))}
          aria-keyshortcuts="s"
          onClick={() => void pressStep()}
        >
          <span className="step-name">{atEnd ? 'From start' : 'Next step'}</span>
          {!atEnd && <span>→</span>}
          <kbd aria-hidden="true">S</kbd>
        </button>
        {path.length > 1 && (
          <button
            type="button"
            className="btn"
            aria-label={playing ? 'Pause playback' : 'Play steps'}
            title={playing ? 'Pause playback' : 'Play steps'}
            onClick={() => void setPlayback(!playing)}
          >
            {playing ? 'Ⅱ' : '▶'}
          </button>
        )}
      </div>
      <StepScrubber />
      <StepList />
      {!walk && path.length > 0 && <WalkFrom />}
    </div>
  );
}

/** The title of the trace card: the check on show and its result, as the old panel showed it, or else "Steps". */
export function TraceTitle() {
  const job = useApp(currentJob);
  return job ? <Result job={job} /> : <p className="result-line">Steps</p>;
}
