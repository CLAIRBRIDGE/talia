import { memo, type MouseEvent, useEffect, useLayoutEffect, useRef, useState } from 'react';
import { openAction } from '../focus';
import { count } from '../format';
import { actionLink } from '../hover';
import { checkLink, inspect } from '../inspection';
import {
  currentReport,
  currentRun,
  getState,
  jobName,
  jobOk,
  type Run,
  reportCounts,
  runMark,
  select,
  selectJob,
  selectReport,
  togglePanel,
  useApp,
} from '../store';
import { checkRowMark } from '../temporal';
import type { Report } from '../types';
import { CompactInspector } from './Cards';
import { CheckText } from './Details';

type RailTab = 'checks' | 'actions' | 'runs';

let tabSetter: ((tab: RailTab) => void) | null = null;
let filterFocus: (() => void) | null = null;

/** Opens the floating left sheet directly onto Checks (used when clicking the collapsed verdict). */
export function openChecksSheet(): void {
  tabSetter?.('checks');
  if (!getState().panel) togglePanel();
}

/** Opens the floating left sheet and focuses the quick filter input (`/`). */
export function focusRailFilter(): void {
  if (!getState().panel) togglePanel();
  requestAnimationFrame(() => filterFocus?.());
}

/** Computes fixed/regressed flips and state-count delta between a report and an earlier run. */
function diffReports(
  current: Report,
  earlier: Report,
  acceptViews: boolean,
): {
  fixed: number;
  regressed: number;
  stateDelta: number | null;
  flipped: Map<string, 'fixed' | 'regressed'>;
} {
  const flipped = new Map<string, 'fixed' | 'regressed'>();
  let fixed = 0;
  let regressed = 0;
  for (const job of current.jobs) {
    if (job.incomplete || job.matched == null || job.actual === 'NotChecked' || job.actual === 'NotRun')
      continue;
    const prev = earlier.jobs.find(
      (item) => item.property === job.property && item.scenario === job.scenario,
    );
    if (!prev || prev.incomplete || prev.matched == null) continue;
    const nowOk = jobOk({ reportId: 1, acceptViews }, job);
    const prevOk = jobOk({ reportId: 1, acceptViews }, prev);
    if (nowOk === true && prevOk === false) {
      fixed += 1;
      flipped.set(`${job.property}:${job.scenario}`, 'fixed');
    } else if (nowOk === false && prevOk === true) {
      regressed += 1;
      flipped.set(`${job.property}:${job.scenario}`, 'regressed');
    }
  }
  const nowCounts = reportCounts(current);
  const prevCounts = reportCounts(earlier);
  const stateDelta =
    nowCounts && prevCounts && nowCounts.states !== prevCounts.states
      ? nowCounts.states - prevCounts.states
      : null;
  return { fixed, regressed, stateDelta, flipped };
}

function previousRunFor(runs: Run[], run: Run): Run | undefined {
  return [...runs].reverse().find((item) => item.id < run.id && item.scope === run.scope);
}

type RowProps = {
  mark?: string;
  markClass?: string;
  label: string;
  small?: string;
  badge?: { text: string; tone: 'ok' | 'bad' };
  ariaLabel?: string;
  current?: boolean;
  expandable?: boolean;
  disabled?: boolean;
  extra?: string;
  /** The tokens that light this row with the same thing in other views. */
  hover?: string;
  onClick?: (event: MouseEvent) => void;
};

function Row({
  mark,
  markClass,
  label,
  small,
  badge,
  ariaLabel,
  current,
  expandable,
  disabled,
  extra = '',
  hover,
  onClick,
}: RowProps) {
  return (
    <button
      className={`row${extra}`}
      type="button"
      data-links={hover}
      aria-label={ariaLabel}
      disabled={disabled}
      aria-expanded={expandable ? current : undefined}
      aria-current={current ? 'true' : undefined}
      onClick={onClick}
    >
      {markClass && (
        <span className={markClass} aria-hidden="true">
          {mark}
        </span>
      )}
      <span className="row-text">
        <b>{label}</b>
        <span className="row-meta">
          {badge && <span className={`diff-tag ${badge.tone}`}>{badge.text}</span>}
          {small && <small>{small}</small>}
        </span>
      </span>
    </button>
  );
}

function FilterBox({
  value,
  onChange,
  placeholder,
  inputRef,
}: {
  value: string;
  onChange: (next: string) => void;
  placeholder: string;
  inputRef: React.RefObject<HTMLInputElement | null>;
}) {
  return (
    <div className="rail-filter">
      <input
        ref={inputRef}
        type="search"
        value={value}
        placeholder={placeholder}
        aria-label={placeholder}
        onChange={(e) => onChange(e.target.value)}
        onKeyDown={(e) => {
          if (e.key === 'Escape') {
            if (value) onChange('');
            e.currentTarget.blur();
          }
        }}
      />
      {value && (
        <button
          type="button"
          className="rail-filter-clear"
          aria-label="Clear filter"
          onClick={() => {
            onChange('');
            inputRef.current?.focus();
          }}
        >
          ×
        </button>
      )}
    </div>
  );
}

function Runs({ hidden }: { hidden: boolean }) {
  const box = useRef<HTMLDivElement>(null);
  const preview = useApp((s) => s.preview);
  const runs = useApp((s) => s.runs);
  const reportId = useApp((s) => s.reportId);
  const gen = useApp((s) => s.gen);
  const acceptViews = useApp((s) => s.acceptViews);
  useLayoutEffect(() => {
    if (hidden) return;
    const list = box.current as HTMLDivElement;
    const row = list.querySelector<HTMLElement>('[aria-current="true"]');
    if (!row) return;
    if (document.activeElement?.closest('#runs')) row.focus({ preventScroll: true });
    const top = row.offsetTop;
    const bottom = top + row.offsetHeight;
    if (top < list.scrollTop) list.scrollTop = top;
    else if (bottom > list.scrollTop + list.clientHeight) list.scrollTop = bottom - list.clientHeight;
  }, [reportId, runs.length, hidden]);

  return (
    <div id="runs" className="rail-pane" ref={box} hidden={hidden} role="tabpanel">
      {preview && (
        <Row
          key="preview"
          {...runMark(preview, true, acceptViews)}
          label="Last save"
          small="preview"
          current={reportId === 'preview'}
          onClick={() => selectReport('preview')}
        />
      )}
      {[...runs].reverse().map((run) => {
        const counts = reportCounts(run.report);
        const earlier = previousRunFor(runs, run);
        const diff = earlier ? diffReports(run.report, earlier.report, acceptViews) : null;
        const deltaText = counts
          ? diff?.stateDelta
            ? `${count(counts.states)} states (${diff.stateDelta > 0 ? '+' : '−'}${count(Math.abs(diff.stateDelta))})`
            : `${count(counts.states)} states`
          : '';
        const badge = diff?.regressed
          ? { text: `+${diff.regressed} regressed`, tone: 'bad' as const }
          : diff?.fixed
            ? { text: `+${diff.fixed} fixed`, tone: 'ok' as const }
            : undefined;
        return (
          <Row
            key={run.id}
            {...runMark(run.report, false)}
            label={`#${run.id}`}
            small={deltaText}
            badge={badge}
            current={reportId === run.id}
            extra={run.gen === gen ? '' : ' stale'}
            onClick={() => selectReport(run.id)}
          />
        );
      })}
      {!preview && !runs.length && <p className="hint">No runs yet — press Run check.</p>}
    </div>
  );
}

/** Unique React key for a check row: two specs can share one scenario and emit two `<structural>` jobs. */
export function checkRowKey(job: { property: string; scenario: string }, index: number): string {
  return `${job.property}:${job.scenario}:${index}`;
}

function Checks({
  hidden,
  filter,
  onFilter,
  filterRef,
}: {
  hidden: boolean;
  filter: string;
  onFilter: (next: string) => void;
  filterRef: React.RefObject<HTMLInputElement | null>;
}) {
  const report = useApp(currentReport);
  const run = useApp(currentRun);
  const gen = useApp((s) => s.gen);
  const runs = useApp((s) => s.runs);
  const properties = useApp((s) => s.model?.properties);
  const overview = useApp((s) => s.views.some((v) => v.kind === 'overview'));
  const selection = useApp((s) => s.selection);
  const variable = overview && selection?.kind === 'variable' ? selection.name : null;
  const kindLabel = (kind?: string) => (overview && kind === 'invariant' ? undefined : kind);
  const reportId = useApp((s) => s.reportId);
  const jobIndex = useApp((s) => s.jobIndex);
  const acceptViews = useApp((s) => s.acceptViews);
  const stale = Boolean(run && run.gen !== gen);
  const list = useRef<HTMLDivElement>(null);
  useLayoutEffect(() => {
    if (hidden || !overview || jobIndex == null || !list.current) return;
    const pane = list.current;
    const reveal = () => {
      const row = pane.querySelector<HTMLElement>('[aria-current="true"]');
      if (!row) return;
      const header = pane.querySelector<HTMLElement>('.rail-filter');
      const offset = header && getComputedStyle(header).position === 'sticky' ? header.offsetHeight : 0;
      const bottom = row.offsetTop + row.offsetHeight;
      if (row.offsetTop - offset < pane.scrollTop) pane.scrollTop = row.offsetTop - offset;
      else if (bottom > pane.scrollTop + pane.clientHeight) pane.scrollTop = bottom - pane.clientHeight;
    };
    reveal();
    const observer = new ResizeObserver(reveal);
    observer.observe(pane);
    return () => observer.disconnect();
  }, [hidden, overview, jobIndex]);
  const earlier = run ? previousRunFor(runs, run) : undefined;
  const flipped =
    !stale && report && earlier
      ? diffReports(report, earlier.report, acceptViews).flipped
      : new Map<string, 'fixed' | 'regressed'>();
  const q = filter.trim().toLowerCase();

  if (!report?.jobs?.length) {
    return (
      <div id="checks" className="rail-pane" hidden={hidden} role="tabpanel">
        {(properties || []).map((item) => (
          <Row
            key={item.name}
            label={item.name}
            small={kindLabel(item.kind)}
            extra={variable && item.reads.includes(variable) ? ' plain related' : ' plain'}
            disabled={!overview}
            hover={checkLink(item.name)}
            current={selection?.kind === 'property' && selection.name === item.name}
            onClick={() => inspect({ kind: 'property', name: item.name })}
          />
        ))}
        {!properties?.length && <p className="hint">No checks in this model.</p>}
      </div>
    );
  }
  const several = new Set(report.jobs.map((job) => job.scenario)).size > 1;
  const kindOf = (property: string) => properties?.find((item) => item.name === property)?.kind;
  const showFilter = report.jobs.length >= 6 || q.length > 0;
  const entries = report.jobs
    .map((job, index) => ({ job, index }))
    .filter(({ job }) => {
      if (!q) return true;
      const hay = `${jobName(job)} ${job.scenario} ${kindOf(job.property) ?? ''} ${job.actual}`.toLowerCase();
      return hay.includes(q);
    });
  return (
    <div
      id="checks"
      ref={list}
      className="rail-pane"
      hidden={hidden}
      role="tabpanel"
      data-stale={stale ? '1' : undefined}
    >
      {stale && run && (
        <p className="hint stale-banner">Model changed since Run #{run.id}. Press Run check.</p>
      )}
      {showFilter && (
        <FilterBox value={filter} onChange={onFilter} placeholder="Filter checks… (/)" inputRef={filterRef} />
      )}
      {entries.map(({ job, index }) => {
        const { mark, ok, none } = checkRowMark(job, reportId, acceptViews);
        const expandable = !overview || !kindOf(job.property) || kindOf(job.property) === 'temporal' || stale;
        const flip = flipped.get(`${job.property}:${job.scenario}`);
        return (
          <div key={checkRowKey(job, index)} className="check">
            <Row
              mark={stale ? '·' : mark}
              markClass={stale || none ? 'mark-none' : ok ? 'mark-ok' : 'mark-bad'}
              label={jobName(job)}
              hover={checkLink(job.property)}
              small={[
                several ? job.scenario : kindLabel(kindOf(job.property)),
                job.view?.conditional && 'conditional',
              ]
                .filter(Boolean)
                .join(', ')}
              extra={
                stale
                  ? ' stale'
                  : variable && properties?.some((p) => p.name === job.property && p.reads.includes(variable))
                    ? ' related'
                    : ''
              }
              badge={
                flip === 'fixed'
                  ? { text: 'fixed', tone: 'ok' }
                  : flip === 'regressed'
                    ? { text: 'regressed', tone: 'bad' }
                    : undefined
              }
              ariaLabel={`${jobName(job)}, ${stale ? 'model changed since last check' : job.actual}`}
              expandable={expandable}
              current={index === jobIndex}
              onClick={() => {
                if (overview && index === jobIndex && selection && selection.kind !== 'property')
                  select(null);
                else selectJob(index === jobIndex ? null : index);
              }}
            />
            {index === jobIndex && expandable && (
              <div className="check-text">
                <CheckText job={job} />
              </div>
            )}
          </div>
        );
      })}
      {q && entries.length === 0 && <p className="hint">No checks match “{filter}”.</p>}
    </div>
  );
}

/** The actions of the model. A click opens one on the canvas, and a click on the open one closes it. */
function Actions({
  hidden,
  filter,
  onFilter,
  filterRef,
}: {
  hidden: boolean;
  filter: string;
  onFilter: (next: string) => void;
  filterRef: React.RefObject<HTMLInputElement | null>;
}) {
  const actions = useApp((s) => s.model?.actions);
  const selected = useApp((s) => (s.selection?.kind === 'action' ? s.selection.name : null));
  const walk = useApp((s) => s.walk);
  const q = filter.trim().toLowerCase();
  const list = (actions || []).filter((item) => !q || item.name.toLowerCase().includes(q));
  const showFilter = (actions?.length ?? 0) >= 5 || q.length > 0;
  return (
    <div id="actions" className="rail-pane" hidden={hidden} role="tabpanel">
      {showFilter && (
        <FilterBox
          value={filter}
          onChange={onFilter}
          placeholder="Filter actions… (/)"
          inputRef={filterRef}
        />
      )}
      {list.map((item) => {
        const notTaken = Boolean(walk?.step_takes && walk.step_takes[item.name] === false);
        const hasGuard = notTaken && Boolean(walk?.blocked?.some((b) => b.action === item.name));
        return (
          <Row
            key={item.name}
            label={item.name}
            small={item.env ? 'env' : hasGuard ? 'cannot take' : notTaken ? 'not reached' : ''}
            expandable
            current={selected === item.name}
            extra={` plain${notTaken ? ' stale' : ''}`}
            hover={actionLink(item.name)}
            onClick={(event) => {
              const selection = getState().selection;
              const same = selection?.kind === 'action' && selection.name === item.name;
              if (same) select(null);
              else openAction(item.name, event.currentTarget as Element);
            }}
          />
        );
      })}
      {!actions?.length && <p className="hint">No actions in this model.</p>}
      {q && actions?.length
        ? list.length === 0 && <p className="hint">No actions match “{filter}”.</p>
        : null}
    </div>
  );
}

function Connection() {
  const connection = useApp((s) => s.connection);
  if (!connection) return null;
  return (
    <p className="connection" data-watching={connection === 'Watching for saves' || undefined}>
      {connection}
    </p>
  );
}

/** Floating tabbed left sheet: Checks, Actions, and Runs. Collapses cleanly via the top bar or `[`. */
export const Rail = memo(function Rail({ compact }: { compact: boolean }) {
  const panel = useApp((s) => s.panel);
  const checksCount = useApp((s) => currentReport(s)?.jobs?.length ?? s.model?.properties?.length ?? 0);
  const actionsCount = useApp((s) => s.model?.actions?.length ?? 0);
  const runsCount = useApp((s) => s.runs.length + (s.preview ? 1 : 0));
  const [tab, setTab] = useState<RailTab>('checks');
  const [checksFilter, setChecksFilter] = useState('');
  const [actionsFilter, setActionsFilter] = useState('');
  const checksFilterRef = useRef<HTMLInputElement>(null);
  const actionsFilterRef = useRef<HTMLInputElement>(null);
  const subject = useApp((s) =>
    s.views.some((v) => v.kind === 'overview') && !s.anchor ? s.selection : null,
  );
  useLayoutEffect(() => {
    if (subject?.kind === 'property') {
      setTab('checks');
      setChecksFilter((q) => (subject.name.toLowerCase().includes(q.trim().toLowerCase()) ? q : ''));
    } else if (subject?.kind === 'action') {
      setTab('actions');
      setActionsFilter((q) => (subject.name.toLowerCase().includes(q.trim().toLowerCase()) ? q : ''));
    }
  }, [subject]);

  useEffect(() => {
    tabSetter = setTab;
    filterFocus = () => {
      if (tab === 'actions' && actionsFilterRef.current) {
        actionsFilterRef.current.focus();
      } else if (tab === 'checks' && checksFilterRef.current) {
        checksFilterRef.current.focus();
      } else if (actionsFilterRef.current) {
        setTab('actions');
        requestAnimationFrame(() => actionsFilterRef.current?.focus());
      }
    };
    return () => {
      if (tabSetter === setTab) tabSetter = null;
      filterFocus = null;
    };
  }, [tab]);

  if (!panel && !compact) return null;

  const tabOrder: RailTab[] = ['checks', 'actions', 'runs'];
  const onTabKey = (event: React.KeyboardEvent, currentTab: RailTab) => {
    const idx = tabOrder.indexOf(currentTab);
    if (event.key === 'ArrowRight') {
      event.preventDefault();
      setTab(tabOrder[(idx + 1) % tabOrder.length] as RailTab);
    } else if (event.key === 'ArrowLeft') {
      event.preventDefault();
      setTab(tabOrder[(idx - 1 + tabOrder.length) % tabOrder.length] as RailTab);
    }
  };

  return (
    <aside className="rail" id="panel" hidden={!panel} aria-label="Checks, actions, and runs">
      <div className="rail-tabs" role="tablist" aria-label="Inspector sections">
        <button
          type="button"
          role="tab"
          className="rail-tab"
          aria-selected={tab === 'checks'}
          aria-controls="checks"
          onClick={() => setTab('checks')}
          onKeyDown={(e) => onTabKey(e, 'checks')}
        >
          Checks <span className="rail-tab-n">{checksCount}</span>
        </button>
        <button
          type="button"
          role="tab"
          className="rail-tab"
          aria-selected={tab === 'actions'}
          aria-controls="actions"
          onClick={() => setTab('actions')}
          onKeyDown={(e) => onTabKey(e, 'actions')}
        >
          Actions <span className="rail-tab-n">{actionsCount}</span>
        </button>
        <button
          type="button"
          role="tab"
          className="rail-tab"
          aria-selected={tab === 'runs'}
          aria-controls="runs"
          onClick={() => setTab('runs')}
          onKeyDown={(e) => onTabKey(e, 'runs')}
        >
          Runs <span className="rail-tab-n">{runsCount}</span>
        </button>
      </div>
      <Checks
        hidden={tab !== 'checks'}
        filter={checksFilter}
        onFilter={setChecksFilter}
        filterRef={checksFilterRef}
      />
      <Actions
        hidden={tab !== 'actions'}
        filter={actionsFilter}
        onFilter={setActionsFilter}
        filterRef={actionsFilterRef}
      />
      <Runs hidden={tab !== 'runs'} />
      <Connection />
      {compact && <CompactInspector />}
    </aside>
  );
});
