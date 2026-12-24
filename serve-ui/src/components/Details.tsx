import { type CSSProperties, type ReactNode, useEffect, useRef, useState } from 'react';
import { useShallow } from 'zustand/react/shallow';
import { edgeTarget, keptEdges, keyLabel } from '../diagram';
import { actionName, basename, count } from '../format';
import { base, type Flat } from '../grid';
import { inspect, type Subject, subjectOf, subjectLink } from '../inspection';
import { varLink } from '../hover';
import { copyText } from '../secure';
import {
  currentFacets,
  goToStep,
  type PathStep,
  currentGrid,
  currentJob,
  currentPath,
  currentReport,
  currentRun,
  gridSource,
  jobName,
  type Run,
  reportCounts,
  type Selection,
  select,
  selectedCellStates,
  setIsolate,
  stepFails,
  stepIndex,
  useApp,
} from '../store';
import { computeStepDiff, type StepDiffRow } from '../step-diff';
import type { CardItem, Job, Source } from '../types';
import { TaliaCode } from './TaliaCode';
import { ClaimCompact } from './Temporal';

/** Matches a failing guard span against a `require` condition span by file, line, and column (when present). */
export function guardMatches(guard: Source, span?: Source | null): boolean {
  if (!span || guard.line !== span.line) return false;
  if (guard.column != null && span.column != null && guard.column !== span.column) return false;
  if (guard.file && span.file && basename(guard.file) !== basename(span.file)) return false;
  return true;
}

function Section({ title, children }: { title?: string; children: ReactNode }) {
  return (
    <section>
      {title && <h3>{title}</h3>}
      {children}
    </section>
  );
}

/** A place in the model, to paste into an editor or an agent's prompt. */
export function SourceRef({ source, style }: { source?: Source | null; style?: CSSProperties }) {
  const [said, setSaid] = useState('');
  const timer = useRef(0);
  useEffect(() => () => clearTimeout(timer.current), []);
  if (!source) return null;
  const place = `${basename(source.file)}:${source.line}`;
  const copy = async () => {
    const ok = await copyText(place);
    setSaid(ok ? 'Copied' : 'Could not copy');
    clearTimeout(timer.current);
    timer.current = window.setTimeout(() => setSaid(''), 1500);
  };
  return (
    <p style={style}>
      <button className="source-ref" type="button" aria-label={`Copy ${place}`} onClick={() => void copy()}>
        {place}
      </button>
      <span className="source-said" role="status">
        {said}
      </span>
    </p>
  );
}

export function KeyValues({
  rows,
  diffRows,
  changed,
  bad,
  pinned,
  onPin,
  onInspect,
  style,
  hover,
}: {
  rows?: [string, string][];
  diffRows?: StepDiffRow[];
  changed?: Set<string>;
  bad?: boolean;
  pinned?: Set<string>;
  onPin?: (key: string) => void;
  onInspect?: (name: string) => void;
  style?: CSSProperties;
  /** The hover tokens of a row, from its key. */
  hover?: (key: string) => string | undefined;
}) {
  const items: StepDiffRow[] =
    diffRows ??
    (rows ?? []).map(([key, value]) => ({
      key,
      kind: changed?.has(key) ? 'changed' : 'same',
      after: value,
    }));
  return (
    <dl className="kv" style={style}>
      {items.map((item) => {
        const isChanged = item.kind !== 'same';
        const isPinned = pinned?.has(item.key);
        return [
          <dt
            key={`k:${item.key}`}
            className={isPinned ? 'pinned' : undefined}
            data-links={hover?.(item.key)}
          >
            {onPin && (
              <button
                type="button"
                className={`kv-pin${isPinned ? ' on' : ''}`}
                aria-label={isPinned ? `Unpin ${item.key}` : `Pin ${item.key}`}
                aria-pressed={Boolean(isPinned)}
                title={isPinned ? 'Unpin variable' : 'Pin variable to top'}
                onClick={() => onPin(item.key)}
              >
                <svg viewBox="0 0 12 12" aria-hidden="true">
                  <path d="M6 1.5l1.3 2.8 3 .4-2.2 2.1.5 3L6 8.3 3.4 9.8l.5-3L1.7 4.7l3-.4z" />
                </svg>
              </button>
            )}
            {onInspect ? (
              <button type="button" className="inspect-name" onClick={() => onInspect(base(item.key))}>
                {item.key}
              </button>
            ) : (
              <span>{item.key}</span>
            )}
          </dt>,
          <dd
            key={`v:${item.key}`}
            className={isChanged ? `changed${bad ? ' bad' : ''}` : undefined}
            data-links={hover?.(item.key)}
          >
            {item.kind === 'changed' && item.before !== undefined && (
              <>
                <span className="kv-prev">{item.before}</span>
                <span className="kv-arrow" aria-hidden="true">
                  {' → '}
                </span>
              </>
            )}
            {item.kind === 'removed' ? (
              <>
                <span className="kv-prev">{item.before}</span>
                <span className="kv-arrow" aria-hidden="true">
                  {' → '}
                </span>
                <span className="kv-removed">removed</span>
              </>
            ) : (
              item.after
            )}
          </dd>,
        ];
      })}
    </dl>
  );
}

/** A state value's key, `stage[1]`, lights the variable it belongs to, `stage`. */
const variableLink = (key: string) => varLink(base(key));

function CloseButton() {
  return (
    <button className="close" type="button" aria-label="Clear the selection" onClick={() => select(null)}>
      ×
    </button>
  );
}

function ActionBlock({ name, inline = false }: { name: string; inline?: boolean }) {
  const action = useApp((s) => s.model?.actions?.find((item) => item.name === name));
  const notTaken = useApp((s) => Boolean(s.walk?.step_takes && s.walk.step_takes[name] === false));
  const blocked = useApp((s) =>
    s.walk?.step_takes?.[name] === false ? s.walk.blocked?.find((item) => item.action === name) : undefined,
  );
  const isolate = useApp((s) => s.isolate);
  const params = action?.parameters?.length
    ? `(${action.parameters.map((item) => item.name).join(', ')})`
    : '';
  const bound = action?.parameters?.map((item) => item.name) ?? [];
  const requires = action?.card.filter((item) => item.kind === 'requires' && item.condition) || [];
  const writes = action?.card.filter((item) => item.kind === 'write') || [];
  const isFailingGuard = (span?: Source | null) =>
    Boolean(blocked?.guards.some((g) => guardMatches(g, span)));
  const rows: [string, string][] = action
    ? [
        ['reads', action.reads.join(', ') || 'nothing'],
        ['writes', action.writes.join(', ') || 'nothing'],
      ]
    : [];
  if (action?.env) rows.push(['env', 'an outside action']);
  return (
    <Section title="Action">
      <CloseButton />
      <h4>
        {name}
        {params}
      </h4>
      {notTaken && (
        <p className="hint">
          {blocked?.guards.length ? 'The step cannot take it here.' : 'The step does not reach it here.'}
        </p>
      )}
      {requires.length > 0 && (
        <ul className="code">
          {requires.map((item, i) => {
            const fails = isFailingGuard(item.condition?.span);
            return (
              <li key={i} className={fails ? 'guard-false' : undefined}>
                <TaliaCode text={`require ${item.condition?.source}`} parameters={bound} />
                {fails && <span className="guard-badge">false</span>}
              </li>
            );
          })}
        </ul>
      )}
      {writes.length > 0 && (
        <ul className="code" style={{ marginTop: 6 }}>
          {writes.map((item, i) => (
            <li key={i}>
              <TaliaCode text={item.target} parameters={bound} />{' '}
              <span className="tok-op">{item.operator}</span>{' '}
              <TaliaCode text={item.value?.source ?? ''} parameters={bound} />
            </li>
          ))}
        </ul>
      )}
      {action && <BranchCode items={action.card} bound={bound} />}
      {!inline && action && <KeyValues rows={rows} style={{ marginTop: 8 }} />}
      {!inline && (
        <div className="popover-tools">
          <button
            type="button"
            className={`btn${isolate ? ' on' : ''}`}
            aria-pressed={isolate}
            onClick={() => setIsolate(!isolate)}
          >
            {isolate ? 'Showing isolated arrows' : 'Isolate arrows'}
            <kbd aria-hidden="true">I</kbd>
          </button>
        </div>
      )}
      {action && <SourceRef source={action.source} />}
    </Section>
  );
}

const branchTitle = (label = '') =>
  label === 'else' || label.startsWith('alternative') ? label : `when ${label}`;

/** The parts of an action that sit inside a branch or run another action. */
function BranchCode({ items, bound }: { items: CardItem[]; bound: string[] }) {
  const parts = items.flatMap((item) => {
    if (item.kind === 'runs') return [item];
    if (item.kind !== 'branch') return [];
    const inner = item.items || [];
    const plainCalls = item.label?.startsWith('alternative') && inner.every((part) => part.kind === 'runs');
    return plainCalls ? inner : [item];
  });
  if (!parts.length) return null;
  return (
    <ul className="code" style={{ marginTop: 6 }}>
      {parts.map((item, i) =>
        item.kind === 'runs' ? (
          <li key={i}>
            <TaliaCode text={item.call?.source ?? ''} parameters={bound} />
          </li>
        ) : (
          <li key={i}>
            <TaliaCode text={branchTitle(item.label)} parameters={bound} />
            <ul className="code" style={{ marginLeft: 12 }}>
              {(item.items || [])
                .filter((inner) => inner.kind === 'requires' && inner.condition)
                .map((inner, j) => (
                  <li key={j}>
                    <TaliaCode text={`require ${inner.condition?.source}`} parameters={bound} />
                  </li>
                ))}
              {(item.items || [])
                .filter((inner) => inner.kind === 'write')
                .map((inner, j) => (
                  <li key={j}>
                    <TaliaCode text={inner.target} parameters={bound} />{' '}
                    <span className="tok-op">{inner.operator}</span>{' '}
                    <TaliaCode text={inner.value?.source ?? ''} parameters={bound} />
                  </li>
                ))}
            </ul>
            <BranchCode items={item.items || []} bound={bound} />
          </li>
        ),
      )}
    </ul>
  );
}

function NodeBlock({ sel }: { sel: Extract<Selection, { kind: 'node' }> }) {
  const model = useApp((s) => s.model);
  const path = useApp(currentPath);
  const index = useApp(stepIndex);
  const isolate = useApp((s) => s.isolate);
  const diagram = model?.machines.find((item) => item.state === sel.diagram);
  const edges = keptEdges(model, diagram || { edges: [] });
  // An arrow from "any state" can leave this state too, unless it ends here or keeps the value it found.
  const out = edges
    .filter(
      (edge) =>
        edge.from === sel.name || (edge.from === 'any' && !edge.preserves && edgeTarget(edge) !== sel.name),
    )
    .map((edge) => edge.action);
  const into = edges.filter((edge) => edgeTarget(edge) === sel.name).map((edge) => edge.action);
  const item = diagram?.nodes.find((candidate) => candidate.name === sel.name);
  const holders = Object.entries(path[index]?.flat || {})
    .filter(([key, value]) => base(key) === sel.diagram && value === sel.name)
    .map(([key]) => keyLabel(key, sel.diagram))
    .filter(Boolean);
  return (
    <Section title="State">
      <CloseButton />
      <h4>{sel.name}</h4>
      <KeyValues
        rows={[
          ['machine', diagram?.state || ''],
          ...(holders.length ? [['now', holders.join(', ')] as [string, string]] : []),
          ['leaves by', [...new Set(out)].join(', ') || 'nothing'],
          ['entered by', [...new Set(into)].join(', ') || 'nothing'],
        ]}
      />
      <div className="popover-tools">
        <button
          type="button"
          className={`btn${isolate ? ' on' : ''}`}
          aria-pressed={isolate}
          onClick={() => setIsolate(!isolate)}
        >
          {isolate ? 'Showing isolated arrows' : 'Isolate arrows'}
          <kbd aria-hidden="true">I</kbd>
        </button>
      </div>
      <SourceRef source={item?.source} />
      {diagram?.unchanged_by?.length ? (
        <p>
          <code>{diagram.state}</code> is unchanged by <code>{diagram.unchanged_by.join(', ')}</code>.
        </p>
      ) : null}
    </Section>
  );
}

function CellBlock({ sel }: { sel: Extract<Selection, { kind: 'cell' }> }) {
  const grid = useApp((s) => currentFacets(s).find((item) => item.facet === sel.facet)?.grid);
  const data = useApp((s) => gridSource(s)?.data);
  // A grid the server made lists no states: the server sends the states of the selected cell.
  const sent = useApp(selectedCellStates);
  const cell = grid?.cells.find((item) => item.key === sel.key);
  let details: ReactNode = null;
  if (grid && cell) {
    const flats: (Flat | undefined)[] = data
      ? cell.ids.slice(0, 6).map((id) => data.byId.get(id)?.flat)
      : Array.isArray(sent)
        ? sent.slice(0, 6)
        : [];
    const others = flats
      .map((flat) =>
        Object.entries(flat || {})
          .filter(([key]) => key !== grid.x && key !== grid.y)
          .map(([key, value]) => `${key}: ${value}`)
          .join(', '),
      )
      .filter(Boolean);
    const out = grid.links.filter((link) => link.from === cell).flatMap((link) => link.actions);
    details = (
      <>
        <p>
          {cell.count} {cell.count === 1 ? 'state' : 'states'} here.
        </p>
        {others.length > 0 && (
          <ul className="code">
            {others.map((line, i) => (
              <li key={i}>{line}</li>
            ))}
          </ul>
        )}
        {cell.count > 6 && <p>and {cell.count - 6} more.</p>}
        {out.length > 0 && (
          <p>
            Steps out: <code>{[...new Set(out)].join(', ')}</code>.
          </p>
        )}
      </>
    );
  }
  return (
    <Section title="Cell">
      <CloseButton />
      <KeyValues rows={Object.entries(sel.values)} hover={variableLink} />
      {details}
    </Section>
  );
}

/** The lines of a check as the model says it, or a fixed line for the check Talia adds itself. */
export function CheckText({ job }: { job: Job }) {
  const property = useApp((s) => s.model?.properties.find((item) => item.name === job.property));
  const state = useApp((s) => s.model?.state);
  const body = property?.body;
  if (job.property === '<structural>') {
    return (
      <>
        <p>
          Every state variable stays inside its declared type and range, and the model never stops in a state
          where no action can run, unless the spec allows a deadlock.
        </p>
        <ClaimCompact job={job} state={state} />
      </>
    );
  }
  if (!body) {
    return property || job.trace?.steps.length ? <ClaimCompact job={job} property={property} /> : null;
  }
  // Later lines keep the file's indentation, so take off what the first line's column already took off.
  const indent = (body.span?.column ?? 1) - 1;
  const lines = body.source.split('\n').map((line, i) => {
    const kept = i === 0 ? line : line.replace(new RegExp(`^ {0,${indent}}`), '');
    const text = kept.trimStart();
    return { text, depth: kept.length - text.length };
  });
  // A long line wraps under its own start, a little further in, so that it does not read as a new line.
  return (
    <>
      <ul className="code">
        {lines.map((line, i) => (
          <li key={i} style={{ paddingLeft: `${line.depth + 2}ch`, textIndent: '-2ch' }}>
            <TaliaCode text={line.text} />
          </li>
        ))}
      </ul>
      <ClaimCompact job={job} property={property} />
    </>
  );
}

function JobBlock({ job }: { job: Job }) {
  const report = useApp(currentReport);
  // The trace card's title names the check and its result, and the left panel shows its text. This holds the rest.
  const several = new Set(report?.jobs.map((item) => item.scenario)).size > 1;
  const rows: [string, string][] = [];
  if (several) rows.push(['scenario', job.scenario || '']);
  if (job.expected && job.expected !== 'Holds') {
    rows.push(['expected', job.expected], ['actual', job.actual]);
  }
  if (several && job.states != null) rows.push(['states', count(job.states)]);
  if (job.engine && job.engine !== 'native') rows.push(['engine', job.engine]);
  const diagnosis = job.diagnosis;
  const deadlock = diagnosis?.kind === 'deadlock_like_end';
  const said =
    rows.length ||
    job.error ||
    job.view?.conditional ||
    diagnosis ||
    job.depends_on?.length ||
    job.dependency_note;
  if (!said) return null;
  return (
    <Section title="Check">
      {rows.length > 0 && <KeyValues rows={rows} />}
      {job.error && <p className="bad-text">{job.error}</p>}
      {job.view?.conditional && (
        <>
          <p className={job.view.accepted ? undefined : 'bad-text'}>
            {job.view.conditional}
            {job.view.reason ? `: ${job.view.reason}` : ''}
          </p>
          {!job.view.accepted && (
            <p>
              To accept it, run <code>talia check --unverified-view --json</code> and open its result with{' '}
              <code>talia serve --report</code>.
            </p>
          )}
        </>
      )}
      {deadlock && (
        <p>The run stops because no action is enabled; this is a deadlock-like end, not a fairness gap.</p>
      )}
      {diagnosis && !deadlock && !diagnosis.actions.length && (
        <p>No ignored enabled action was identified in the repeating run.</p>
      )}
      {diagnosis?.loop_actions?.length ? (
        <p>
          The repeating loop takes <code>{diagnosis.loop_actions.join(', ')}</code>.
        </p>
      ) : null}
      {diagnosis &&
        !deadlock &&
        diagnosis.actions.map((action, i) => {
          const env = action.env ? ' (environment action)' : '';
          return (
            <p key={i}>
              <code>{actionName(action)}</code>
              {env}
              {action.enabled_pattern === 'no_change' ? (
                <>
                  {` is enabled from step ${action.from_step ?? 0}, but its step changes no state there; fairness does not count such a step, so no fairness on `}
                  <code>{action.name}</code> rules this run out
                </>
              ) : action.enabled_pattern === 'step_cannot_take' ? (
                <>
                  {` ${action.own_guard === false ? 'is enabled' : 'is enabled by its own guard'} ${diagnosis.loop_actions?.length ? 'at' : 'from'} step ${action.from_step ?? 0}, but the step cannot take `}
                  <code>{actionName(action)}</code>
                  {action.step_calls === false
                    ? ' there (the step never calls '
                    : ' there (a guard on the way to '}
                  <code>{actionName(action)}</code>
                  {action.step_calls === false ? '); ' : ' is false); '}
                  <code>{action.clause}</code> counts only steps that the step can take, so it does not rule
                  this run out
                </>
              ) : action.enabled_pattern === 'continuous' ? (
                <>
                  {` stays enabled from step ${action.from_step} and never happens; `}
                  <code>{action.suggested_fairness}</code> would rule this run out
                </>
              ) : (
                <>
                  {' is enabled infinitely often; only '}
                  <code>{action.suggested_fairness}</code> would rule this run out
                </>
              )}
            </p>
          );
        })}
      {diagnosis?.actions.some((action) => action.env) && (
        <p>Making an environment action fair is an assumption about the environment.</p>
      )}
      {(job.depends_on || []).map((item, i) => (
        <p key={i}>
          Holds only because of <code>{item.text}</code>
          {item.meaning ? `: ${item.meaning}` : ''} (
          <code>
            {basename(item.source.file)}:{item.source.line}
          </code>
          ).
        </p>
      ))}
      {job.dependency_note && <p>{job.dependency_note}</p>}
    </Section>
  );
}

function CompareBlock({ run }: { run: Run }) {
  const runs = useApp((s) => s.runs);
  const earlier = [...runs].reverse().find((item) => item.id < run.id && item.scope === run.scope);
  if (!earlier) return null;
  const before = reportCounts(earlier.report);
  const after = reportCounts(run.report);
  const lines: string[] = [];
  if (before && after && before.states !== after.states) {
    const diff = after.states - before.states;
    lines.push(
      `${diff > 0 ? '+' : ''}${count(diff)} states (${count(before.states)} to ${count(after.states)})`,
    );
  }
  for (const job of run.report.jobs) {
    const old = earlier.report.jobs.find(
      (item) => item.property === job.property && item.scenario === job.scenario,
    );
    if (!old) lines.push(`${jobName(job)}: new, ${job.actual}`);
    else if (old.actual !== job.actual) lines.push(`${jobName(job)}: ${old.actual} to ${job.actual}`);
  }
  for (const job of earlier.report.jobs) {
    if (!run.report.jobs.some((item) => item.property === job.property && item.scenario === job.scenario)) {
      lines.push(`${jobName(job)}: removed`);
    }
  }
  return (
    <Section title={`Compared with #${earlier.id}`}>
      {lines.length === 0 ? (
        <p>The same results.</p>
      ) : (
        <ul className="code">
          {lines.map((line, i) => (
            <li key={i}>{line}</li>
          ))}
        </ul>
      )}
    </Section>
  );
}

/** What the popover shows for the selection. */
export function SelectionDetails() {
  const sel = useApp((s) => s.selection);
  if (sel?.kind === 'action') return <ActionBlock name={sel.name} />;
  if (sel?.kind === 'node') return <NodeBlock sel={sel} />;
  if (sel?.kind === 'cell') return <CellBlock sel={sel} />;
  return null;
}

/** Compact inline action rules (`require` and `next` writes) for the action that produced the active trace step. */
function StepActionBlock({ name, label }: { name: string; label: string }) {
  const action = useApp((s) => s.model?.actions?.find((item) => item.name === name));
  if (!action) return null;
  const bound = action.parameters?.map((item) => item.name) ?? [];
  const requires = action.card.filter((item) => item.kind === 'requires' && item.condition);
  const writes = action.card.filter((item) => item.kind === 'write');
  const hasBranches = action.card.some((item) => item.kind === 'branch' || item.kind === 'runs');
  if (!requires.length && !writes.length && !hasBranches) return null;
  return (
    <Section title={`Action: ${label}`}>
      {requires.length > 0 && (
        <ul className="code">
          {requires.map((item, i) => (
            <li key={i}>
              <TaliaCode text={`require ${item.condition?.source}`} parameters={bound} />
            </li>
          ))}
        </ul>
      )}
      {writes.length > 0 && (
        <ul className="code" style={{ marginTop: requires.length ? 6 : 0 }}>
          {writes.map((item, i) => (
            <li key={i}>
              <TaliaCode text={item.target} parameters={bound} />{' '}
              <span className="tok-op">{item.operator}</span>{' '}
              <TaliaCode text={item.value?.source ?? ''} parameters={bound} />
            </li>
          ))}
        </ul>
      )}
      <BranchCode items={action.card} bound={bound} />
      <SourceRef source={action.source} style={{ marginTop: 6 }} />
    </Section>
  );
}

function Follow({ kind, name }: Subject) {
  return (
    <button
      type="button"
      data-links={subjectLink({ kind, name })}
      className="inspect-name"
      onClick={() => inspect({ kind, name })}
    >
      {name}
    </button>
  );
}

function SubjectDetails({ subject, path, active }: { subject: Subject; path: PathStep[]; active: number }) {
  const model = useApp((s) => s.model);
  const { name, kind } = subject;
  if (!model) return null;
  if (kind === 'action') return <ActionBlock name={name} inline />;
  if (kind === 'variable') {
    const type = model.state?.find((v) => v.name === name)?.type;
    const writers = model.actions.filter((a) => a.writes.includes(name));
    const readers = model.actions.filter((a) => a.reads.includes(name));
    const checks = model.properties.filter((p) => p.reads.includes(name));
    const changed = path
      .slice(0, active + 1)
      .findLastIndex((s) => s.action && s.changes.some((c) => base(c.path) === name));
    return (
      <Section title={writers.length ? 'State variable' : 'Initial input'}>
        <CloseButton />
        <h4>
          {name}
          {type && <span className="inspect-type"> {type}</span>}
        </h4>
        {changed > 0 && (
          <button type="button" className="source-ref" onClick={() => void goToStep(changed)}>
            Last changed at step {changed} · {path[changed]?.label}
          </button>
        )}
        {writers.length > 0 && (
          <p>
            Written by{' '}
            {writers.map((a) => (
              <Follow key={a.name} kind="action" name={a.name} />
            ))}
          </p>
        )}
        {readers.length > 0 && (
          <p>
            Read by{' '}
            {readers.map((a) => (
              <Follow key={a.name} kind="action" name={a.name} />
            ))}
          </p>
        )}
        {checks.length > 0 && (
          <p>
            Checks{' '}
            {checks.map((p) => (
              <Follow key={p.name} kind="property" name={p.name} />
            ))}
          </p>
        )}
      </Section>
    );
  }
  const check = model.properties.find((p) => p.name === name);
  if (!check) return null;
  return (
    <Section title={check.kind}>
      <h4>{name}</h4>
      {check.body && (
        <div className="code inspect-rule">
          <TaliaCode text={check.body.source} />
        </div>
      )}
      {active < 0 && check.reads.length > 0 && (
        <p>
          Reads{' '}
          {check.reads.map((v) => (
            <Follow key={v} kind="variable" name={v} />
          ))}
        </p>
      )}
      <SourceRef source={check.source} />
    </Section>
  );
}

export function Details() {
  const path = useApp(currentPath);
  const active = useApp(stepIndex);
  const job = useApp(currentJob);
  const report = useApp(currentReport);
  const run = useApp(currentRun);
  const walking = useApp((s) => Boolean(s.walk));
  const failing = useApp((s) => stepFails(s, stepIndex(s)));
  const grid = useApp(currentGrid);
  const model = useApp((s) => s.model);
  const overview = useApp((s) => s.views.some((v) => v.kind === 'overview'));
  const gen = useApp((s) => s.gen);
  const subject = useApp(
    useShallow((s) => (overview && !(s.selection && s.anchor) ? subjectOf(s) : undefined)),
  );
  const inspector = useRef<HTMLDivElement>(null);
  const focus = subject && subjectLink(subject);
  useEffect(() => {
    if (focus && inspector.current?.parentElement) inspector.current.parentElement.scrollTop = 0;
  }, [focus]);
  const check =
    subject?.kind === 'property' ? model?.properties.find((p) => p.name === subject.name) : undefined;
  const action = subject?.kind === 'action' ? model?.actions.find((a) => a.name === subject.name) : undefined;
  const relevant = new Set(
    subject?.kind === 'variable'
      ? [subject.name]
      : (check?.reads ?? [...(action?.writes ?? []), ...(action?.reads ?? [])]),
  );
  const [changedOnly, setChangedOnly] = useState(false);
  const [pinned, setPinned] = useState<Set<string>>(() => new Set());
  const here = path[active];
  const prevFlat = active > 0 ? path[active - 1]?.flat : undefined;
  const warnings = report?.warnings || [];
  const diff = here ? computeStepDiff(prevFlat, here.flat) : { rows: [], changedCount: 0 };
  const togglePin = (key: string) => {
    setPinned((cur) => {
      const next = new Set(cur);
      if (next.has(key)) next.delete(key);
      else next.add(key);
      return next;
    });
  };
  const sortedRows = [...diff.rows].sort((a, b) => {
    const pa = pinned.has(a.key) ? 0 : 1;
    const pb = pinned.has(b.key) ? 0 : 1;
    return pa - pb || Number(relevant.has(base(b.key))) - Number(relevant.has(base(a.key)));
  });
  const canFilterChanged = active > 0 && diff.changedCount > 0;
  const visibleRows =
    changedOnly && canFilterChanged
      ? sortedRows.filter((row) => row.kind !== 'same' || pinned.has(row.key))
      : sortedRows;
  const compare = run && !walking ? <CompareBlock run={run} /> : null;
  return (
    <div id="inspector" ref={inspector}>
      {subject && (
        <SubjectDetails
          subject={subject}
          path={path}
          active={run && run.gen !== gen && !walking ? -1 : active}
        />
      )}
      {here && (
        <section>
          <div className="state-head">
            <h3>State at step {active}</h3>
            <div className="state-tools">
              {canFilterChanged && (
                <button
                  type="button"
                  className={`mini-toggle${changedOnly ? ' on' : ''}`}
                  aria-pressed={changedOnly}
                  title="Show only changed and pinned variables"
                  onClick={() => setChangedOnly((v) => !v)}
                >
                  Changed ({diff.changedCount})
                </button>
              )}
              {pinned.size > 0 && (
                <button
                  type="button"
                  className="mini-toggle"
                  title="Unpin all variables"
                  onClick={() => setPinned(new Set())}
                >
                  Unpin ({pinned.size})
                </button>
              )}
            </div>
          </div>
          <KeyValues
            diffRows={visibleRows}
            bad={failing}
            pinned={pinned}
            onPin={togglePin}
            onInspect={overview ? (name) => inspect({ kind: 'variable', name }) : undefined}
            hover={variableLink}
          />
        </section>
      )}
      {here && active > 0 && here.action && here.action !== action?.name && (
        <StepActionBlock name={here.action} label={here.label} />
      )}
      {job && !walking && <JobBlock job={job} />}
      {warnings.length > 0 && !walking && (
        <Section title="Warnings">
          {warnings.map((item, i) => (
            <p key={i}>{typeof item === 'string' ? item : item.message || JSON.stringify(item)}</p>
          ))}
        </Section>
      )}
      {compare}
      {grid && grid.inside > 0 && (
        <Section>
          <p className="hint">
            {count(grid.inside)} of {count(grid.steps)} steps stay inside a cell.
          </p>
        </Section>
      )}
      {!here && model && !subject && (
        <Section>
          <p className="hint">Select a state, an arrow or a cell on the canvas, or a check in the rail.</p>
        </Section>
      )}
    </div>
  );
}
