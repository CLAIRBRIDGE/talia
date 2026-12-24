import { useId, useState } from 'react';
import { formatValue } from '../format';
import { joinLinks, varLink } from '../hover';
import { type CanvasFields, currentReport, goToStep, selectJob, stepIndex, useApp, viewId } from '../store';
import {
  type ClaimOutcome,
  type ClaimTone,
  classifyJob,
  selectClaimOutcome,
  temporalPartsSummary,
  traceTitle,
} from '../temporal';
import type { Job, Property, StateVariable, Trace, TraceStep } from '../types';
import type { CanvasContent } from './Machines';
import { TaliaCode } from './TaliaCode';

const RAIL_W = 540;
const RAIL_H = 92;
const MONO_CH = 6.9;
const CLAIM_GAP = 44;

function toneStroke(tone: ClaimTone): { stroke: string; fill: string } {
  if (tone === 'bad') return { stroke: 'var(--violation)', fill: 'var(--violation-soft)' };
  if (tone === 'ok') return { stroke: 'var(--holds)', fill: 'var(--holds-soft)' };
  return { stroke: 'var(--ink-2)', fill: 'var(--surface)' };
}

function stepFullLabel(step: TraceStep): string {
  if (step.initial || step.index === 0) return 'init';
  const args = step.action.arguments?.map((a) => formatValue(a.value)).join(', ');
  return args ? `${step.action.name}(${args})` : step.action.name;
}

function stepShortLabel(step: TraceStep): string {
  if (step.initial || step.index === 0) return 'init';
  const args = step.action.arguments?.map((a) => formatValue(a.value)).join(',');
  const full = args ? `${step.action.name}(${args})` : step.action.name;
  return full.length > 14 ? `${full.slice(0, 13)}…` : full;
}

type TraceSlot = { kind: 'step'; step: TraceStep } | { kind: 'gap' };

function pickTraceSlots(trace: Trace): TraceSlot[] {
  const steps = trace.steps;
  if (steps.length <= 6) return steps.map((step) => ({ kind: 'step', step }));
  const keep = new Set<number>([0, steps.length - 2, steps.length - 1]);
  if (trace.end && trace.end.step >= 0 && trace.end.step < steps.length) {
    keep.add(trace.end.step);
    if (trace.end.step + 1 < steps.length) keep.add(trace.end.step + 1);
  } else {
    keep.add(1);
  }
  const indices = [...keep].sort((a, b) => a - b);
  const out: TraceSlot[] = [];
  for (let i = 0; i < indices.length; i++) {
    const idx = indices[i] as number;
    if (i > 0 && idx > (indices[i - 1] as number) + 1) out.push({ kind: 'gap' });
    const step = steps[idx];
    if (step) out.push({ kind: 'step', step });
  }
  return out;
}

function stateDeclText(sv: StateVariable): string {
  const label = sv.domain ? `${sv.name}[${sv.domain}]` : sv.name;
  return sv.type ? `${label}: ${sv.type}` : label;
}

function wrapExpr(text: string, maxChars = 76): string[] {
  if (!text) return [];
  const collapsed = text.replace(/\s+/g, ' ').trim();
  if (collapsed.length <= maxChars) return [collapsed];
  const words = collapsed.split(' ');
  const lines: string[] = [];
  let cur = '';
  for (const w of words) {
    if (!cur) cur = w;
    else if (cur.length + 1 + w.length <= maxChars) cur = `${cur} ${w}`;
    else {
      lines.push(cur);
      cur = w;
    }
  }
  if (cur) lines.push(cur);
  return lines;
}

/** Real trace-bound diagram drawn strictly from `job.trace`. Supports finite traces, loops (including self-loop on the last step), and stuttering at `end.step`. */
function RealTraceSvg({
  trace,
  tone,
  markerId,
  activeStep = -1,
  jobIndex,
  width,
  y = 0,
}: {
  trace: Trace;
  tone: ClaimTone;
  markerId: string;
  activeStep?: number;
  jobIndex?: number | null;
  width?: number;
  y?: number;
}) {
  const slots = pickTraceSlots(trace);
  const railX = width && width > RAIL_W ? Math.round((width - RAIL_W) / 2) : 0;
  const { stroke: accent, fill: accentSoft } = toneStroke(tone);
  const padL = 48;
  const padR = trace.end ? 92 : 48;
  const span = Math.max(1, slots.length - 1);
  const xOf = (i: number) =>
    slots.length === 1 ? Math.round(RAIL_W / 2) : Math.round(padL + ((RAIL_W - padL - padR) * i) / span);
  const loopTarget = trace.end?.kind === 'loop' ? trace.end.step : null;
  const stutterTarget = trace.end?.kind === 'stuttering' ? trace.end.step : null;
  const loopStartSlot =
    loopTarget != null ? slots.findIndex((s) => s.kind === 'step' && s.step.index === loopTarget) : -1;
  const stutterSlot =
    stutterTarget != null ? slots.findIndex((s) => s.kind === 'step' && s.step.index === stutterTarget) : -1;
  const lastSlot = slots.length - 1;
  const lastStep = trace.steps[trace.steps.length - 1];

  const onStepClick = (stepIdx: number) => {
    if (jobIndex != null) selectJob(jobIndex);
    void goToStep(stepIdx);
  };

  return (
    <g transform={`translate(${railX}, ${y})`}>
      <defs>
        <marker
          id={markerId}
          viewBox="0 0 10 10"
          refX="8.4"
          refY="5"
          markerWidth="6"
          markerHeight="6"
          orient="auto-start-reverse"
        >
          <path d="M 0.8 1.5 L 9.2 5 L 0.8 8.5 L 2.8 5 z" fill={accent} />
        </marker>
      </defs>

      {slots.map((slot, i) => {
        if (i === 0) return null;
        const prev = slots[i - 1];
        const x1 = xOf(i - 1);
        const x2 = xOf(i);
        const isGap = slot.kind === 'gap' || prev?.kind === 'gap';
        const inLoop = loopTarget != null && slot.kind === 'step' && slot.step.index > loopTarget;
        return (
          <line
            key={`seg-${i}`}
            x1={x1 + (prev?.kind === 'gap' ? 10 : 8)}
            y1="40"
            x2={x2 - (slot.kind === 'gap' ? 10 : 9)}
            y2="40"
            stroke={inLoop ? accent : 'var(--rule-strong)'}
            strokeWidth={inLoop ? 1.3 : 1.05}
            strokeDasharray={isGap ? '3 3' : undefined}
          />
        );
      })}

      {/* Back-edge loop to an earlier step */}
      {loopStartSlot >= 0 && lastSlot > loopStartSlot && (
        <>
          <path
            d={`M ${xOf(lastSlot)} 49 C ${xOf(lastSlot)} 86, ${xOf(loopStartSlot)} 86, ${xOf(loopStartSlot)} 50`}
            fill="none"
            stroke={accent}
            strokeWidth="1.25"
            markerEnd={`url(#${markerId})`}
          />
          <text
            x={Math.round((xOf(loopStartSlot) + xOf(lastSlot)) / 2)}
            y="88"
            textAnchor="middle"
            fill={accent}
            fontSize="9.5"
            fontFamily="var(--mono)"
          >
            {`↺ loops to step ${loopTarget}`}
          </text>
        </>
      )}

      {/* Self-loop when `trace.end.step` is the last step itself */}
      {loopStartSlot >= 0 && lastSlot === loopStartSlot && (
        <>
          <path
            d={`M ${xOf(lastSlot) + 7} 34 C ${xOf(lastSlot) + 40} 12, ${xOf(lastSlot) + 48} 66, ${xOf(lastSlot) + 9} 46`}
            fill="none"
            stroke={accent}
            strokeWidth="1.25"
            markerEnd={`url(#${markerId})`}
          />
          <text
            x={xOf(lastSlot) + 34}
            y="14"
            textAnchor="middle"
            fill={accent}
            fontSize="9.5"
            fontFamily="var(--mono)"
          >
            {`↺ loops to step ${loopTarget}`}
          </text>
        </>
      )}

      {/* Stutter loop anchored at the exact `end.step` slot */}
      {stutterSlot >= 0 && (
        <>
          <path
            d={`M ${xOf(stutterSlot) + 7} 34 C ${xOf(stutterSlot) + 40} 12, ${xOf(stutterSlot) + 48} 66, ${xOf(stutterSlot) + 9} 46`}
            fill="none"
            stroke={accent}
            strokeWidth="1.25"
            markerEnd={`url(#${markerId})`}
          />
          <text
            x={xOf(stutterSlot) + 36}
            y="14"
            textAnchor="middle"
            fill={accent}
            fontSize="9.5"
            fontFamily="var(--mono)"
          >
            {`↺ stutters from step ${stutterTarget}`}
          </text>
        </>
      )}

      {slots.map((slot, i) => {
        const cx = xOf(i);
        if (slot.kind === 'gap') {
          return (
            <text
              key={`gap-${i}`}
              x={cx}
              y="44"
              textAnchor="middle"
              fill="var(--muted)"
              fontSize="12"
              fontFamily="var(--mono)"
            >
              …
            </text>
          );
        }
        const st = slot.step;
        const isLast = st.index === lastStep?.index;
        const isEndNode =
          (loopTarget != null && st.index === loopTarget) ||
          (stutterTarget != null && st.index === stutterTarget);
        const isCurrent = st.index === activeStep;
        const highlight = isLast || isEndNode;
        const label = stepShortLabel(st);
        return (
          <g
            key={`step-${st.index}`}
            style={{ cursor: 'pointer' }}
            onClick={(e) => {
              e.stopPropagation();
              onStepClick(st.index);
            }}
          >
            <title>{`Step ${st.index}: ${stepFullLabel(st)} (click to jump)`}</title>
            <rect x={cx - 38} y={6} width={76} height={68} rx={6} fill="transparent" />
            {isCurrent && (
              <circle
                cx={cx}
                cy="40"
                r="11.5"
                fill="none"
                stroke="var(--mark-ink)"
                strokeWidth="1.4"
                strokeDasharray="2.5 2"
              />
            )}
            <circle
              cx={cx}
              cy="40"
              r={highlight ? 7.5 : 6}
              fill={highlight ? accentSoft : 'var(--paper)'}
              stroke={highlight ? accent : 'var(--ink-2)'}
              strokeWidth={highlight ? 1.6 : 1.2}
            />
            <text
              x={cx}
              y="20"
              textAnchor="middle"
              fill={highlight ? accent : 'var(--muted)'}
              fontSize="10.5"
              fontWeight={highlight || isCurrent ? '600' : '400'}
              fontFamily="var(--mono)"
            >
              {st.index}
            </text>
            <text
              x={cx}
              y="65"
              textAnchor="middle"
              fill={highlight ? accent : 'var(--ink-2)'}
              fontSize="10.5"
              fontWeight={highlight ? '600' : '400'}
              fontFamily="var(--mono)"
            >
              {label}
            </text>
          </g>
        );
      })}
    </g>
  );
}

type CanvasClaim = {
  key: string;
  name: string;
  kindText: string;
  outcome: ClaimOutcome;
  reads: string[];
  lines: string[];
  partsLine: string;
};

function statusDisplay(outcome: ClaimOutcome): string {
  if (!outcome.scenario) return outcome.statusText;
  return outcome.statusText.includes('(')
    ? `${outcome.statusText}, ${outcome.scenario}`
    : `${outcome.statusText} (${outcome.scenario})`;
}

function measureClaim(claim: CanvasClaim): { w: number; h: number } {
  const headerLen =
    claim.name.length +
    claim.kindText.length +
    statusDisplay(claim.outcome).length +
    (claim.outcome.mark ? 2 : 0) +
    8;
  const headerW = headerLen * 7.8;
  const partsW = claim.partsLine ? claim.partsLine.length * MONO_CH + 16 : 0;
  const linesW = Math.max(0, ...claim.lines.map((l) => l.length * MONO_CH + 16));
  const traceW = claim.outcome.trace ? RAIL_W : 0;

  let h = 24;
  if (claim.partsLine) h += 18;
  if (claim.outcome.trace) {
    h += 10 + RAIL_H + 6;
  }
  if (claim.lines.length) {
    h += 8 + claim.lines.length * 18;
  }
  return { w: Math.max(360, headerW, partsW, linesW, traceW), h };
}

function CanvasClaimBlock({ claim, y, width }: { claim: CanvasClaim; y: number; width: number }) {
  const rawId = useId();
  const markerId = `wb-cl-${rawId.replace(/[^a-zA-Z0-9_-]/g, '')}`;
  const links = joinLinks(...claim.reads.map(varLink));
  const { outcome } = claim;
  const statusFill =
    outcome.tone === 'ok' ? 'var(--holds)' : outcome.tone === 'bad' ? 'var(--violation)' : 'var(--muted)';
  let cursorY = 24;
  const partsY = claim.partsLine ? cursorY + 14 : 0;
  if (claim.partsLine) cursorY += 18;
  const traceY = claim.outcome.trace ? cursorY + 10 : 0;
  if (claim.outcome.trace) cursorY += 10 + RAIL_H + 6;
  const linesY = cursorY + 14;

  return (
    <g
      className="temporal-canvas"
      transform={`translate(0, ${y})`}
      data-links={links}
      style={outcome.jobIndex != null ? { cursor: 'pointer' } : undefined}
      onClick={outcome.jobIndex != null ? () => selectJob(outcome.jobIndex as number) : undefined}
    >
      <text x={0} y={16} className="m-title">
        {outcome.mark && <tspan fill={statusFill}>{`${outcome.mark} `}</tspan>}
        <tspan>{claim.name}</tspan>
        <tspan dx="12" className="m-sub m-enum">
          {claim.kindText}
        </tspan>
        <tspan dx="12" fill={statusFill} fontWeight="400" fontSize="11.5" fontFamily="var(--sans)">
          {statusDisplay(outcome)}
        </tspan>
      </text>

      {claim.partsLine && (
        <text x={0} y={partsY} fontSize="11" fontFamily="var(--mono)" fill="var(--code-type)">
          {claim.partsLine}
        </text>
      )}

      {outcome.trace && (
        <RealTraceSvg
          trace={outcome.trace}
          tone={outcome.tone}
          markerId={markerId}
          jobIndex={outcome.jobIndex}
          width={width}
          y={traceY}
        />
      )}

      {claim.lines.map((line, i) => (
        <text key={i} x={0} y={linesY + i * 18} fontSize="11.5" fontFamily="var(--mono)" fill="var(--ink-2)">
          {line}
        </text>
      ))}
    </g>
  );
}

/** Opt-in draggable canvas region (`Add view -> Claims`) showing real verdicts, server AST parts, declared state, and real traces. */
export function claimsContent(s: CanvasFields): CanvasContent {
  const id = viewId(s, 'claims');
  const model = s.model;
  if (!id || !model) return { box: null };

  const report = currentReport(s);
  const claims: CanvasClaim[] = [];

  if (model.state?.length) {
    const outcome = selectClaimOutcome(report, s.reportId, false, '<structural>', s.scenario);
    claims.push({
      key: 'claim:<structural>',
      name: 'types and ranges',
      kindText: 'structural',
      outcome,
      reads: model.state.map((sv) => sv.name),
      lines: model.state.map(stateDeclText),
      partsLine: '',
    });
  }

  for (const property of model.properties) {
    const outcome = selectClaimOutcome(report, s.reportId, false, property.name, s.scenario);
    const partsLine = property.kind === 'temporal' ? temporalPartsSummary(property) : '';
    const lines = property.body?.source ? wrapExpr(property.body.source, 76) : [];
    claims.push({
      key: `claim:${property.name}`,
      name: property.name,
      kindText: property.kind,
      outcome,
      reads: property.reads,
      lines,
      partsLine,
    });
  }

  if (!claims.length) return { box: null };

  const measured = claims.map((claim) => ({ claim, box: measureClaim(claim) }));
  const regionW = Math.round(Math.max(RAIL_W, ...measured.map((m) => m.box.w)));

  let top = 0;
  const body = measured.map(({ claim, box }) => {
    const y = top;
    top += box.h + CLAIM_GAP;
    return <CanvasClaimBlock key={claim.key} claim={claim} y={y} width={regionW} />;
  });

  return {
    box: { w: regionW + 32, h: top - CLAIM_GAP },
    body: (
      <>
        <g className="temporal-region">{body}</g>
        <g
          className="sg-pick"
          data-remove-view={id}
          tabIndex={0}
          role="button"
          aria-label="Remove the claims sheet"
        >
          <title>Remove the claims sheet</title>
          <rect x={regionW} y={-4} width={28} height={28} rx={5} />
          <path d={`M${regionW + 9.5},5.5l9,9m0,-9l-9,9`} className="sg-caret" />
        </g>
      </>
    ),
  };
}

/** Full-width clickable vertical trace ladder for the left rail (native HTML buttons, 28px+ hit targets, 12px mono). */
function RailTraceLadder({
  trace,
  tone,
  actual,
  activeStep,
}: {
  trace: Trace;
  tone: ClaimTone;
  actual: string | null | undefined;
  activeStep: number;
}) {
  const [expanded, setExpanded] = useState(false);
  const steps = trace.steps;
  const slots: TraceSlot[] =
    expanded || steps.length <= 8 ? steps.map((step) => ({ kind: 'step', step })) : pickTraceSlots(trace);
  const loopTarget = trace.end?.kind === 'loop' ? trace.end.step : null;
  const stutterAt = trace.end?.kind === 'stuttering' ? trace.end.step : null;
  const lastIndex = steps[steps.length - 1]?.index ?? -1;
  const toneClass = tone === 'ok' ? ' ok' : tone === 'neutral' ? ' neutral' : '';
  const hiddenCount = steps.length - slots.filter((s) => s.kind === 'step').length;

  return (
    <div className="rail-trace">
      {slots.map((slot, i) => {
        if (slot.kind === 'gap') {
          return (
            <button
              key={`gap-${i}`}
              type="button"
              className="rail-step-more"
              onClick={() => setExpanded(true)}
            >
              <span>…</span>
              <span>{`show all ${steps.length} steps (+${hiddenCount} hidden)`}</span>
            </button>
          );
        }
        const st = slot.step;
        const isFirst = i === 0;
        const isLast = i === slots.length - 1 && !trace.end;
        const isEndStep = st.index === lastIndex;
        const isLoopStart = loopTarget != null && st.index === loopTarget;
        const inLoop = loopTarget != null && st.index >= loopTarget;
        const accent = isEndStep || isLoopStart;
        const tag =
          isLoopStart && isEndStep
            ? 'loop'
            : isLoopStart
              ? 'loop start'
              : isEndStep && (actual === 'Counterexample' || actual === 'Deadlock')
                ? actual === 'Deadlock'
                  ? 'deadlock'
                  : 'fails'
                : isEndStep && actual === 'Witness'
                  ? 'witness'
                  : '';
        const cls = [
          'rail-step',
          isFirst ? 'first' : '',
          isLast ? 'last' : '',
          inLoop ? 'in-loop' : '',
          accent ? 'accent' : '',
          toneClass.trim(),
        ]
          .filter(Boolean)
          .join(' ');
        const full = stepFullLabel(st);
        return (
          <button
            key={`step-${st.index}`}
            type="button"
            className={cls}
            aria-current={st.index === activeStep ? 'true' : undefined}
            title={`Step ${st.index}: ${full}`}
            onClick={() => {
              void goToStep(st.index);
            }}
          >
            <span className="rail-step-rail" aria-hidden="true">
              <span className="rail-step-dot" />
            </span>
            <span className="rail-step-idx">{st.index}</span>
            <span className="rail-step-label">{full}</span>
            {tag && <span className="rail-step-tag">{tag}</span>}
          </button>
        );
      })}
      {loopTarget != null && (
        <button
          type="button"
          className={`rail-step-loop${toneClass}`}
          onClick={() => {
            void goToStep(loopTarget);
          }}
        >
          <span>↺</span>
          <span>{`loops back to step ${loopTarget}`}</span>
        </button>
      )}
      {stutterAt != null && (
        <button
          type="button"
          className={`rail-step-loop${toneClass}`}
          onClick={() => {
            void goToStep(stutterAt);
          }}
        >
          <span>↺</span>
          <span>{`stutters from step ${stutterAt}`}</span>
        </button>
      )}
    </div>
  );
}

/** Rail summary for the selected check: real clickable trace ladder when `job.trace` exists, declared state for `<structural>`, or AST temporal parts from server. */
export function ClaimCompact({
  job,
  property,
  state,
}: {
  job: Job;
  property?: Property;
  state?: StateVariable[];
}) {
  const reportId = useApp((s) => s.reportId);
  const acceptViews = useApp((s) => s.acceptViews);
  const activeStep = useApp(stepIndex);
  const outcome = classifyJob(job, reportId, acceptViews, true, null);

  if (outcome.trace) {
    const head = traceTitle(job.actual, outcome.trace);
    return (
      <div className="temporal-diagram" aria-label={head}>
        <div className="temporal-head">
          <span>{head}</span>
        </div>
        <RailTraceLadder
          trace={outcome.trace}
          tone={outcome.tone}
          actual={job.actual}
          activeStep={activeStep}
        />
      </div>
    );
  }

  if (!property && state?.length) {
    const list = (
      <ul className="rail-state-list">
        {state.map((sv) => (
          <li key={sv.name}>
            <TaliaCode text={stateDeclText(sv)} />
          </li>
        ))}
      </ul>
    );
    return state.length > 8 ? (
      <details className="temporal-diagram rail-declarations">
        <summary>Declared state · {state.length}</summary>
        {list}
      </details>
    ) : (
      <section className="temporal-diagram" aria-label="Declared state">
        <div className="temporal-head">Declared state</div>
        {list}
      </section>
    );
  }

  if (property?.kind === 'temporal' && property.parts?.length) {
    return (
      <div className="temporal-diagram" aria-label="Temporal structure">
        <div className="temporal-head">
          <span>{temporalPartsSummary(property)}</span>
        </div>
      </div>
    );
  }

  return null;
}
