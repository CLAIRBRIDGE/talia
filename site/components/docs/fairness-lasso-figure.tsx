function StealthArrow({ id, color = 'var(--ink-2)' }: { id: string; color?: string }) {
  return (
    <marker id={id} viewBox="0 0 8 6" refX="7.2" refY="3" markerWidth="7" markerHeight="5.5" orient="auto">
      <path d="M0 0.4 L7.4 3 L0 5.6 L1.9 3 Z" fill={color} />
    </marker>
  );
}

const widths = [640, 340] as const;

function visibility(width: number) {
  return width === 340 ? 'block w-full sm:hidden' : 'hidden w-full sm:block';
}

type TracePoint = { state: string; via?: string; enabled?: boolean };

function TraceStrip({
  id,
  points,
  end,
  violation = false,
}: {
  id: string;
  points: TracePoint[];
  end: string;
  violation?: boolean;
}) {
  const color = violation ? 'var(--violation)' : 'var(--ink-2)';
  const description = [...points.flatMap(({ state, via, enabled }) => [via, state, workerStatus(enabled)]), end]
    .filter(Boolean)
    .join(', ');
  return (
    <div className="not-prose my-6">
      {widths.map((width) => {
        const phone = width === 340;
        const marker = `tk-${id}-${width}`;
        const gap = (width - (phone ? 110 : 180)) / (points.length - 1);
        const start = phone ? 32 : 54;
        const tail = start + gap * (points.length - 1);
        return (
          <svg
            key={width}
            viewBox={`0 0 ${width} 78`}
            className={visibility(width)}
            role="img"
            aria-label={description}
            fontFamily="var(--font-serif)"
            fontSize={phone ? 10 : 11}
            textAnchor="middle"
            fill={color}
          >
            <defs>
              <StealthArrow id={marker} color={color} />
            </defs>
            {points.map(({ state, via, enabled }, i) => {
              const x = start + gap * i;
              return (
                <g key={x} transform={`translate(${x} 28)`}>
                  {via && (
                    <>
                      <line
                        x1={7 - gap}
                        x2={-9}
                        stroke={color}
                        strokeDasharray={via === 'stutter' ? '3 2.5' : undefined}
                        markerEnd={`url(#${marker})`}
                      />
                      <text x={-gap / 2} y={-10} fontStyle="italic">
                        {via}
                      </text>
                    </>
                  )}
                  <circle
                    r="5"
                    stroke={enabled ? 'var(--mark-ink)' : color}
                    fill={enabled ? 'var(--mark)' : violation && i ? 'var(--violation-soft)' : 'var(--paper)'}
                    strokeWidth="1.2"
                  />
                  <text y="21" fontFamily={violation ? 'var(--font-mono)' : undefined}>
                    {state}
                  </text>
                  <text y="37" fontStyle="italic" fill={enabled ? 'var(--mark-ink)' : 'var(--muted)'}>
                    {workerStatus(enabled) || (i === 0 ? 'init' : '')}
                  </text>
                </g>
              );
            })}
            <line
              x1={tail + 7}
              x2={width - 14}
              y1="28"
              y2="28"
              stroke={color}
              strokeDasharray="2 3.5"
              markerEnd={`url(#${marker})`}
            />
            <text x={width - 10} y="18" textAnchor="end" fontStyle="italic">
              {end}
            </text>
          </svg>
        );
      })}
    </div>
  );
}

function workerStatus(enabled?: boolean) {
  return enabled === undefined ? '' : enabled ? 'w₂ enabled' : 'w₂ disabled';
}

export function InfiniteBehaviorStrip() {
  return (
    <TraceStrip
      id="infinite"
      points={[
        { state: 's₀' },
        { state: 's₁', via: 'step' },
        { state: 's₂', via: 'step' },
        { state: 's₃', via: 'stutter' },
      ]}
      end="forever"
    />
  );
}

export function StutterRunStrip() {
  return (
    <TraceStrip
      id="idle"
      points={Array.from({ length: 4 }, (_, i) => ({ state: 'Idle', via: i ? 'stutter' : undefined }))}
      end="never Done"
      violation
    />
  );
}

export function LockContentionStrip() {
  const free = { state: 'lock free', enabled: true };
  const held = { state: 'held by w₁', via: 'w₁ acquires', enabled: false };
  return <TraceStrip id="lock" points={[free, held, { ...free, via: 'w₁ releases' }, held]} end="repeats" />;
}

const loops = [
  {
    title: 'Weak fairness',
    clause: 'fair A',
    states: ['s₀', 's₁'],
    action: 'A',
    event: 'stutter',
    continuous: true,
    condition: 'enabled continuously',
    verdict: 'fair A rules out this run',
  },
  {
    title: 'Strong fairness',
    clause: 'strong fair take',
    states: ['Closed', 'Open'],
    action: 'take',
    event: 'toggle',
    continuous: false,
    condition: 'enabled on each visit to Open',
    verdict: 'fair take allows this loop, strong fair take rules it out',
  },
];

export function FairnessLassoFigure() {
  return (
    <figure className="not-prose my-9">
      {widths.map((width) => {
        const phone = width === 340;
        const row = phone ? 168 : 128;
        const marker = `tk-lasso-${width}`;
        return (
          <svg
            key={width}
            viewBox={`0 0 ${width} ${row * loops.length}`}
            className={visibility(width)}
            role="img"
            aria-label={loops.map((l) => `${l.title}. ${l.action} is ${l.condition}. ${l.verdict}.`).join(' ')}
            fill="var(--ink)"
            fontFamily="var(--font-serif)"
            fontSize="11"
          >
            <defs>
              <StealthArrow id={marker} color="var(--violation)" />
            </defs>
            {loops.map(({ title, clause, states, action, event, continuous, condition, verdict }, index) => (
              <g key={title} transform={`translate(0 ${index * row})`}>
                <text x="6" y="16" fontSize="13" fontWeight="600">
                  {title} (
                  <tspan fontFamily="var(--font-mono)" fontSize="11">
                    {clause}
                  </tspan>
                  )
                </text>
                <g transform={phone ? 'translate(56 0)' : undefined} textAnchor="middle">
                  <path
                    d={continuous ? 'M46 58 H164' : 'M46 56 Q105 23 164 56'}
                    fill="none"
                    stroke="var(--violation)"
                    markerEnd={`url(#${marker})`}
                  />
                  <text x="105" y={continuous ? 48 : 34} fill="var(--ink-2)">
                    {continuous ? 'prefix' : event}
                  </text>
                  <path
                    d={continuous ? 'M177 54 C218 17 220 87 178 62' : 'M164 62 Q105 95 46 62'}
                    fill="none"
                    stroke="var(--violation)"
                    markerEnd={`url(#${marker})`}
                  />
                  <text x={continuous ? 234 : 105} y={continuous ? 61 : 90} fill="var(--violation)">
                    {event}
                  </text>
                  {states.map((state, i) => (
                    <g key={state} transform={`translate(${i ? 172 : 38} 58)`}>
                      <circle
                        r="5"
                        fill={i ? 'var(--mark)' : 'var(--paper)'}
                        stroke={i ? 'var(--mark-ink)' : 'var(--ink)'}
                      />
                      <text y="23">{state}</text>
                    </g>
                  ))}
                </g>
                <g transform={phone ? 'translate(8 111)' : 'translate(300 44)'}>
                  <text>
                    {action} is {condition}
                  </text>
                  <line y1="14" y2="14" x2="296" stroke="var(--rule-strong)" />
                  {Array.from({ length: continuous ? 1 : 4 }, (_, i) => i * 74).map((x) => (
                    <rect
                      key={x}
                      x={x}
                      y="10"
                      width={continuous ? 296 : 37}
                      height="8"
                      fill="var(--mark)"
                      stroke="var(--mark-ink)"
                    />
                  ))}
                  <text y="38" fontStyle="italic">
                    {verdict}
                  </text>
                </g>
              </g>
            ))}
          </svg>
        );
      })}
      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 1.</span> The highlighted intervals show when the action is
        enabled. Weak fairness rules out ignoring an action that stays enabled forever. When the loop repeatedly
        disables and re-enables it, only strong fairness rules out ignoring it forever.
      </figcaption>
    </figure>
  );
}

const gates = [
  { title: 'Guard and choice', lines: ['require holds and', 'choose has a value'], fail: 'open == False' },
  { title: 'Reached by step', lines: ['outer when holds and', 'constraints pass'], fail: 'ready == False' },
  { title: 'Changes state', lines: ['s′ ≠ s in the', 'fairness frame'], fail: 'Done → Done' },
];

export function EnabledActionFigure() {
  return (
    <figure className="not-prose my-9">
      {widths.map((width) => {
        const phone = width === 340;
        const id = `tk-enabled-${width}`;
        return (
          <svg
            key={width}
            viewBox={`0 0 ${width} ${phone ? 288 : 154}`}
            className={visibility(width)}
            role="img"
            aria-label={`Action A is enabled when all three conditions hold. ${gates.map((g) => g.lines.join(' ')).join('. ')}.`}
            fill="var(--ink)"
            fontFamily="var(--font-serif)"
            fontSize="11"
            textAnchor="middle"
          >
            <defs>
              <StealthArrow id={id} />
              <StealthArrow id={`${id}-fail`} color="var(--violation)" />
            </defs>
            <text x={phone ? 94 : 32} y={phone ? 12 : 58} fontStyle="italic">
              state s
            </text>
            {gates.map(({ title, lines, fail }, i) => (
              <g key={title} transform={`translate(${phone ? 94 : 154 + i * 174} ${phone ? 52 + i * 80 : 54})`}>
                <rect x="-66" y="-28" width="132" height="56" fill="none" stroke="var(--ink)" />
                <text y="-13" fontWeight="600">
                  {i + 1}. {title}
                </text>
                <text y="4">{lines[0]}</text>
                <text y="21">{lines[1]}</text>
                <path
                  d={phone ? 'M0 28 V50' : i === gates.length - 1 ? 'M66 0 H86' : 'M66 0 H98'}
                  stroke="var(--ink-2)"
                  markerEnd={`url(#${id})`}
                />
                <text x={phone ? 21 : 80} y={phone ? 42 : -10} fill="var(--muted)" fontStyle="italic">
                  yes
                </text>
                <path
                  d={phone ? 'M66 0 H108' : 'M0 28 V62'}
                  stroke="var(--violation)"
                  strokeDasharray="3 2.5"
                  markerEnd={`url(#${id}-fail)`}
                />
                <text x={phone ? 170 : 0} y={phone ? -4 : 78} fill="var(--violation)" fontStyle="italic">
                  disabled
                </text>
                <text x={phone ? 170 : 0} y={phone ? 13 : 94} fontFamily="var(--font-mono)" fontSize="10">
                  {fail}
                </text>
              </g>
            ))}
            <text x={phone ? 94 : 616} y={phone ? 279 : 58} fill="var(--holds)" fontWeight="600">
              Enabled
            </text>
            <text x={phone ? 158 : 616} y={phone ? 279 : 75} fill="var(--muted)">
              s → s′
            </text>
          </svg>
        );
      })}
      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 2.</span> In state <span className="italic">s</span>, an
        action is enabled for fairness only when its guard passes, <code className="t-mono text-[0.9em]">step</code> can
        reach it, and firing it changes the fairness frame.
      </figcaption>
    </figure>
  );
}
