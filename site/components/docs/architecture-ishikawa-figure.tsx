type Bone = { path: string; note: string };

type CoreRib = {
  title: string;
  side: 'top' | 'bottom';
  tipX: number;
  bones: Bone[];
};

type ConsumerRib = {
  title: string;
  side: 'top' | 'bottom';
  bones: Bone[];
};

const CORE_RIBS: CoreRib[] = [
  {
    title: 'Front end',
    side: 'top',
    tipX: 156,
    bones: [
      { path: 'grammar/', note: 'PEG syntax' },
      { path: 'src/parser/ · src/ast/', note: 'syntax tree' },
      { path: 'src/dependencies/', note: 'imports' },
      { path: 'src/check/', note: 'types & rules' },
    ],
  },
  {
    title: 'Engines',
    side: 'top',
    tipX: 338,
    bones: [
      { path: 'src/explore/', note: 'native BFS' },
      { path: 'src/backend/', note: 'TLA+ / Apalache' },
      { path: 'src/symbolic/', note: 'Z3 SMT' },
      { path: 'src/tla_input/', note: 'TLA+ import' },
    ],
  },
  {
    title: 'Planning',
    side: 'bottom',
    tipX: 156,
    bones: [
      { path: 'src/cli/', note: 'entry & flags' },
      { path: 'src/plan/', note: 'specs & runs' },
      { path: 'selection.rs', note: 'job filters' },
    ],
  },
  {
    title: 'Verification',
    side: 'bottom',
    tipX: 338,
    bones: [
      { path: 'src/certification/', note: 'scalar certs' },
      { path: 'proofs/', note: 'Lean talia-ref' },
      { path: 'tests/self/', note: 'Talia self-models' },
      { path: 'src/trace/', note: 'decode & replay' },
    ],
  },
];

const CONSUMER_RIBS: ConsumerRib[] = [
  {
    title: 'Surfaces',
    side: 'top',
    bones: [
      { path: 'src/lsp/ · src/format/', note: 'editors' },
      { path: 'src/mcp/', note: 'agent tools' },
      { path: 'src/serve/ · serve-ui/', note: 'workbench' },
    ],
  },
  {
    title: 'Layout & site',
    side: 'bottom',
    bones: [
      { path: 'src/view/', note: 'diagram layout' },
      { path: 'site/', note: 'docs & wasm' },
      { path: 'editor/textmate/', note: 'highlighting' },
    ],
  },
];

const SPINE_Y = 164;
const TOP_Y = 34;
const BOT_Y = 294;
const SLANT_DX = 40;
const HEAD_X = 396;
const HEAD_W = 84;
const SPLIT_X = 496;
const CONSUMER_TIP_X = 530;

function ArrowHead({ id, color = 'var(--ink-2)' }: { id: string; color?: string }) {
  return (
    <marker
      id={id}
      viewBox="0 0 10 10"
      refX="8.4"
      refY="5"
      markerWidth="6.5"
      markerHeight="6.5"
      orient="auto-start-reverse"
    >
      <path d="M 0.8 1.5 L 9.2 5 L 0.8 8.5 L 2.8 5 z" fill={color} />
    </marker>
  );
}

function DesktopIshikawa() {
  return (
    <svg
      viewBox="0 0 680 330"
      className="hidden w-full sm:block"
      role="img"
      aria-label="Ishikawa architecture diagram of Talia: Front end, Planning, Engines, and Verification feed from a .tal model into Verdict (src/trace/), which then feeds downstream Surfaces and Layout and site."
    >
      <defs>
        <ArrowHead id="arch-spine-arr" color="var(--ink)" />
        <ArrowHead id="arch-rib-arr" color="var(--ink-2)" />
        <ArrowHead id="arch-out-arr" color="var(--muted)" />
      </defs>

      <text x="6" y={SPINE_Y + 3.5} fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
        .tal
      </text>
      <circle cx="40" cy={SPINE_Y} r="3" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
      <line
        x1="44"
        y1={SPINE_Y}
        x2={HEAD_X - 4}
        y2={SPINE_Y}
        stroke="var(--ink)"
        strokeWidth="1.5"
        markerEnd="url(#arch-spine-arr)"
      />

      <rect
        x={HEAD_X}
        y={SPINE_Y - 24}
        width={HEAD_W}
        height="48"
        fill="var(--paper)"
        stroke="var(--ink)"
        strokeWidth="1.25"
      />
      <rect x={HEAD_X} y={SPINE_Y - 24} width="3" height="48" fill="var(--mark-ink)" />
      <text
        x={HEAD_X + HEAD_W / 2 + 1}
        y={SPINE_Y - 4}
        textAnchor="middle"
        fill="var(--ink)"
        fontSize="11.5"
        fontWeight="600"
        fontFamily="var(--font-serif)"
      >
        Verdict
      </text>
      <text
        x={HEAD_X + HEAD_W / 2 + 1}
        y={SPINE_Y + 12}
        textAnchor="middle"
        fill="var(--muted)"
        fontSize="9.2"
        fontFamily="var(--font-mono)"
      >
        src/trace/
      </text>

      <line
        x1={HEAD_X + HEAD_W}
        y1={SPINE_Y}
        x2={SPLIT_X}
        y2={SPINE_Y}
        stroke="var(--muted)"
        strokeWidth="1.2"
        strokeDasharray="3 2.5"
      />
      <circle cx={SPLIT_X} cy={SPINE_Y} r="2.2" fill="var(--muted)" />

      {CORE_RIBS.map((rib) => {
        const isTop = rib.side === 'top';
        const tipY = isTop ? TOP_Y : BOT_Y;
        const joinX = rib.tipX + SLANT_DX;
        const joinY = isTop ? SPINE_Y - 2 : SPINE_Y + 2;
        const count = rib.bones.length;
        const spanStart = isTop ? TOP_Y + 20 : SPINE_Y + 28;
        const spanEnd = isTop ? SPINE_Y - 24 : BOT_Y - 22;

        return (
          <g key={rib.title}>
            <line
              x1={rib.tipX}
              y1={tipY}
              x2={joinX}
              y2={joinY}
              stroke="var(--ink-2)"
              strokeWidth="1.15"
              markerEnd="url(#arch-rib-arr)"
            />
            <text
              x={rib.tipX}
              y={isTop ? tipY - 10 : tipY + 17}
              textAnchor="middle"
              fill="var(--ink)"
              fontSize="11.5"
              fontWeight="600"
              fontFamily="var(--font-serif)"
            >
              {rib.title}
            </text>

            {rib.bones.map((bone, index) => {
              const frac = count === 1 ? 0.5 : index / (count - 1);
              const y = spanStart + (spanEnd - spanStart) * frac;
              const t = (y - tipY) / (joinY - tipY);
              const ribX = rib.tipX + (joinX - rib.tipX) * t;
              const twigStart = ribX - 13;
              return (
                <g key={bone.path}>
                  <line x1={twigStart} y1={y} x2={ribX} y2={y} stroke="var(--rule-strong)" strokeWidth="0.9" />
                  <text
                    x={twigStart - 4}
                    y={y - 1.5}
                    textAnchor="end"
                    fill="var(--ink)"
                    fontSize="9.2"
                    fontFamily="var(--font-mono)"
                  >
                    {bone.path}
                  </text>
                  <text
                    x={twigStart - 4}
                    y={y + 8.5}
                    textAnchor="end"
                    fill="var(--muted)"
                    fontSize="8.8"
                    fontFamily="var(--font-serif)"
                    fontStyle="italic"
                  >
                    {bone.note}
                  </text>
                </g>
              );
            })}
          </g>
        );
      })}

      {CONSUMER_RIBS.map((rib) => {
        const isTop = rib.side === 'top';
        const tipY = isTop ? TOP_Y : BOT_Y;
        const startY = isTop ? SPINE_Y - 2 : SPINE_Y + 2;
        const count = rib.bones.length;
        const spanStart = isTop ? TOP_Y + 26 : SPINE_Y + 30;
        const spanEnd = isTop ? SPINE_Y - 28 : BOT_Y - 24;

        return (
          <g key={rib.title}>
            <line
              x1={SPLIT_X}
              y1={startY}
              x2={CONSUMER_TIP_X}
              y2={tipY}
              stroke="var(--muted)"
              strokeWidth="1.1"
              strokeDasharray="3.5 2.5"
              markerEnd="url(#arch-out-arr)"
            />
            <text
              x={CONSUMER_TIP_X + 4}
              y={isTop ? tipY - 10 : tipY + 17}
              textAnchor="start"
              fill="var(--ink)"
              fontSize="11.5"
              fontWeight="600"
              fontFamily="var(--font-serif)"
            >
              {rib.title}
            </text>

            {rib.bones.map((bone, index) => {
              const frac = count === 1 ? 0.5 : index / (count - 1);
              const y = spanStart + (spanEnd - spanStart) * frac;
              const t = (y - startY) / (tipY - startY);
              const ribX = SPLIT_X + (CONSUMER_TIP_X - SPLIT_X) * t;
              const twigEnd = ribX + 12;
              return (
                <g key={bone.path}>
                  <line x1={ribX} y1={y} x2={twigEnd} y2={y} stroke="var(--rule-strong)" strokeWidth="0.9" />
                  <text
                    x={twigEnd + 4}
                    y={y - 1.5}
                    textAnchor="start"
                    fill="var(--ink)"
                    fontSize="9.2"
                    fontFamily="var(--font-mono)"
                  >
                    {bone.path}
                  </text>
                  <text
                    x={twigEnd + 4}
                    y={y + 8.5}
                    textAnchor="start"
                    fill="var(--muted)"
                    fontSize="8.8"
                    fontFamily="var(--font-serif)"
                    fontStyle="italic"
                  >
                    {bone.note}
                  </text>
                </g>
              );
            })}
          </g>
        );
      })}
    </svg>
  );
}

function PhoneIshikawa() {
  const mobileCoreRibs = [CORE_RIBS[0], CORE_RIBS[2], CORE_RIBS[1], CORE_RIBS[3]];
  const spineX = 32;
  const rowStep = 58;
  const startY = 42;
  const headY = startY + mobileCoreRibs.length * rowStep + 14;
  const consumersStartY = headY + 56;
  const totalH = consumersStartY + CONSUMER_RIBS.length * rowStep + 12;

  return (
    <svg
      viewBox={`0 0 340 ${totalH}`}
      className="block w-full sm:hidden"
      role="img"
      aria-label="Ishikawa architecture diagram of Talia: Front end, Planning, Engines, and Verification feed into Verdict, which then serves Surfaces and Layout and site."
    >
      <defs>
        <ArrowHead id="arch-m-spine" color="var(--ink)" />
        <ArrowHead id="arch-m-out" color="var(--muted)" />
      </defs>

      <text x={spineX} y="16" textAnchor="middle" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
        .tal
      </text>
      <circle cx={spineX} cy="25" r="3" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
      <line
        x1={spineX}
        y1="29"
        x2={spineX}
        y2={headY - 20}
        stroke="var(--ink)"
        strokeWidth="1.4"
        markerEnd="url(#arch-m-spine)"
      />

      {mobileCoreRibs.map((rib, idx) => {
        const joinY = startY + idx * rowStep + 20;
        const tipY = joinY - 12;
        const tipX = 104;
        return (
          <g key={rib.title}>
            <line x1={tipX} y1={tipY} x2={spineX + 2} y2={joinY} stroke="var(--ink-2)" strokeWidth="1.1" />
            <text
              x={tipX + 6}
              y={tipY + 3}
              fill="var(--ink)"
              fontSize="11"
              fontWeight="600"
              fontFamily="var(--font-serif)"
            >
              {rib.title}
            </text>
            <text x={tipX + 6} y={tipY + 16} fill="var(--muted)" fontSize="8.6" fontFamily="var(--font-mono)">
              {rib.bones
                .slice(0, 2)
                .map((b) => b.path)
                .join('  ')}
            </text>
            {rib.bones.length > 2 && (
              <text x={tipX + 6} y={tipY + 28} fill="var(--muted)" fontSize="8.6" fontFamily="var(--font-mono)">
                {rib.bones
                  .slice(2)
                  .map((b) => b.path)
                  .join('  ')}
              </text>
            )}
          </g>
        );
      })}

      <rect
        x={spineX - 24}
        y={headY - 16}
        width="136"
        height="34"
        fill="var(--paper)"
        stroke="var(--ink)"
        strokeWidth="1.2"
      />
      <rect x={spineX - 24} y={headY - 16} width="3" height="34" fill="var(--mark-ink)" />
      <text
        x={spineX + 44}
        y={headY - 1}
        textAnchor="middle"
        fill="var(--ink)"
        fontSize="11"
        fontWeight="600"
        fontFamily="var(--font-serif)"
      >
        Verdict
      </text>
      <text
        x={spineX + 44}
        y={headY + 12}
        textAnchor="middle"
        fill="var(--muted)"
        fontSize="8.8"
        fontFamily="var(--font-mono)"
      >
        src/trace/
      </text>

      <line
        x1={spineX}
        y1={headY + 18}
        x2={spineX}
        y2={consumersStartY + (CONSUMER_RIBS.length - 1) * rowStep + 10}
        stroke="var(--muted)"
        strokeWidth="1.15"
        strokeDasharray="3 2.5"
      />

      {CONSUMER_RIBS.map((rib, idx) => {
        const startYRow = consumersStartY + idx * rowStep - 4;
        const tipY = startYRow + 12;
        const tipX = 104;
        return (
          <g key={rib.title}>
            <line
              x1={spineX + 2}
              y1={startYRow}
              x2={tipX}
              y2={tipY}
              stroke="var(--muted)"
              strokeWidth="1.1"
              strokeDasharray="3 2.5"
              markerEnd="url(#arch-m-out)"
            />
            <text
              x={tipX + 6}
              y={tipY + 3}
              fill="var(--ink)"
              fontSize="11"
              fontWeight="600"
              fontFamily="var(--font-serif)"
            >
              {rib.title}
            </text>
            <text x={tipX + 6} y={tipY + 16} fill="var(--muted)" fontSize="8.6" fontFamily="var(--font-mono)">
              {rib.bones
                .slice(0, 2)
                .map((b) => b.path)
                .join('  ')}
            </text>
            {rib.bones.length > 2 && (
              <text x={tipX + 6} y={tipY + 28} fill="var(--muted)" fontSize="8.6" fontFamily="var(--font-mono)">
                {rib.bones
                  .slice(2)
                  .map((b) => b.path)
                  .join('  ')}
              </text>
            )}
          </g>
        );
      })}
    </svg>
  );
}

export function ArchitectureIshikawaFigure() {
  return (
    <figure className="not-prose my-7">
      <DesktopIshikawa />
      <PhoneIshikawa />
      <figcaption className="mt-2 text-center font-serif text-xs italic text-[var(--muted)]">
        Core pipeline branches feed a <code className="font-mono not-italic">.tal</code> model into a verdict;
        downstream surfaces and layout tools consume it.
      </figcaption>
    </figure>
  );
}
