/* Figure for docs/development/pull-requests.md.
   Drawn directly on the page paper with hairline strokes, stealth arrowheads,
   serif annotations, and mono job/artifact names — matching the native engine
   and architecture figures. Responsive desktop + phone SVGs, no JS required. */

function StealthArrow({ id, color = 'var(--ink-2)' }: { id: string; color?: string }) {
  return (
    <marker id={id} viewBox="0 0 8 6" refX="7.2" refY="3" markerWidth="6.5" markerHeight="5" orient="auto">
      <path d="M0 0.4 L7.4 3 L0 5.6 L1.9 3 Z" fill={color} />
    </marker>
  );
}

function DesktopPullRequestPipeline() {
  return (
    <svg
      viewBox="0 0 680 302"
      className="hidden w-full sm:block"
      role="img"
      aria-label="Talia CI pipeline: fork pull requests pause at maintainer approval before joining maintainer pull requests and pushes to main; classify and provenance run on GitHub; fast builds once on Blacksmith using verified Z3 source and library downloads from z3.talia.run (falling back to source compilation on a miss or inside a fork); parallel test shards, isolated memory/timing jobs, and touched lanes fan out and converge into the required CI result gate on GitHub."
    >
      <defs>
        <StealthArrow id="pr-arr" color="var(--ink-2)" />
        <StealthArrow id="pr-arr-ink" color="var(--ink)" />
        <StealthArrow id="pr-arr-mark" color="var(--mark-ink)" />
        <StealthArrow id="pr-arr-muted" color="var(--muted)" />
      </defs>

      {/* Column headers */}
      <g fontFamily="var(--font-mono)" fontSize="9" letterSpacing="0.06em" fill="var(--muted)">
        <text x="6" y="15">
          TRIGGER
        </text>
        <text x="166" y="15">
          PLAN · GITHUB
        </text>
        <text x="304" y="15">
          BUILD · BLACKSMITH
        </text>
        <text x="464" y="15">
          TEST FAN-OUT
        </text>
        <text x="596" y="15">
          GATE
        </text>
      </g>
      <line x1="4" y1="22" x2="676" y2="22" stroke="var(--rule)" strokeWidth="0.75" />

      {/* Subtle column guide hairlines */}
      <line x1="158" y1="26" x2="158" y2="270" stroke="var(--rule)" strokeWidth="0.6" strokeDasharray="1.5 3.5" />
      <line x1="293" y1="26" x2="293" y2="270" stroke="var(--rule)" strokeWidth="0.6" strokeDasharray="1.5 3.5" />
      <line x1="453" y1="26" x2="453" y2="270" stroke="var(--rule)" strokeWidth="0.6" strokeDasharray="1.5 3.5" />
      <line x1="585" y1="26" x2="585" y2="270" stroke="var(--rule)" strokeWidth="0.6" strokeDasharray="1.5 3.5" />

      {/* Top receipt-skip bypass (zero crossings) */}
      <path
        d="M 282 65 L 298 65 L 298 37 L 635 37 L 635 90"
        fill="none"
        stroke="var(--muted)"
        strokeWidth="1"
        strokeDasharray="3 2.5"
        markerEnd="url(#pr-arr-muted)"
      />
      <text
        x="464"
        y="32"
        textAnchor="middle"
        fill="var(--muted)"
        fontSize="9.5"
        fontFamily="var(--font-serif)"
        fontStyle="italic"
      >
        valid receipt on maintainer PR / main skips duplicate Linux tests
      </text>

      {/* TRIGGER COLUMN */}
      {/* Fork PR -> Approve gate */}
      <rect x="6" y="62" width="60" height="32" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1" />
      <text
        x="36"
        y="76"
        textAnchor="middle"
        fill="var(--ink)"
        fontSize="10"
        fontWeight="600"
        fontFamily="var(--font-sans)"
      >
        Fork PR
      </text>
      <text
        x="36"
        y="88"
        textAnchor="middle"
        fill="var(--muted)"
        fontSize="8.5"
        fontFamily="var(--font-serif)"
        fontStyle="italic"
      >
        external
      </text>

      <line x1="66" y1="78" x2="78" y2="78" stroke="var(--mark-ink)" strokeWidth="1.1" markerEnd="url(#pr-arr-mark)" />

      <rect
        x="81"
        y="62"
        width="68"
        height="32"
        fill="var(--mark)"
        fillOpacity="0.22"
        stroke="var(--mark-ink)"
        strokeWidth="1.15"
        strokeDasharray="3 2"
      />
      <text
        x="115"
        y="76"
        textAnchor="middle"
        fill="var(--mark-ink)"
        fontSize="10"
        fontWeight="600"
        fontFamily="var(--font-sans)"
      >
        Approve
      </text>
      <text
        x="115"
        y="88"
        textAnchor="middle"
        fill="var(--mark-ink)"
        fontSize="8.5"
        fontFamily="var(--font-serif)"
        fontStyle="italic"
      >
        maintainer
      </text>

      {/* Maintainer PR / push main */}
      <rect x="6" y="114" width="143" height="36" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.1" />
      <text
        x="77.5"
        y="129"
        textAnchor="middle"
        fill="var(--ink)"
        fontSize="10"
        fontWeight="600"
        fontFamily="var(--font-sans)"
      >
        Maintainer PR / main
      </text>
      <text
        x="77.5"
        y="143"
        textAnchor="middle"
        fill="var(--muted)"
        fontSize="9"
        fontFamily="var(--font-serif)"
        fontStyle="italic"
      >
        starts automatically
      </text>

      {/* Entry -> Plan bus */}
      <path d="M 149 78 L 154 78 L 154 132 L 149 132" fill="none" stroke="var(--ink-2)" strokeWidth="1" />
      <path d="M 154 65 L 163 65" fill="none" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#pr-arr)" />
      <path d="M 154 78 L 154 65" fill="none" stroke="var(--ink-2)" strokeWidth="1" />
      <path d="M 154 126 L 163 126" fill="none" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#pr-arr)" />

      {/* PLAN COLUMN (GitHub) */}
      <rect x="166" y="47" width="116" height="36" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1" />
      <text x="175" y="62" fill="var(--ink)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
        provenance
      </text>
      <text x="175" y="76" fill="var(--ink-2)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
        checks signed receipt
      </text>
      <text x="167" y="94" fill="var(--muted)" fontSize="8.5" fontFamily="var(--font-serif)" fontStyle="italic">
        ignored on fork PRs
      </text>

      <rect x="166" y="106" width="116" height="44" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.1" />
      <text x="175" y="122" fill="var(--ink)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
        classify
      </text>
      <text x="175" y="135" fill="var(--ink-2)" fontSize="9.5" fontFamily="var(--font-serif)">
        paths → lanes &amp; lint
      </text>
      <text x="175" y="146" fill="var(--muted)" fontSize="8.5" fontFamily="var(--font-mono)">
        select_tests · bun
      </text>

      {/* Docs-only skip note under classify */}
      <path
        d="M 224 150 L 224 176 L 461 176"
        fill="none"
        stroke="var(--muted)"
        strokeWidth="0.95"
        strokeDasharray="2.5 2.5"
        markerEnd="url(#pr-arr-muted)"
      />
      <text x="232" y="170" fill="var(--muted)" fontSize="9" fontFamily="var(--font-serif)" fontStyle="italic">
        docs / prose only skips build
      </text>

      {/* classify -> fast */}
      <line x1="282" y1="126" x2="301" y2="126" stroke="var(--ink)" strokeWidth="1.15" markerEnd="url(#pr-arr-ink)" />

      {/* BUILD ONCE COLUMN (Blacksmith) */}
      <rect x="304" y="94" width="138" height="62" fill="var(--sunk)" stroke="var(--ink)" strokeWidth="1.25" />
      <text x="314" y="111" fill="var(--ink)" fontSize="11" fontWeight="600" fontFamily="var(--font-mono)">
        fast
      </text>
      <text x="348" y="111" fill="var(--ink-2)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
        build once · Linux x64
      </text>
      <text x="314" y="128" fill="var(--ink-2)" fontSize="9.5" fontFamily="var(--font-serif)">
        CLI, Wasm &amp; Nextest archive
      </text>
      <text x="314" y="144" fill="var(--muted)" fontSize="8.5" fontFamily="var(--font-mono)">
        ci-release · test-fast
      </text>

      {/* z3.talia.run feed into fast */}
      <line x1="373" y1="198" x2="373" y2="160" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#pr-arr)" />
      <text x="380" y="185" fill="var(--ink-2)" fontSize="9" fontFamily="var(--font-serif)" fontStyle="italic">
        verified reuse
      </text>

      <rect
        x="304"
        y="198"
        width="138"
        height="52"
        fill="var(--paper)"
        stroke="var(--ink-2)"
        strokeWidth="1"
        strokeDasharray="3.5 2"
      />
      <text x="314" y="214" fill="var(--ink)" fontSize="10" fontWeight="600" fontFamily="var(--font-mono)">
        z3.talia.run
      </text>
      <text x="314" y="228" fill="var(--ink-2)" fontSize="9.5" fontFamily="var(--font-serif)">
        source .pack + lib .zip
      </text>
      <text x="314" y="241" fill="var(--muted)" fontSize="8.5" fontFamily="var(--font-mono)">
        SHA-256 · CMake key
      </text>
      <text
        x="373"
        y="264"
        textAnchor="middle"
        fill="var(--muted)"
        fontSize="9"
        fontFamily="var(--font-serif)"
        fontStyle="italic"
      >
        miss or inside fork → compile Z3 from source
      </text>

      {/* fast -> Fan-out bus */}
      <path d="M 442 125 L 453 125" fill="none" stroke="var(--ink)" strokeWidth="1.15" />
      <path d="M 453 76 L 453 176" fill="none" stroke="var(--ink-2)" strokeWidth="1" />
      <line x1="453" y1="76" x2="461" y2="76" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#pr-arr)" />
      <line x1="453" y1="125" x2="461" y2="125" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#pr-arr)" />

      {/* TEST FAN-OUT COLUMN */}
      <rect x="464" y="58" width="110" height="36" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1" />
      <text x="473" y="73" fill="var(--ink)" fontSize="10" fontWeight="600" fontFamily="var(--font-mono)">
        test shards
      </text>
      <text x="473" y="86" fill="var(--ink-2)" fontSize="9" fontFamily="var(--font-serif)" fontStyle="italic">
        parallel archive replay
      </text>

      <rect x="464" y="107" width="110" height="36" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1" />
      <text x="473" y="122" fill="var(--ink)" fontSize="10" fontWeight="600" fontFamily="var(--font-mono)">
        isolated jobs
      </text>
      <text x="473" y="135" fill="var(--ink-2)" fontSize="9" fontFamily="var(--font-serif)" fontStyle="italic">
        memory &amp; timing caps
      </text>

      <rect
        x="464"
        y="156"
        width="110"
        height="40"
        fill="var(--paper)"
        stroke="var(--muted)"
        strokeWidth="1"
        strokeDasharray="3 2"
      />
      <text x="473" y="172" fill="var(--ink-2)" fontSize="10" fontWeight="600" fontFamily="var(--font-mono)">
        touched lanes
      </text>
      <text x="473" y="186" fill="var(--muted)" fontSize="8.5" fontFamily="var(--font-mono)">
        proofs · site · glibc
      </text>

      {/* Fan-out -> CI result */}
      <path d="M 574 76 L 585 76 L 585 176 L 574 176" fill="none" stroke="var(--ink-2)" strokeWidth="1" />
      <line x1="574" y1="125" x2="593" y2="125" stroke="var(--ink)" strokeWidth="1.2" markerEnd="url(#pr-arr-ink)" />

      {/* GATE COLUMN (GitHub) */}
      <rect x="596" y="94" width="78" height="62" fill="var(--sunk)" stroke="var(--ink)" strokeWidth="1.5" />
      <text
        x="635"
        y="116"
        textAnchor="middle"
        fill="var(--ink)"
        fontSize="10.5"
        fontWeight="700"
        fontFamily="var(--font-mono)"
      >
        CI result
      </text>
      <text
        x="635"
        y="131"
        textAnchor="middle"
        fill="var(--ink-2)"
        fontSize="9.5"
        fontFamily="var(--font-serif)"
        fontStyle="italic"
      >
        required gate
      </text>
      <text x="635" y="145" textAnchor="middle" fill="var(--muted)" fontSize="8.5" fontFamily="var(--font-mono)">
        GitHub
      </text>

      {/* Bottom hairline + concise legend */}
      <line x1="4" y1="278" x2="676" y2="278" stroke="var(--rule)" strokeWidth="0.75" />
      <g fontFamily="var(--font-serif)" fontSize="9.5" fill="var(--muted)">
        <line x1="8" y1="292" x2="26" y2="292" stroke="var(--ink)" strokeWidth="1.15" />
        <text x="32" y="295">
          engine change path
        </text>

        <line x1="142" y1="292" x2="160" y2="292" stroke="var(--muted)" strokeWidth="1" strokeDasharray="3 2" />
        <text x="166" y="295">
          conditional lane or bypass
        </text>

        <rect
          x="312"
          y="287"
          width="14"
          height="10"
          fill="var(--mark)"
          fillOpacity="0.22"
          stroke="var(--mark-ink)"
          strokeWidth="1"
          strokeDasharray="2.5 1.5"
        />
        <text x="332" y="295">
          maintainer approval gate (fork PRs)
        </text>
      </g>
    </svg>
  );
}

function MobilePullRequestPipeline() {
  return (
    <svg
      viewBox="0 0 340 436"
      className="block w-full sm:hidden"
      role="img"
      aria-label="Vertical Talia CI pipeline diagram for narrow screens: fork PR approval or maintainer push, classify and provenance on GitHub, fast build once on Blacksmith with z3.talia.run verification, parallel shards and touched lanes, and the required CI result gate."
    >
      <defs>
        <StealthArrow id="pr-m-arr" color="var(--ink-2)" />
        <StealthArrow id="pr-m-ink" color="var(--ink)" />
        <StealthArrow id="pr-m-mark" color="var(--mark-ink)" />
      </defs>

      {/* Row 1: Triggers */}
      <rect
        x="8"
        y="8"
        width="152"
        height="44"
        fill="var(--mark)"
        fillOpacity="0.2"
        stroke="var(--mark-ink)"
        strokeWidth="1.1"
        strokeDasharray="3 2"
      />
      <text
        x="84"
        y="25"
        textAnchor="middle"
        fill="var(--mark-ink)"
        fontSize="10.5"
        fontWeight="600"
        fontFamily="var(--font-sans)"
      >
        Fork PR → Approve
      </text>
      <text
        x="84"
        y="40"
        textAnchor="middle"
        fill="var(--mark-ink)"
        fontSize="9.5"
        fontFamily="var(--font-serif)"
        fontStyle="italic"
      >
        held for maintainer
      </text>

      <rect x="180" y="8" width="152" height="44" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.1" />
      <text
        x="256"
        y="25"
        textAnchor="middle"
        fill="var(--ink)"
        fontSize="10.5"
        fontWeight="600"
        fontFamily="var(--font-sans)"
      >
        Maintainer PR / main
      </text>
      <text
        x="256"
        y="40"
        textAnchor="middle"
        fill="var(--muted)"
        fontSize="9.5"
        fontFamily="var(--font-serif)"
        fontStyle="italic"
      >
        starts immediately
      </text>

      <line x1="84" y1="52" x2="84" y2="74" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#pr-m-arr)" />
      <line x1="256" y1="52" x2="256" y2="74" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#pr-m-arr)" />

      {/* Row 2: Plan (GitHub) */}
      <rect x="8" y="78" width="152" height="48" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.1" />
      <text x="18" y="96" fill="var(--ink)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
        classify
      </text>
      <text x="18" y="111" fill="var(--ink-2)" fontSize="9.5" fontFamily="var(--font-serif)">
        paths → lanes &amp; lint
      </text>

      <rect x="180" y="78" width="152" height="48" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1" />
      <text x="190" y="96" fill="var(--ink)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
        provenance
      </text>
      <text x="190" y="111" fill="var(--ink-2)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
        receipt (non-fork only)
      </text>

      <line x1="170" y1="126" x2="170" y2="152" stroke="var(--ink)" strokeWidth="1.15" markerEnd="url(#pr-m-ink)" />
      <path d="M 84 126 L 84 138 L 256 138 L 256 126" fill="none" stroke="var(--ink-2)" strokeWidth="1" />

      {/* Row 3: Build once + Z3 */}
      <rect x="8" y="156" width="324" height="58" fill="var(--sunk)" stroke="var(--ink)" strokeWidth="1.25" />
      <text x="20" y="175" fill="var(--ink)" fontSize="11" fontWeight="600" fontFamily="var(--font-mono)">
        fast · Blacksmith Linux x64
      </text>
      <text x="20" y="192" fill="var(--ink-2)" fontSize="9.5" fontFamily="var(--font-serif)">
        Build CLI, Wasm &amp; Nextest archive once
      </text>
      <text x="20" y="206" fill="var(--muted)" fontSize="9" fontFamily="var(--font-mono)">
        z3.talia.run (.pack + .zip, SHA-256 + CMake)
      </text>

      <line x1="170" y1="214" x2="170" y2="244" stroke="var(--ink)" strokeWidth="1.15" markerEnd="url(#pr-m-ink)" />
      <text x="180" y="233" fill="var(--muted)" fontSize="9" fontFamily="var(--font-serif)" fontStyle="italic">
        archive fan-out
      </text>

      {/* Row 4: Fan-out */}
      <rect x="8" y="248" width="152" height="44" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1" />
      <text x="18" y="266" fill="var(--ink)" fontSize="10" fontWeight="600" fontFamily="var(--font-mono)">
        test shards
      </text>
      <text x="18" y="280" fill="var(--ink-2)" fontSize="9" fontFamily="var(--font-serif)" fontStyle="italic">
        parallel replay
      </text>

      <rect x="180" y="248" width="152" height="44" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1" />
      <text x="190" y="266" fill="var(--ink)" fontSize="10" fontWeight="600" fontFamily="var(--font-mono)">
        isolated jobs
      </text>
      <text x="190" y="280" fill="var(--ink-2)" fontSize="9" fontFamily="var(--font-serif)" fontStyle="italic">
        memory &amp; timing caps
      </text>

      <rect
        x="8"
        y="302"
        width="324"
        height="36"
        fill="var(--paper)"
        stroke="var(--muted)"
        strokeWidth="1"
        strokeDasharray="3 2"
      />
      <text x="20" y="324" fill="var(--ink-2)" fontSize="9.5" fontFamily="var(--font-mono)">
        touched lanes: proofs · site · workbench · glibc
      </text>

      <line x1="170" y1="338" x2="170" y2="366" stroke="var(--ink)" strokeWidth="1.2" markerEnd="url(#pr-m-ink)" />

      {/* Row 5: Gate */}
      <rect x="64" y="370" width="212" height="48" fill="var(--sunk)" stroke="var(--ink)" strokeWidth="1.5" />
      <text
        x="170"
        y="391"
        textAnchor="middle"
        fill="var(--ink)"
        fontSize="11"
        fontWeight="700"
        fontFamily="var(--font-mono)"
      >
        CI result · GitHub
      </text>
      <text
        x="170"
        y="407"
        textAnchor="middle"
        fill="var(--ink-2)"
        fontSize="9.5"
        fontFamily="var(--font-serif)"
        fontStyle="italic"
      >
        required merge gate (all selected jobs)
      </text>
    </svg>
  );
}

export function PullRequestFigure() {
  return (
    <figure className="not-prose my-8">
      <DesktopPullRequestPipeline />
      <MobilePullRequestPipeline />
      <figcaption className="mt-3 text-sm text-[var(--muted)]">
        Flow of an engine pull request when Blacksmith is configured. Workflows running inside a fork repository skip{' '}
        <code className="font-mono text-[0.9em]">z3.talia.run</code> and fetch and compile Z3 from upstream source.
      </figcaption>
    </figure>
  );
}
