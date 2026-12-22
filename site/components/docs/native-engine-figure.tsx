/* figures for docs/learn/native-exploration.mdx.
   Four focused figures, each paired with its own section:
   - NativeEngineFigure (Figure 1): level-by-level parallel BFS and shortest traces
   - FingerprintExactFigure (Figure 2): default 128-bit fingerprint lookup vs. --exact byte check
   - MemorySpillFigure (Figure 3): RAM vs. disk spill and resident-memory thresholds
   - LivenessPassFigure (Figure 4): post-BFS product graph, single-threaded SCC, and timeout checkpoints
   Drawn directly on the page paper with hairline strokes, stealth arrowheads, circular nodes,
   serif math/annotations, and mono flags/outcomes. Responsive desktop + phone SVGs, no JS required. */

function StealthArrow({ id, color = 'var(--ink-2)' }: { id: string; color?: string }) {
  return (
    <marker id={id} viewBox="0 0 8 6" refX="7.2" refY="3" markerWidth="7" markerHeight="5.5" orient="auto">
      <path d="M0 0.4 L7.4 3 L0 5.6 L1.9 3 Z" fill={color} />
    </marker>
  );
}

/* ==========================================================================
   Figure 1 — Parallel breadth-first search
   ========================================================================== */
export function NativeEngineFigure() {
  return (
    <figure className="not-prose my-9">
      <svg
        viewBox="0 0 680 198"
        className="w-full"
        role="img"
        aria-label="Diagram of breadth-first exploration: workers expand depth d = 0, then all of d = 1, then d = 2, reaching the shortest failing state at depth 2 while keeping discovery order fixed under --deterministic."
      >
        <defs>
          <StealthArrow id="tk-bfs-arr" />
          <StealthArrow id="tk-bfs-err" color="var(--violation)" />
        </defs>

        {/* Dotted horizontal depth lines */}
        <line x1="48" y1="30" x2="328" y2="30" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="1.5 3" />
        <line x1="48" y1="84" x2="328" y2="84" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="1.5 3" />
        <line x1="48" y1="138" x2="328" y2="138" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="1.5 3" />

        {/* Depth labels */}
        <text x="8" y="34" fill="var(--muted)" fontSize="12" fontFamily="var(--font-serif)" fontStyle="italic">
          d = 0
        </text>
        <text x="8" y="88" fill="var(--muted)" fontSize="12" fontFamily="var(--font-serif)" fontStyle="italic">
          d = 1
        </text>
        <text x="8" y="142" fill="var(--muted)" fontSize="12" fontFamily="var(--font-serif)" fontStyle="italic">
          d = 2
        </text>

        {/* BFS tree edges */}
        <line x1="188" y1="35" x2="126" y2="79" stroke="var(--ink-2)" strokeWidth="1" />
        <line x1="188" y1="35" x2="250" y2="79" stroke="var(--ink-2)" strokeWidth="1" />
        <line x1="126" y1="89" x2="86" y2="133" stroke="var(--ink-2)" strokeWidth="1" />
        <line x1="126" y1="89" x2="164" y2="133" stroke="var(--ink-2)" strokeWidth="1" />
        <line x1="250" y1="89" x2="218" y2="133" stroke="var(--violation)" strokeWidth="1.35" />
        <line x1="250" y1="89" x2="292" y2="133" stroke="var(--ink-2)" strokeWidth="1" />

        {/* Circular state nodes */}
        <circle cx="188" cy="30" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
        <text x="200" y="27" fill="var(--ink)" fontSize="11.5" fontFamily="var(--font-serif)" fontStyle="italic">
          init
        </text>

        <circle cx="126" cy="84" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
        <circle cx="250" cy="84" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />

        <circle cx="86" cy="138" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
        <circle cx="164" cy="138" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
        <circle cx="218" cy="138" r="5" fill="var(--violation)" stroke="var(--violation)" strokeWidth="1.2" />
        <circle cx="292" cy="138" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />

        <text
          x="218"
          y="160"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="11.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          shortest violation (length 2)
        </text>

        {/* Right side: worker expansion & determinism annotation */}
        <line x1="340" y1="84" x2="390" y2="84" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-bfs-arr)" />
        <text
          x="365"
          y="75"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          barrier
        </text>

        <rect x="396" y="24" width="276" height="60" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <text x="410" y="45" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          Worker threads (
          <tspan fontFamily="var(--font-mono)" fontSize="10.5">
            --workers N
          </tspan>
          )
        </text>
        <text x="410" y="64" fill="var(--ink-2)" fontSize="11.5" fontFamily="var(--font-serif)">
          Expand one depth in parallel, join before d + 1.
        </text>

        <rect
          x="396"
          y="102"
          width="276"
          height="66"
          fill="none"
          stroke="var(--ink-2)"
          strokeWidth="1"
          strokeDasharray="4 3"
        />
        <text x="410" y="122" fill="var(--ink)" fontSize="11.5" fontFamily="var(--font-serif)">
          <tspan fontWeight="600">Default:</tspan> arrival order (trace may vary)
        </text>
        <text x="410" y="142" fill="var(--ink)" fontSize="11.5" fontFamily="var(--font-serif)">
          <tspan fontFamily="var(--font-mono)" fontSize="10.5">
            --deterministic
          </tspan>
          : single-worker order
        </text>
        <text x="410" y="159" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          same trace &amp; state IDs at any worker count
        </text>
      </svg>
      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 1.</span> Breadth-first exploration finishes one full depth
        across all workers before starting the next, so invariant counterexamples,{' '}
        <code className="t-mono text-[0.9em]">reach</code> witnesses, and deadlocks always have minimum length.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Figure 2 — Fingerprint mode vs. --exact
   ========================================================================== */
export function FingerprintExactFigure() {
  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 326"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Diagram comparing default 128-bit fingerprint mode with --exact mode, plus a log-scale comparison at one billion states: the 64-bit birthday reference bound is about 2.7 times 10 to the minus 2 (roughly 1 in 37), while Talia's 128-bit POLYVAL reference bound at 10 blocks is about 1.5 times 10 to the minus 20, roughly 1.8 times 10 to the 18 times smaller."
      >
        <defs>
          <StealthArrow id="tk-fp-arr" />
          <StealthArrow id="tk-fp-err" color="var(--violation)" />
          <StealthArrow id="tk-fp-ok" color="var(--holds)" />
        </defs>

        {/* Row 1: Default fingerprint mode */}
        <g transform="translate(0, 8)">
          <text x="6" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
            Default (fingerprint mode)
          </text>

          <rect x="6" y="30" width="94" height="36" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
          <text x="53" y="52" textAnchor="middle" fill="var(--ink)" fontSize="11.5" fontFamily="var(--font-serif)">
            new state <tspan fontStyle="italic">s</tspan>
          </text>

          <line x1="100" y1="48" x2="152" y2="48" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-fp-arr)" />
          <text
            x="126"
            y="40"
            textAnchor="middle"
            fill="var(--muted)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            hash
          </text>

          <rect x="156" y="30" width="132" height="36" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
          <text x="222" y="52" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
            128-bit fp(s)
          </text>

          <line x1="288" y1="48" x2="344" y2="48" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-fp-arr)" />
          <text
            x="316"
            y="40"
            textAnchor="middle"
            fill="var(--muted)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            lookup
          </text>

          <rect x="348" y="30" width="120" height="36" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
          <text x="408" y="52" textAnchor="middle" fill="var(--ink)" fontSize="11.5" fontFamily="var(--font-serif)">
            seen fingerprints
          </text>

          <line
            x1="468"
            y1="48"
            x2="520"
            y2="48"
            stroke="var(--violation)"
            strokeWidth="1.1"
            markerEnd="url(#tk-fp-err)"
          />
          <text
            x="494"
            y="40"
            textAnchor="middle"
            fill="var(--violation)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            hit
          </text>

          <rect
            x="524"
            y="30"
            width="150"
            height="36"
            fill="none"
            stroke="var(--violation)"
            strokeWidth="1"
            strokeDasharray="3 2.5"
          />
          <text x="599" y="46" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-serif)">
            treat <tspan fontStyle="italic">s</tspan> as visited
          </text>
          <text
            x="599"
            y="60"
            textAnchor="middle"
            fill="var(--violation)"
            fontSize="10"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            collision can hide new state
          </text>
        </g>

        {/* Subtle divider between the two modes */}
        <line x1="6" y1="98" x2="674" y2="98" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />

        {/* Row 2: --exact mode */}
        <g transform="translate(0, 114)">
          <text x="6" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
            Exact mode (
            <tspan fontFamily="var(--font-mono)" fontSize="10.5">
              --exact
            </tspan>
            , temporal, or unproved view)
          </text>

          <rect x="6" y="30" width="94" height="36" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
          <text x="53" y="52" textAnchor="middle" fill="var(--ink)" fontSize="11.5" fontFamily="var(--font-serif)">
            new state <tspan fontStyle="italic">s</tspan>
          </text>

          <line x1="100" y1="48" x2="152" y2="48" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-fp-arr)" />
          <text
            x="126"
            y="40"
            textAnchor="middle"
            fill="var(--muted)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            index
          </text>

          <rect x="156" y="30" width="132" height="36" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
          <text x="222" y="52" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
            128-bit fp(s)
          </text>

          <line x1="288" y1="48" x2="344" y2="48" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-fp-arr)" />
          <text
            x="316"
            y="40"
            textAnchor="middle"
            fill="var(--muted)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            hit
          </text>

          <rect x="348" y="30" width="144" height="36" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
          <text x="420" y="46" textAnchor="middle" fill="var(--ink)" fontSize="11.5" fontFamily="var(--font-serif)">
            compare full bytes
          </text>
          <text
            x="420"
            y="60"
            textAnchor="middle"
            fill="var(--muted)"
            fontSize="10"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            RAM or spilled state table
          </text>

          <line x1="492" y1="48" x2="540" y2="48" stroke="var(--holds)" strokeWidth="1.1" markerEnd="url(#tk-fp-ok)" />
          <text
            x="516"
            y="40"
            textAnchor="middle"
            fill="var(--holds)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            exact
          </text>

          <rect x="544" y="30" width="130" height="36" fill="none" stroke="var(--holds)" strokeWidth="1" />
          <text x="609" y="46" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-serif)">
            equal → drop
          </text>
          <text x="609" y="60" textAnchor="middle" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-serif)">
            differs → store <tspan fontStyle="italic">s</tspan>
          </text>
        </g>

        {/* Row 3: Log-scale collision reference comparison at N = 10^9 states */}
        <g transform="translate(0, 206)">
          <line x1="6" y1="0" x2="674" y2="0" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />
          <text x="6" y="24" fill="var(--ink-2)" fontSize="11.5" fontFamily="var(--font-serif)" fontStyle="italic">
            Reference bound at N = 10⁹ states (log scale, random hash keys):
          </text>

          {/* Log axis from 10^0 (x=28) down to 10^-22: 28.2 px per decade */}
          <line x1="28" y1="72" x2="656" y2="72" stroke="var(--ink-2)" strokeWidth="1.1" />
          {[0, -5, -10, -15, -20].map((exp) => {
            const x = 28 + Math.abs(exp) * 28.2;
            return (
              <g key={exp}>
                <line x1={x} y1="67" x2={x} y2="77" stroke="var(--rule-strong)" strokeWidth="1" />
                <text x={x} y="92" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
                  10^{exp}
                </text>
              </g>
            );
          })}

          {/* 64-bit marker at 2.71e-2 (log10 ≈ -1.57 -> x = 72) */}
          <circle cx="72" cy="72" r="4.2" fill="var(--violation)" />
          <line x1="72" y1="54" x2="72" y2="66" stroke="var(--violation)" strokeWidth="1" />
          <text x="72" y="48" textAnchor="start" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-mono)">
            64-bit (TLC): ≈ 2.7 × 10⁻² (≈ 1 in 37)
          </text>

          {/* 128-bit marker at 1.47e-20 (log10 ≈ -19.83 -> x = 587) */}
          <circle cx="587" cy="72" r="4.2" fill="var(--holds)" />
          <line x1="587" y1="54" x2="587" y2="66" stroke="var(--holds)" strokeWidth="1" />
          <text x="656" y="48" textAnchor="end" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-mono)">
            128-bit POLYVAL (10 blocks): ≈ 1.5 × 10⁻²⁰
          </text>

          {/* Span arrow between 64-bit and 128-bit */}
          <line x1="80" y1="72" x2="577" y2="72" stroke="var(--holds)" strokeWidth="1.2" markerEnd="url(#tk-fp-ok)" />
          <text
            x="330"
            y="112"
            textAnchor="middle"
            fill="var(--ink-2)"
            fontSize="11"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            ≈ 1.8 × 10¹⁸ times smaller than the 64-bit birthday floor
          </text>
        </g>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 338"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Vertical comparison of fingerprint mode versus exact mode, with 64-bit versus 128-bit reference bounds at one billion states."
      >
        <defs>
          <StealthArrow id="tk-fp-t" />
          <StealthArrow id="tk-fp-t-err" color="var(--violation)" />
          <StealthArrow id="tk-fp-t-ok" color="var(--holds)" />
        </defs>

        <text x="8" y="16" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          Default (fingerprint mode)
        </text>
        <rect x="8" y="26" width="96" height="34" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <text x="56" y="47" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
          128-bit fp(s)
        </text>
        <line
          x1="104"
          y1="43"
          x2="146"
          y2="43"
          stroke="var(--violation)"
          strokeWidth="1.1"
          markerEnd="url(#tk-fp-t-err)"
        />
        <text
          x="125"
          y="36"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          hit
        </text>
        <rect
          x="150"
          y="26"
          width="182"
          height="34"
          fill="none"
          stroke="var(--violation)"
          strokeWidth="1"
          strokeDasharray="3 2.5"
        />
        <text x="241" y="41" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-serif)">
          treat as visited
        </text>
        <text
          x="241"
          y="54"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          collision can hide new state
        </text>

        <line x1="8" y1="82" x2="332" y2="82" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />

        <text x="8" y="106" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          Exact (
          <tspan fontFamily="var(--font-mono)" fontSize="10.5">
            --exact
          </tspan>
          , temporal, unproved view)
        </text>
        <rect x="8" y="116" width="96" height="34" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <text x="56" y="137" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
          128-bit fp(s)
        </text>
        <line x1="104" y1="133" x2="146" y2="133" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-fp-t)" />
        <text
          x="125"
          y="126"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          hit
        </text>
        <rect x="150" y="116" width="182" height="34" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <text x="241" y="137" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-serif)">
          compare full state bytes
        </text>

        <line
          x1="241"
          y1="150"
          x2="241"
          y2="176"
          stroke="var(--holds)"
          strokeWidth="1.1"
          markerEnd="url(#tk-fp-t-ok)"
        />
        <rect x="150" y="180" width="182" height="44" fill="none" stroke="var(--holds)" strokeWidth="1" />
        <text x="241" y="198" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-serif)">
          bytes equal → drop
        </text>
        <text x="241" y="214" textAnchor="middle" fill="var(--holds)" fontSize="11" fontFamily="var(--font-serif)">
          bytes differ → keep both
        </text>

        {/* Phone: 64-bit vs 128-bit at 10^9 */}
        <g transform="translate(0, 240)">
          <line x1="8" y1="0" x2="332" y2="0" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />
          <text x="8" y="20" fill="var(--ink-2)" fontSize="11" fontFamily="var(--font-serif)" fontStyle="italic">
            Reference bound at N = 10⁹ states:
          </text>
          <text x="8" y="42" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-mono)">
            64-bit (TLC): ≈ 2.7 × 10⁻² (≈ 1 in 37)
          </text>
          <text x="8" y="62" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-mono)">
            128-bit (Talia, 10 blk): ≈ 1.5 × 10⁻²⁰
          </text>
          <text x="8" y="82" fill="var(--muted)" fontSize="11" fontFamily="var(--font-serif)" fontStyle="italic">
            ≈ 1.8 × 10¹⁸ times smaller than 64-bit
          </text>
        </g>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 2.</span> Fingerprint mode compares only 128-bit hashes.{' '}
        <code className="t-mono text-[0.9em]">--exact</code> confirms every hash hit against the full encoded state so
        no state is ever dropped on a collision. At 1 billion states, Talia&rsquo;s 128-bit POLYVAL reference bound is
        roughly 1.8 × 10¹⁸ times smaller than the 64-bit birthday floor.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Figure 3 — Memory budget, disk spill, and stop thresholds
   ========================================================================== */
export function MemorySpillFigure() {
  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 238"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Diagram of the native engine's memory: from 75% of the memory limit the level, the frontier, the seen set, the state table and the parent links move to temporary files; a liveness check writes its edges to files from the start and keeps part of the data of its search for cycles in memory; the run stops at the limit, and the hard stop is at the limit plus the larger of a quarter of the limit and 64 MB."
      >
        <defs>
          <StealthArrow id="tk-mem-arr" />
          <StealthArrow id="tk-mem-muted" color="var(--muted)" />
        </defs>

        {/* RAM box */}
        <rect x="12" y="12" width="286" height="94" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <line x1="12" y1="35" x2="298" y2="35" stroke="var(--rule-strong)" strokeWidth="0.9" />
        <text x="24" y="28" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          In RAM
        </text>
        <text x="24" y="55" fill="var(--ink-2)" fontSize="11.5" fontFamily="var(--font-serif)">
          Liveness: part of cycle search (stays)
        </text>
        <text x="24" y="73" fill="var(--ink-2)" fontSize="11.5" fontFamily="var(--font-serif)">
          Search state not yet moved to disk
        </text>

        {/* Dashed spill arrow right */}
        <line
          x1="298"
          y1="59"
          x2="392"
          y2="59"
          stroke="var(--muted)"
          strokeWidth="1.1"
          strokeDasharray="3.5 2.5"
          markerEnd="url(#tk-mem-muted)"
        />
        <text
          x="345"
          y="49"
          textAnchor="middle"
          fill="var(--mark-ink)"
          fontSize="10.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          at 75% of limit
        </text>
        <text
          x="345"
          y="75"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          moves to disk
        </text>

        {/* Disk spill box */}
        <rect
          x="396"
          y="12"
          width="272"
          height="94"
          fill="none"
          stroke="var(--ink-2)"
          strokeWidth="1"
          strokeDasharray="4 3"
        />
        <line x1="396" y1="35" x2="668" y2="35" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="4 3" />
        <text x="408" y="28" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          Disk spill files
        </text>
        <text x="408" y="55" fill="var(--ink-2)" fontSize="11.5" fontFamily="var(--font-serif)">
          Level, frontier, seen set, state table, parents
        </text>
        <text x="408" y="73" fill="var(--ink-2)" fontSize="11.5" fontFamily="var(--font-serif)">
          Liveness: its edges, from the start
        </text>
        <text x="408" y="91" fill="var(--muted)" fontSize="11" fontFamily="var(--font-serif)" fontStyle="italic">
          Removed on exit, failure, timeout, or Ctrl-C
        </text>

        {/* Bottom: memory threshold number line */}
        <g transform="translate(0, 134)">
          <text x="12" y="16" fill="var(--ink-2)" fontSize="11.5" fontFamily="var(--font-serif)" fontStyle="italic">
            Resident memory with --memory-limit (read every 10 ms):
          </text>

          <line x1="16" y1="46" x2="664" y2="46" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#tk-mem-arr)" />

          <line x1="16" y1="40" x2="16" y2="52" stroke="var(--ink-2)" strokeWidth="1.1" />
          <line x1="332" y1="38" x2="332" y2="54" stroke="var(--mark-ink)" strokeWidth="1.4" />
          <line x1="468" y1="38" x2="468" y2="54" stroke="var(--ink)" strokeWidth="1.4" />
          <line x1="644" y1="38" x2="644" y2="54" stroke="var(--violation)" strokeWidth="1.4" />

          <text
            x="174"
            y="38"
            textAnchor="middle"
            fill="var(--muted)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            before spill
          </text>
          <text
            x="400"
            y="38"
            textAnchor="middle"
            fill="var(--mark-ink)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            spilling
          </text>
          <text
            x="556"
            y="38"
            textAnchor="middle"
            fill="var(--violation)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            grace margin
          </text>

          <text x="16" y="68" textAnchor="middle" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-mono)">
            0
          </text>
          <text x="332" y="68" textAnchor="middle" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
            75%
          </text>
          <text x="332" y="83" textAnchor="middle" fill="var(--muted)" fontSize="11" fontFamily="var(--font-serif)">
            moves to disk begin
          </text>

          <text x="468" y="68" textAnchor="middle" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
            100%
          </text>
          <text x="468" y="83" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
            --memory-limit
          </text>

          <text x="644" y="68" textAnchor="end" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-mono)">
            125% (+64 MB min)
          </text>
          <text x="644" y="83" textAnchor="end" fill="var(--muted)" fontSize="11" fontFamily="var(--font-serif)">
            hard stop, ends run
          </text>
        </g>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 332"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Diagram of the native engine's memory: from 75% of the memory limit the level, the frontier, the seen set, the state table and the parent links move to temporary files; a liveness check writes its edges to files from the start and keeps part of the data of its search for cycles in memory; the run stops at the limit, and the hard stop is at the limit plus the larger of a quarter of the limit and 64 MB."
      >
        <defs>
          <StealthArrow id="tk-mem-t" />
          <StealthArrow id="tk-mem-t-m" color="var(--muted)" />
        </defs>

        <rect x="8" y="8" width="324" height="76" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <line x1="8" y1="30" x2="332" y2="30" stroke="var(--rule-strong)" strokeWidth="0.9" />
        <text x="18" y="23" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          In RAM
        </text>
        <text x="18" y="50" fill="var(--ink-2)" fontSize="11" fontFamily="var(--font-serif)">
          Liveness: part of cycle search (stays)
        </text>
        <text x="18" y="68" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          Search state not yet moved to disk
        </text>

        <line
          x1="112"
          y1="84"
          x2="112"
          y2="116"
          stroke="var(--muted)"
          strokeWidth="1"
          strokeDasharray="3 2.5"
          markerEnd="url(#tk-mem-t-m)"
        />
        <text x="122" y="99" fill="var(--mark-ink)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          at 75% of limit
        </text>
        <text x="122" y="113" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          moves to disk
        </text>

        <rect
          x="8"
          y="120"
          width="324"
          height="92"
          fill="none"
          stroke="var(--ink-2)"
          strokeWidth="1"
          strokeDasharray="4 3"
        />
        <line x1="8" y1="142" x2="332" y2="142" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="4 3" />
        <text x="18" y="135" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          Disk spill files
        </text>
        <text x="18" y="162" fill="var(--ink-2)" fontSize="11" fontFamily="var(--font-serif)">
          Level, frontier, seen set, state table, parents
        </text>
        <text x="18" y="180" fill="var(--ink-2)" fontSize="11" fontFamily="var(--font-serif)">
          Liveness: its edges, from the start
        </text>
        <text x="18" y="198" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          Removed on exit, failure, timeout, or Ctrl-C
        </text>

        <g transform="translate(0, 232)">
          <text x="8" y="10" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            Resident memory with --memory-limit (read every 10 ms):
          </text>
          <line x1="12" y1="40" x2="326" y2="40" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#tk-mem-t)" />
          <line x1="12" y1="34" x2="12" y2="46" stroke="var(--ink-2)" strokeWidth="1.1" />
          <line x1="154" y1="32" x2="154" y2="48" stroke="var(--mark-ink)" strokeWidth="1.4" />
          <line x1="226" y1="32" x2="226" y2="48" stroke="var(--ink)" strokeWidth="1.4" />
          <line x1="306" y1="32" x2="306" y2="48" stroke="var(--violation)" strokeWidth="1.4" />

          <text
            x="83"
            y="31"
            textAnchor="middle"
            fill="var(--muted)"
            fontSize="9.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            before spill
          </text>
          <text
            x="190"
            y="31"
            textAnchor="middle"
            fill="var(--mark-ink)"
            fontSize="9.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            spilling
          </text>
          <text
            x="266"
            y="31"
            textAnchor="middle"
            fill="var(--violation)"
            fontSize="9.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            grace
          </text>

          <text x="12" y="61" textAnchor="middle" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
            0
          </text>
          <text x="154" y="61" textAnchor="middle" fill="var(--ink)" fontSize="9.5" fontFamily="var(--font-mono)">
            75%
          </text>
          <text x="154" y="75" textAnchor="middle" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)">
            moves begin
          </text>
          <text x="226" y="61" textAnchor="middle" fill="var(--ink)" fontSize="9.5" fontFamily="var(--font-mono)">
            100%
          </text>
          <text x="226" y="75" textAnchor="middle" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)">
            limit
          </text>
          <text x="330" y="61" textAnchor="end" fill="var(--violation)" fontSize="9.5" fontFamily="var(--font-mono)">
            125%
          </text>
          <text x="330" y="75" textAnchor="end" fill="var(--violation)" fontSize="9.5" fontFamily="var(--font-mono)">
            (+64 MB min)
          </text>
          <text x="330" y="89" textAnchor="end" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)">
            hard stop, ends run
          </text>
        </g>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 3.</span> From 75% of the memory limit, the level, the
        frontier, the seen set, the state table and the parent links move to temporary files. With{' '}
        <code className="t-mono text-[0.9em]">--memory-limit</code> the run stops at the limit. Without it, the moves
        start at 3/4 of physical RAM and the run stops at 90% of it.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Figure 4 — Post-BFS liveness pass and timeout checkpoints
   ========================================================================== */
export function LivenessPassFigure() {
  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 182"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Diagram of post-BFS liveness checking: reachable state graph feeds a parallel atom pass, then a single-threaded product and cycle search that keeps part of its data in memory, outputting Holds or a lasso trace, with cooperative --timeout checkpoints between major phases."
      >
        <defs>
          <StealthArrow id="tk-lv-arr" />
          <StealthArrow id="tk-lv-ok" color="var(--holds)" />
          <StealthArrow id="tk-lv-err" color="var(--violation)" />
        </defs>

        {/* Timeout checkpoint vertical dashed lines */}
        <line x1="168" y1="14" x2="168" y2="148" stroke="var(--rule)" strokeWidth="1" strokeDasharray="2 3" />
        <line x1="336" y1="14" x2="336" y2="148" stroke="var(--rule)" strokeWidth="1" strokeDasharray="2 3" />
        <text x="168" y="166" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          --timeout check
        </text>
        <text x="336" y="166" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          --timeout check
        </text>

        {/* Box 1: Reachable graph */}
        <rect x="8" y="34" width="136" height="72" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <text
          x="76"
          y="58"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="12"
          fontWeight="600"
          fontFamily="var(--font-serif)"
        >
          Reachable graph
        </text>
        <text x="76" y="76" textAnchor="middle" fill="var(--ink-2)" fontSize="11" fontFamily="var(--font-serif)">
          states; edges in files
        </text>
        <text
          x="76"
          y="93"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          on disk past the threshold
        </text>

        <line x1="144" y1="70" x2="188" y2="70" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lv-arr)" />

        {/* Box 2: Atom evaluation */}
        <rect x="192" y="34" width="122" height="72" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <text
          x="253"
          y="58"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="12"
          fontWeight="600"
          fontFamily="var(--font-serif)"
        >
          Atom pass
        </text>
        <text x="253" y="76" textAnchor="middle" fill="var(--ink-2)" fontSize="11" fontFamily="var(--font-serif)">
          all workers
        </text>
        <text
          x="253"
          y="93"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          state predicates
        </text>

        <line x1="314" y1="70" x2="358" y2="70" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lv-arr)" />

        {/* Box 3: Product + SCC (1 thread, RAM only) */}
        <rect x="362" y="26" width="176" height="88" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <line x1="362" y1="48" x2="538" y2="48" stroke="var(--rule-strong)" strokeWidth="0.9" />
        <text x="372" y="41" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          Product + SCC
        </text>
        <text
          x="528"
          y="41"
          textAnchor="end"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          1 thread
        </text>
        <text x="372" y="68" fill="var(--ink-2)" fontSize="11.5" fontFamily="var(--font-serif)">
          graph × property automaton
        </text>
        <text x="372" y="85" fill="var(--ink-2)" fontSize="11.5" fontFamily="var(--font-serif)">
          part of its data stays in RAM
        </text>
        <text x="372" y="102" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          large phase can overrun timeout
        </text>

        {/* Outcome branches */}
        <path d="M538 56 L584 42" fill="none" stroke="var(--holds)" strokeWidth="1.1" markerEnd="url(#tk-lv-ok)" />
        <text x="592" y="40" fill="var(--holds)" fontSize="11.5" fontFamily="var(--font-mono)">
          Holds
        </text>
        <text x="592" y="55" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)">
          + fairness deps
        </text>

        <path d="M538 84 L584 98" fill="none" stroke="var(--violation)" strokeWidth="1.1" markerEnd="url(#tk-lv-err)" />
        {/* Tiny lasso sketch */}
        <circle cx="596" cy="98" r="3" fill="var(--ink-2)" />
        <line x1="599" y1="98" x2="615" y2="98" stroke="var(--violation)" strokeWidth="1.1" />
        <circle cx="618" cy="98" r="3" fill="var(--violation)" />
        <path d="M621 98 C634 86, 634 110, 621 98" fill="none" stroke="var(--violation)" strokeWidth="1.1" />
        <text x="638" y="101" fill="var(--violation)" fontSize="11.5" fontFamily="var(--font-mono)">
          Lasso
        </text>
        <text x="592" y="116" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)">
          loop + diagnosis
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 242"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Vertical diagram of post-BFS liveness checking and cooperative timeout checkpoints."
      >
        <defs>
          <StealthArrow id="tk-lv-t" />
        </defs>

        <rect x="16" y="8" width="308" height="44" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <text x="26" y="27" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-serif)">
          Reachable graph → Atom pass (all workers)
        </text>
        <text x="26" y="43" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          Edges in files; state predicates after the search
        </text>

        <line x1="170" y1="52" x2="170" y2="82" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lv-t)" />
        <text x="180" y="71" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          --timeout checkpoint
        </text>

        <rect x="16" y="86" width="308" height="76" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <line x1="16" y1="108" x2="324" y2="108" stroke="var(--rule-strong)" strokeWidth="0.9" />
        <text x="26" y="101" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          Product + SCC cycle search
        </text>
        <text
          x="314"
          y="101"
          textAnchor="end"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          1 thread
        </text>
        <text x="26" y="128" fill="var(--ink-2)" fontSize="11.5" fontFamily="var(--font-serif)">
          Part of the data of the search stays in RAM
        </text>
        <text x="26" y="147" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          One large SCC phase can overrun --timeout before stopping
        </text>

        <line x1="106" y1="162" x2="106" y2="188" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lv-t)" />
        <line x1="234" y1="162" x2="234" y2="188" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lv-t)" />

        <text x="106" y="206" textAnchor="middle" fill="var(--holds)" fontSize="11.5" fontFamily="var(--font-mono)">
          Holds
        </text>
        <text x="106" y="222" textAnchor="middle" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)">
          + fairness deps
        </text>
        <text x="234" y="206" textAnchor="middle" fill="var(--violation)" fontSize="11.5" fontFamily="var(--font-mono)">
          Lasso
        </text>
        <text x="234" y="222" textAnchor="middle" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)">
          loop + diagnosis
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 4.</span> Liveness runs after exploration finishes. Talia
        checks <code className="t-mono text-[0.9em]">--timeout</code> between major phases. The search for cycles runs
        on one thread and keeps part of its data in memory.
      </figcaption>
    </figure>
  );
}
