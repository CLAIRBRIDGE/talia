/* Flat monograph schematics for docs/learn/how-checking-works.mdx and docs/learn/properties.mdx.
   - ExplicitVsSymbolicFigure: explicit-state BFS graph traversal vs. symbolic SMT formula unrolling.
   - PropertyKindsFigure: what invariant, reach, and temporal check on the reachable state graph. */

function StealthArrow({ id, color = 'var(--ink-2)' }: { id: string; color?: string }) {
  return (
    <marker id={id} viewBox="0 0 8 6" refX="7.2" refY="3" markerWidth="7" markerHeight="5.5" orient="auto">
      <path d="M0 0.4 L7.4 3 L0 5.6 L1.9 3 Z" fill={color} />
    </marker>
  );
}

/* ==========================================================================
   How checking works — Explicit-state BFS vs. symbolic SMT unrolling
   ========================================================================== */
export function ExplicitVsSymbolicFigure() {
  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 218"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Comparison of explicit-state checking and symbolic checking: explicit-state explores concrete states breadth-first layer by layer from Init; symbolic checking encodes all k-step runs as one logical formula and asks an SMT solver for a violating assignment."
      >
        <defs>
          <StealthArrow id="tk-hw-arr" />
          <StealthArrow id="tk-hw-err" color="var(--violation)" />
          <StealthArrow id="tk-hw-ok" color="var(--holds)" />
        </defs>

        {/* LEFT: Explicit-state BFS */}
        <g>
          <text x="6" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
            Explicit-state (native, TLC)
          </text>
          <text
            x="306"
            y="18"
            textAnchor="end"
            fill="var(--muted)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            visits concrete states
          </text>

          {/* Depth guides */}
          {[48, 126, 204, 282].map((x, d) => (
            <g key={x}>
              <line x1={x} y1="34" x2={x} y2="162" stroke="var(--rule)" strokeWidth="0.7" strokeDasharray="2 3" />
              <text
                x={x}
                y="178"
                textAnchor="middle"
                fill="var(--muted)"
                fontSize="10"
                fontFamily="var(--font-serif)"
                fontStyle="italic"
              >
                d = {d}
              </text>
            </g>
          ))}

          {/* Edges */}
          <line x1="54" y1="98" x2="118" y2="68" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-arr)" />
          <line x1="54" y1="98" x2="118" y2="128" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-arr)" />
          <line x1="132" y1="65" x2="196" y2="54" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-arr)" />
          <line x1="132" y1="65" x2="196" y2="96" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-arr)" />
          <line x1="132" y1="131" x2="196" y2="100" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-arr)" />
          <line x1="132" y1="131" x2="196" y2="144" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-arr)" />
          <line x1="210" y1="54" x2="274" y2="66" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-arr)" />
          <line
            x1="210"
            y1="98"
            x2="274"
            y2="122"
            stroke="var(--violation)"
            strokeWidth="1.2"
            markerEnd="url(#tk-hw-err)"
          />

          {/* Nodes */}
          <circle cx="48" cy="98" r="5.5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.3" />
          <text
            x="48"
            y="84"
            textAnchor="middle"
            fill="var(--ink)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            Init
          </text>

          <circle cx="126" cy="65" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
          <circle cx="126" cy="131" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
          <circle cx="204" cy="54" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
          <circle cx="204" cy="98" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
          <circle cx="204" cy="144" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
          <circle cx="282" cy="66" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
          <circle cx="282" cy="124" r="5.5" fill="var(--violation)" stroke="var(--violation)" strokeWidth="1.2" />
          <text
            x="282"
            y="145"
            textAnchor="middle"
            fill="var(--violation)"
            fontSize="10"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            ¬Inv
          </text>

          <text x="6" y="204" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)">
            Cost scales with reachable states (complete graph + liveness).
          </text>
        </g>

        {/* Center hairline */}
        <line x1="334" y1="14" x2="334" y2="206" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />

        {/* RIGHT: Symbolic SMT */}
        <g transform="translate(356, 0)">
          <text x="0" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
            Symbolic (Z3, Apalache)
          </text>
          <text
            x="318"
            y="18"
            textAnchor="end"
            fill="var(--muted)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            solves one formula
          </text>

          {/* Symbolic state sets */}
          {[
            { x: 34, label: 's₀', sub: 'Init' },
            { x: 118, label: 's₁', sub: 'Next' },
            { x: 202, label: 's₂', sub: 'Next' },
            { x: 286, label: 'sₖ', sub: '¬Inv' },
          ].map((s, i) => (
            <g key={s.label}>
              <rect
                x={s.x - 24}
                y="54"
                width="48"
                height="62"
                fill="none"
                stroke={i === 3 ? 'var(--violation)' : 'var(--ink)'}
                strokeWidth={i === 3 ? '1.25' : '1.05'}
                strokeDasharray={i === 0 ? undefined : '3 2.5'}
              />
              <text
                x={s.x}
                y="82"
                textAnchor="middle"
                fill={i === 3 ? 'var(--violation)' : 'var(--ink)'}
                fontSize="12"
                fontFamily="var(--font-serif)"
                fontStyle="italic"
              >
                {s.label}
              </text>
              <text
                x={s.x}
                y="102"
                textAnchor="middle"
                fill={i === 3 ? 'var(--violation)' : 'var(--muted)'}
                fontSize="10"
                fontFamily="var(--font-mono)"
              >
                {s.sub}
              </text>
            </g>
          ))}

          {/* Arrows between symbolic copies */}
          <line x1="58" y1="85" x2="92" y2="85" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-arr)" />
          <line x1="142" y1="85" x2="176" y2="85" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-arr)" />
          <line
            x1="226"
            y1="85"
            x2="260"
            y2="85"
            stroke="var(--ink-2)"
            strokeWidth="1"
            strokeDasharray="2 3"
            markerEnd="url(#tk-hw-arr)"
          />

          {/* Solver outcome bracket */}
          <line x1="10" y1="138" x2="310" y2="138" stroke="var(--rule-strong)" strokeWidth="0.9" />
          <text x="160" y="156" textAnchor="middle" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
            SAT ⇒ shortest trace; UNSAT ⇒ none at length <tspan fontStyle="italic">k</tspan>
          </text>
          <text
            x="160"
            y="174"
            textAnchor="middle"
            fill="var(--holds)"
            fontSize="10"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            or --inductive: proves Inv for all depths at once
          </text>

          <text x="0" y="204" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)">
            Cost scales with formula hardness, not state count.
          </text>
        </g>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 272"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Comparison of explicit-state checking (layer-by-layer BFS graph) and symbolic checking (one SMT formula over symbolic state copies)."
      >
        <defs>
          <StealthArrow id="tk-hw-m-arr" />
          <StealthArrow id="tk-hw-m-err" color="var(--violation)" />
        </defs>

        <text x="6" y="16" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          Explicit-state (BFS over concrete states)
        </text>
        <line x1="40" y1="68" x2="112" y2="46" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-m-arr)" />
        <line x1="40" y1="68" x2="112" y2="90" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-m-arr)" />
        <line x1="126" y1="44" x2="196" y2="44" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-m-arr)" />
        <line x1="126" y1="92" x2="196" y2="74" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-m-arr)" />
        <line
          x1="210"
          y1="74"
          x2="280"
          y2="82"
          stroke="var(--violation)"
          strokeWidth="1.2"
          markerEnd="url(#tk-hw-m-err)"
        />
        <circle cx="34" cy="68" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.3" />
        <text x="34" y="92" textAnchor="middle" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-serif)">
          Init
        </text>
        <circle cx="120" cy="44" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
        <circle cx="120" cy="92" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
        <circle cx="204" cy="44" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
        <circle cx="204" cy="74" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
        <circle cx="288" cy="84" r="5.5" fill="var(--violation)" />
        <text
          x="288"
          y="104"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10.5"
          fontFamily="var(--font-serif)"
        >
          ¬Inv
        </text>

        <line x1="6" y1="126" x2="334" y2="126" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />

        <text x="6" y="148" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          Symbolic (one SMT formula over steps 0…k)
        </text>
        {[
          { x: 40, l: 's₀', s: 'Init' },
          { x: 124, l: 's₁', s: 'Next' },
          { x: 208, l: 's₂', s: 'Next' },
          { x: 292, l: 'sₖ', s: '¬Inv' },
        ].map((b, i) => (
          <g key={b.l}>
            <rect
              x={b.x - 24}
              y="164"
              width="48"
              height="52"
              fill="none"
              stroke={i === 3 ? 'var(--violation)' : 'var(--ink)'}
              strokeWidth="1.1"
              strokeDasharray={i === 0 ? undefined : '3 2.5'}
            />
            <text
              x={b.x}
              y="186"
              textAnchor="middle"
              fill={i === 3 ? 'var(--violation)' : 'var(--ink)'}
              fontSize="11.5"
              fontFamily="var(--font-serif)"
              fontStyle="italic"
            >
              {b.l}
            </text>
            <text
              x={b.x}
              y="204"
              textAnchor="middle"
              fill={i === 3 ? 'var(--violation)' : 'var(--muted)'}
              fontSize="10"
              fontFamily="var(--font-mono)"
            >
              {b.s}
            </text>
          </g>
        ))}
        <line x1="64" y1="190" x2="98" y2="190" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-m-arr)" />
        <line x1="148" y1="190" x2="182" y2="190" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-hw-m-arr)" />
        <line
          x1="232"
          y1="190"
          x2="266"
          y2="190"
          stroke="var(--ink-2)"
          strokeWidth="1"
          strokeDasharray="2 3"
          markerEnd="url(#tk-hw-m-arr)"
        />
        <text x="6" y="242" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
          SAT gives a shortest trace; UNSAT proves none at depth k.
        </text>
        <text x="6" y="260" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          --inductive proves safety for all depths without unrolling.
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 1.</span> Explicit-state checking enumerates reachable states
        layer by layer. Symbolic checking encodes every <span className="italic">k</span>-step run in one logical
        formula, so state-space size does not add nodes to the search.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Properties — What invariant, reach, and temporal ask on the state graph
   ========================================================================== */
export function PropertyKindsFigure() {
  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 180"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Three property kinds on a state graph: invariant checks every reachable state holds P; reach looks for one shortest witness path to a state where P holds; temporal checks every infinite run and fails on a repeating lasso."
      >
        <defs>
          <StealthArrow id="tk-pr-arr" />
          <StealthArrow id="tk-pr-ok" color="var(--holds)" />
          <StealthArrow id="tk-pr-err" color="var(--violation)" />
        </defs>

        {/* Panel 1: invariant */}
        <g>
          <text x="6" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-mono)">
            invariant
          </text>
          <text x="6" y="34" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            every reachable state holds P
          </text>

          <line x1="32" y1="88" x2="86" y2="64" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-pr-arr)" />
          <line x1="32" y1="88" x2="86" y2="112" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-pr-arr)" />
          <line x1="100" y1="62" x2="158" y2="62" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-pr-arr)" />
          <line
            x1="100"
            y1="114"
            x2="158"
            y2="114"
            stroke="var(--violation)"
            strokeWidth="1.2"
            markerEnd="url(#tk-pr-err)"
          />

          <circle cx="26" cy="88" r="5" fill="var(--holds-soft)" stroke="var(--holds)" strokeWidth="1.2" />
          <circle cx="94" cy="62" r="4.5" fill="var(--holds-soft)" stroke="var(--holds)" strokeWidth="1.1" />
          <circle cx="94" cy="114" r="4.5" fill="var(--holds-soft)" stroke="var(--holds)" strokeWidth="1.1" />
          <circle cx="166" cy="62" r="4.5" fill="var(--holds-soft)" stroke="var(--holds)" strokeWidth="1.1" />
          <circle cx="166" cy="114" r="5.5" fill="var(--violation)" />
          <text
            x="166"
            y="134"
            textAnchor="middle"
            fill="var(--violation)"
            fontSize="10"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            breaks P
          </text>
          <text x="6" y="164" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
            Fails ⇒ shortest counterexample
          </text>
        </g>

        <line x1="220" y1="14" x2="220" y2="170" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />

        {/* Panel 2: reach */}
        <g transform="translate(238, 0)">
          <text x="0" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-mono)">
            reach
          </text>
          <text x="0" y="34" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            some reachable state holds P
          </text>

          <line x1="28" y1="88" x2="82" y2="64" stroke="var(--holds)" strokeWidth="1.3" markerEnd="url(#tk-pr-ok)" />
          <line x1="28" y1="88" x2="82" y2="112" stroke="var(--ink-2)" strokeWidth="0.9" markerEnd="url(#tk-pr-arr)" />
          <line x1="96" y1="62" x2="154" y2="62" stroke="var(--holds)" strokeWidth="1.3" markerEnd="url(#tk-pr-ok)" />
          <line
            x1="96"
            y1="114"
            x2="154"
            y2="114"
            stroke="var(--ink-2)"
            strokeWidth="0.9"
            markerEnd="url(#tk-pr-arr)"
          />

          <circle cx="22" cy="88" r="5" fill="var(--paper)" stroke="var(--holds)" strokeWidth="1.2" />
          <circle cx="90" cy="62" r="4.5" fill="var(--paper)" stroke="var(--holds)" strokeWidth="1.2" />
          <circle cx="90" cy="114" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1" />
          <circle cx="162" cy="62" r="5.5" fill="var(--holds)" />
          <circle cx="162" cy="114" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1" />
          <text
            x="162"
            y="82"
            textAnchor="middle"
            fill="var(--holds)"
            fontSize="10"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            witness
          </text>
          <text x="0" y="164" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
            Found ⇒ shortest witness trace
          </text>
        </g>

        <line x1="450" y1="14" x2="450" y2="170" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />

        {/* Panel 3: temporal */}
        <g transform="translate(468, 0)">
          <text x="0" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-mono)">
            temporal
          </text>
          <text x="0" y="34" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            every infinite run satisfies φ
          </text>

          <line x1="26" y1="98" x2="72" y2="98" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-pr-arr)" />
          <line
            x1="86"
            y1="98"
            x2="136"
            y2="98"
            stroke="var(--violation)"
            strokeWidth="1.2"
            markerEnd="url(#tk-pr-err)"
          />
          <line
            x1="150"
            y1="98"
            x2="188"
            y2="98"
            stroke="var(--violation)"
            strokeWidth="1.2"
            markerEnd="url(#tk-pr-err)"
          />
          <path
            d="M 196 92 C 196 56, 80 56, 80 90"
            fill="none"
            stroke="var(--violation)"
            strokeWidth="1.15"
            strokeDasharray="3.5 2.5"
            markerEnd="url(#tk-pr-err)"
          />
          <text
            x="138"
            y="60"
            textAnchor="middle"
            fill="var(--violation)"
            fontSize="10"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            repeats forever (lasso)
          </text>

          <circle cx="20" cy="98" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
          <circle cx="80" cy="98" r="5" fill="var(--paper)" stroke="var(--violation)" strokeWidth="1.3" />
          <circle cx="144" cy="98" r="4.5" fill="var(--paper)" stroke="var(--violation)" strokeWidth="1.1" />
          <circle cx="196" cy="98" r="5" fill="var(--violation)" />
          <text x="0" y="164" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
            Fails ⇒ lasso + fairness diagnosis
          </text>
        </g>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 242"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Three property kinds: invariant checks every reachable state, reach finds one shortest witness path, and temporal checks every infinite run."
      >
        <defs>
          <StealthArrow id="tk-pr-m-arr" />
          <StealthArrow id="tk-pr-m-ok" color="var(--holds)" />
          <StealthArrow id="tk-pr-m-err" color="var(--violation)" />
        </defs>

        {/* Row 1: invariant */}
        <text x="6" y="18" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-mono)">
          invariant
        </text>
        <text x="86" y="18" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          all reachable states hold P
        </text>
        <line x1="28" y1="44" x2="108" y2="44" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-pr-m-arr)" />
        <line
          x1="122"
          y1="44"
          x2="202"
          y2="44"
          stroke="var(--violation)"
          strokeWidth="1.2"
          markerEnd="url(#tk-pr-m-err)"
        />
        <circle cx="22" cy="44" r="5" fill="var(--holds-soft)" stroke="var(--holds)" strokeWidth="1.2" />
        <circle cx="116" cy="44" r="4.5" fill="var(--holds-soft)" stroke="var(--holds)" strokeWidth="1.1" />
        <circle cx="210" cy="44" r="5.5" fill="var(--violation)" />
        <text x="226" y="48" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          counterexample
        </text>

        <line x1="6" y1="74" x2="334" y2="74" stroke="var(--rule)" strokeWidth="0.8" strokeDasharray="2 4" />

        {/* Row 2: reach */}
        <text x="6" y="98" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-mono)">
          reach
        </text>
        <text x="58" y="98" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          one reachable state holds P
        </text>
        <line x1="28" y1="124" x2="108" y2="124" stroke="var(--holds)" strokeWidth="1.2" markerEnd="url(#tk-pr-m-ok)" />
        <line
          x1="122"
          y1="124"
          x2="202"
          y2="124"
          stroke="var(--holds)"
          strokeWidth="1.2"
          markerEnd="url(#tk-pr-m-ok)"
        />
        <circle cx="22" cy="124" r="5" fill="var(--paper)" stroke="var(--holds)" strokeWidth="1.2" />
        <circle cx="116" cy="124" r="4.5" fill="var(--paper)" stroke="var(--holds)" strokeWidth="1.2" />
        <circle cx="210" cy="124" r="5.5" fill="var(--holds)" />
        <text x="226" y="128" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          witness trace
        </text>

        <line x1="6" y1="154" x2="334" y2="154" stroke="var(--rule)" strokeWidth="0.8" strokeDasharray="2 4" />

        {/* Row 3: temporal */}
        <text x="6" y="178" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-mono)">
          temporal
        </text>
        <text x="78" y="178" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          every infinite run satisfies φ
        </text>
        <line x1="28" y1="216" x2="96" y2="216" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-pr-m-arr)" />
        <line
          x1="110"
          y1="216"
          x2="198"
          y2="216"
          stroke="var(--violation)"
          strokeWidth="1.2"
          markerEnd="url(#tk-pr-m-err)"
        />
        <path
          d="M 206 210 C 206 184, 104 184, 104 208"
          fill="none"
          stroke="var(--violation)"
          strokeWidth="1.15"
          strokeDasharray="3.5 2.5"
          markerEnd="url(#tk-pr-m-err)"
        />
        <circle cx="22" cy="216" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
        <circle cx="104" cy="216" r="5" fill="var(--paper)" stroke="var(--violation)" strokeWidth="1.3" />
        <circle cx="206" cy="216" r="5" fill="var(--violation)" />
        <text x="222" y="220" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          lasso cycle
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 1.</span> An{' '}
        <code className="t-mono text-[0.9em]">invariant</code> checks every reachable state,{' '}
        <code className="t-mono text-[0.9em]">reach</code> searches for one witness path, and{' '}
        <code className="t-mono text-[0.9em]">temporal</code> checks every infinite run (failing with a repeating
        lasso).
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   States and actions — The 6-state lift graph (floors 0..2 x Open/Closed)
   ========================================================================== */
export function LiftStateGraphFigure() {
  const floors = [
    { x: 136, f: 0, sClosed: 's₀', sOpen: 's₁' },
    { x: 356, f: 1, sClosed: 's₂', sOpen: 's₄' },
    { x: 576, f: 2, sClosed: 's₃', sOpen: 's₅' },
  ];
  const mFloors = [
    { x: 58, f: 0, sClosed: 's₀', sOpen: 's₁' },
    { x: 170, f: 1, sClosed: 's₂', sOpen: 's₄' },
    { x: 282, f: 2, sClosed: 's₃', sOpen: 's₅' },
  ];

  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 212"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Reachable state graph of lift.tal: six states arranged as three floors (0, 1, 2) by door state (Closed on top, Open on bottom). move transitions connect all three Closed states in both directions; open and close connect Closed and Open on each floor."
      >
        <defs>
          <StealthArrow id="tk-lf-arr" />
          <StealthArrow id="tk-lf-m" color="var(--muted)" />
        </defs>

        <text x="8" y="84" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          Closed
        </text>
        <text x="8" y="164" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          Open
        </text>

        <line x1="184" y1="74" x2="306" y2="74" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lf-arr)" />
        <line x1="308" y1="84" x2="186" y2="84" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lf-arr)" />
        <text x="246" y="67" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          move(1)
        </text>
        <text x="246" y="97" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          move(0)
        </text>

        <line x1="404" y1="74" x2="526" y2="74" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lf-arr)" />
        <line x1="528" y1="84" x2="406" y2="84" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lf-arr)" />
        <text x="466" y="67" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          move(2)
        </text>
        <text x="466" y="97" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          move(1)
        </text>

        <path
          d="M 142 60 C 204 24, 508 24, 570 60"
          fill="none"
          stroke="var(--muted)"
          strokeWidth="1"
          strokeDasharray="3 2.5"
          markerEnd="url(#tk-lf-m)"
        />
        <path
          d="M 564 62 C 504 34, 208 34, 148 62"
          fill="none"
          stroke="var(--muted)"
          strokeWidth="1"
          strokeDasharray="3 2.5"
          markerEnd="url(#tk-lf-m)"
        />
        <text x="356" y="16" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          move(2) / move(0)
        </text>

        {floors.map(({ x, f, sClosed, sOpen }) => (
          <g key={f}>
            <line
              x1={x - 6}
              y1="96"
              x2={x - 6}
              y2="142"
              stroke="var(--ink-2)"
              strokeWidth="1"
              markerEnd="url(#tk-lf-arr)"
            />
            <line
              x1={x + 6}
              y1="144"
              x2={x + 6}
              y2="98"
              stroke="var(--ink-2)"
              strokeWidth="1"
              markerEnd="url(#tk-lf-arr)"
            />
            <text x={x - 13} y="123" textAnchor="end" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
              open
            </text>
            <text x={x + 13} y="123" textAnchor="start" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
              close
            </text>

            <rect
              x={x - 46}
              y="62"
              width="92"
              height="34"
              fill={f === 0 ? 'var(--surface)' : 'var(--paper)'}
              stroke={f === 0 ? 'var(--ink)' : 'var(--ink-2)'}
              strokeWidth={f === 0 ? '1.5' : '1.05'}
            />
            <text x={x} y="83" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
              {sClosed}: f={f}
            </text>
            {f === 0 && (
              <text x={x - 46} y="54" fill="var(--ink)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
                init
              </text>
            )}

            <rect
              x={x - 46}
              y="144"
              width="92"
              height="34"
              fill="var(--paper)"
              stroke="var(--ink-2)"
              strokeWidth="1.05"
            />
            <text x={x} y="165" textAnchor="middle" fill="var(--ink-2)" fontSize="11" fontFamily="var(--font-mono)">
              {sOpen}: f={f}
            </text>
          </g>
        ))}

        <text x="356" y="200" textAnchor="middle" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)">
          6 reachable states, 12 transitions (open/close keep floor fixed; move requires door == Closed)
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 180"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Six reachable states of lift.tal across floors 0, 1, and 2 with Closed on top and Open below. A move goes between each two Closed states in both directions; open goes down and close goes up on each floor."
      >
        <defs>
          <StealthArrow id="tk-lf-m-arr" />
        </defs>
        <path
          d="M 60 38 C 108 4, 232 4, 280 38"
          fill="none"
          stroke="var(--muted)"
          strokeWidth="1"
          strokeDasharray="3 2.5"
          markerEnd="url(#tk-lf-m-arr)"
        />
        <path
          d="M 268 38 C 228 18, 112 18, 72 38"
          fill="none"
          stroke="var(--muted)"
          strokeWidth="1"
          strokeDasharray="3 2.5"
          markerEnd="url(#tk-lf-m-arr)"
        />
        <line x1="94" y1="49" x2="132" y2="49" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lf-m-arr)" />
        <line x1="132" y1="59" x2="94" y2="59" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lf-m-arr)" />
        <line x1="206" y1="49" x2="244" y2="49" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lf-m-arr)" />
        <line x1="244" y1="59" x2="206" y2="59" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-lf-m-arr)" />
        {mFloors.map(({ x, f, sClosed, sOpen }) => (
          <g key={f}>
            <line
              x1={x - 5}
              y1="70"
              x2={x - 5}
              y2="108"
              stroke="var(--ink-2)"
              strokeWidth="1"
              markerEnd="url(#tk-lf-m-arr)"
            />
            <line
              x1={x + 5}
              y1="110"
              x2={x + 5}
              y2="72"
              stroke="var(--ink-2)"
              strokeWidth="1"
              markerEnd="url(#tk-lf-m-arr)"
            />
            <rect
              x={x - 36}
              y="38"
              width="72"
              height="32"
              fill={f === 0 ? 'var(--surface)' : 'var(--paper)'}
              stroke={f === 0 ? 'var(--ink)' : 'var(--ink-2)'}
              strokeWidth={f === 0 ? '1.4' : '1.05'}
            />
            <text x={x} y="58" textAnchor="middle" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
              {sClosed}: f={f}
            </text>
            <rect
              x={x - 36}
              y="110"
              width="72"
              height="32"
              fill="var(--paper)"
              stroke="var(--ink-2)"
              strokeWidth="1.05"
            />
            <text x={x} y="130" textAnchor="middle" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
              {sOpen}: f={f}
            </text>
          </g>
        ))}
        <text x="170" y="160" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)">
          Top row: Closed (init at s₀). Bottom row: Open.
        </text>
        <text x="170" y="174" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)">
          Arrows in the top row: move. Down: open. Up: close.
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 2.</span> The six reachable states of{' '}
        <code className="t-mono text-[0.9em]">lift.tal</code>. Every <code className="t-mono text-[0.9em]">move</code>{' '}
        stays in the <code className="t-mono text-[0.9em]">Closed</code> row;{' '}
        <code className="t-mono text-[0.9em]">open</code> and <code className="t-mono text-[0.9em]">close</code> step
        vertically on one floor.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Scale up a model — constraint vs. symmetric vs. view state reduction
   ========================================================================== */
export function StateReductionFigure() {
  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 184"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Comparison of three state reduction clauses: constraint stops expansion past a boundary (cuts behaviors), symmetric merges renamed states into one orbit representative (exact), and view merges states sharing a derived projection (abstraction that can hide differences)."
      >
        <defs>
          <StealthArrow id="tk-sr-arr" />
          <StealthArrow id="tk-sr-ok" color="var(--holds)" />
        </defs>

        {/* Panel 1: constraint */}
        <g>
          <text x="6" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-mono)">
            constraint
          </text>
          <text x="6" y="34" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            stops expansion at boundary
          </text>

          <line x1="28" y1="88" x2="72" y2="88" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-sr-arr)" />
          <line x1="86" y1="88" x2="132" y2="88" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-sr-arr)" />
          <line x1="146" y1="88" x2="184" y2="88" stroke="var(--rule-strong)" strokeWidth="1" strokeDasharray="2 3" />
          <line
            x1="156"
            y1="58"
            x2="156"
            y2="112"
            stroke="var(--violation)"
            strokeWidth="1.3"
            strokeDasharray="4 2.5"
          />

          <circle cx="22" cy="88" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
          <circle cx="80" cy="88" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
          <circle cx="140" cy="88" r="4.5" fill="var(--surface)" stroke="var(--violation)" strokeWidth="1.2" />
          <circle
            cx="192"
            cy="88"
            r="4.5"
            fill="none"
            stroke="var(--rule-strong)"
            strokeWidth="1"
            strokeDasharray="2 2"
          />

          <text
            x="108"
            y="132"
            textAnchor="middle"
            fill="var(--violation)"
            fontSize="9.5"
            fontFamily="var(--font-serif)"
          >
            checked, not expanded
          </text>
          <text x="6" y="164" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
            Cuts deeper behaviors
          </text>
        </g>

        <line x1="224" y1="14" x2="224" y2="170" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />

        {/* Panel 2: symmetric */}
        <g transform="translate(242, 0)">
          <text x="0" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-mono)">
            symmetric
          </text>
          <text x="0" y="34" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            collapses renamed copies
          </text>

          <ellipse
            cx="62"
            cy="88"
            rx="54"
            ry="34"
            fill="none"
            stroke="var(--holds)"
            strokeWidth="1.1"
            strokeDasharray="3 2.5"
          />
          <text x="62" y="74" textAnchor="middle" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
            (1, 0, 0)
          </text>
          <text x="62" y="90" textAnchor="middle" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
            (0, 1, 0)
          </text>
          <text x="62" y="106" textAnchor="middle" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
            (0, 0, 1)
          </text>

          <line x1="120" y1="88" x2="156" y2="88" stroke="var(--holds)" strokeWidth="1.2" markerEnd="url(#tk-sr-ok)" />
          <circle cx="170" cy="88" r="7" fill="var(--holds-soft)" stroke="var(--holds)" strokeWidth="1.3" />
          <text x="170" y="114" textAnchor="middle" fill="var(--holds)" fontSize="10" fontFamily="var(--font-serif)">
            1 orbit
          </text>
          <text x="0" y="164" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-serif)">
            Exact when the compiler accepts it
          </text>
        </g>

        <line x1="454" y1="14" x2="454" y2="170" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />

        {/* Panel 3: view */}
        <g transform="translate(472, 0)">
          <text x="0" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-mono)">
            view
          </text>
          <text x="0" y="34" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            merges equal projections
          </text>

          <text x="48" y="74" textAnchor="middle" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
            (x=1, log=a)
          </text>
          <text x="48" y="106" textAnchor="middle" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
            (x=1, log=b)
          </text>
          <line x1="94" y1="72" x2="146" y2="86" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-sr-arr)" />
          <line x1="94" y1="104" x2="146" y2="90" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-sr-arr)" />

          <rect
            x="150"
            y="72"
            width="46"
            height="32"
            fill="var(--surface)"
            stroke="var(--mark-ink)"
            strokeWidth="1.2"
          />
          <text x="173" y="92" textAnchor="middle" fill="var(--mark-ink)" fontSize="10.5" fontFamily="var(--font-mono)">
            x=1
          </text>

          <text x="0" y="164" fill="var(--mark-ink)" fontSize="10.5" fontFamily="var(--font-serif)">
            Safe only if hidden state never matters
          </text>
        </g>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 214"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Three state reduction clauses: constraint stops at a boundary, symmetric merges renamed orbits exactly, and view projects states."
      >
        <defs>
          <StealthArrow id="tk-sr-m-arr" />
          <StealthArrow id="tk-sr-m-ok" color="var(--holds)" />
        </defs>
        <text x="6" y="18" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-mono)">
          constraint
        </text>
        <text x="90" y="18" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          stops expansion at boundary
        </text>
        <line x1="28" y1="42" x2="104" y2="42" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-sr-m-arr)" />
        <line x1="126" y1="28" x2="126" y2="56" stroke="var(--violation)" strokeWidth="1.2" strokeDasharray="3 2" />
        <circle cx="22" cy="42" r="4.5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
        <circle cx="112" cy="42" r="4.5" fill="var(--surface)" stroke="var(--violation)" strokeWidth="1.2" />
        <text x="142" y="46" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-serif)">
          deeper paths pruned
        </text>

        <line x1="6" y1="70" x2="334" y2="70" stroke="var(--rule)" strokeWidth="0.8" strokeDasharray="2 4" />

        <text x="6" y="92" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-mono)">
          symmetric
        </text>
        <text x="88" y="92" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          merges renamed orbits (exact)
        </text>
        <text x="64" y="118" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          (1,0,0) (0,1,0)
        </text>
        <line
          x1="124"
          y1="114"
          x2="176"
          y2="114"
          stroke="var(--holds)"
          strokeWidth="1.2"
          markerEnd="url(#tk-sr-m-ok)"
        />
        <circle cx="190" cy="114" r="6" fill="var(--holds-soft)" stroke="var(--holds)" strokeWidth="1.2" />
        <text x="208" y="118" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-serif)">
          1 representative
        </text>

        <line x1="6" y1="140" x2="334" y2="140" stroke="var(--rule)" strokeWidth="0.8" strokeDasharray="2 4" />

        <text x="6" y="162" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-mono)">
          view
        </text>
        <text x="48" y="162" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          merges states with equal projection
        </text>
        <text x="66" y="190" textAnchor="middle" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          (x=1, a/b)
        </text>
        <line x1="112" y1="186" x2="162" y2="186" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-sr-m-arr)" />
        <rect x="168" y="172" width="46" height="26" fill="var(--surface)" stroke="var(--mark-ink)" strokeWidth="1.2" />
        <text x="191" y="189" textAnchor="middle" fill="var(--mark-ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          x=1
        </text>
        <text x="226" y="189" fill="var(--mark-ink)" fontSize="10" fontFamily="var(--font-serif)">
          needs safety proof
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 1.</span> Three ways to shrink the explored graph:{' '}
        <code className="t-mono text-[0.9em]">constraint</code> cuts off states past a predicate,{' '}
        <code className="t-mono text-[0.9em]">symmetric</code> keeps one representative per orbit without changing
        meaning, and <code className="t-mono text-[0.9em]">view</code> merges states that project to the same value.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Properties — Nested temporal patterns (leads-to and stability) with LTL math
   ========================================================================== */
export function TemporalPatternsFigure() {
  const xs = [266, 336, 406, 476, 546, 616];
  const mxs = [28, 84, 140, 196, 252, 308];

  return (
    <figure className="not-prose my-8">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 184"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Timeline diagrams of two nested temporal patterns: leads-to, written □(A ⇒ ◇B) or A ↝ B, requires every state where A holds (s1, s4) to be followed, now or later, by a state where B holds (s3, s5); stability, written ◇□ P, requires some state sk (s2) from which P holds forever onward."
      >
        <defs>
          <StealthArrow id="tk-tp-arr" />
          <StealthArrow id="tk-tp-ok" color="var(--holds)" />
        </defs>

        {/* Row 1: Leads-to */}
        <g>
          <text x="6" y="34" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-serif)">
            Leads-to
          </text>
          <text x="72" y="34" fill="var(--code-type)" fontSize="11.5" fontFamily="var(--font-serif)" fontStyle="italic">
            □(A ⇒ ◇B)
          </text>
          <text x="6" y="53" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
            always {'{ A => eventually { B } }'}
          </text>

          {/* Timeline rail */}
          <line x1="272" y1="48" x2="652" y2="48" stroke="var(--rule-strong)" strokeWidth="1" />

          {/* Arcs A -> B */}
          <path
            d="M 336 40 C 354 12, 458 12, 474 39"
            fill="none"
            stroke="var(--holds)"
            strokeWidth="1.15"
            strokeDasharray="3 2.5"
            markerEnd="url(#tk-tp-ok)"
          />
          <text
            x="406"
            y="14"
            textAnchor="middle"
            fill="var(--holds)"
            fontSize="9.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            eventually B
          </text>
          <path
            d="M 546 40 C 562 20, 600 20, 614 39"
            fill="none"
            stroke="var(--holds)"
            strokeWidth="1.15"
            strokeDasharray="3 2.5"
            markerEnd="url(#tk-tp-ok)"
          />

          {xs.map((x, i) => {
            const isA = i === 1 || i === 4;
            const isB = i === 3 || i === 5;
            return (
              <g key={x}>
                <circle
                  cx={x}
                  cy="48"
                  r={isA || isB ? 6 : 4.5}
                  fill={isB ? 'var(--holds-soft)' : isA ? 'var(--surface)' : 'var(--paper)'}
                  stroke={isB ? 'var(--holds)' : isA ? 'var(--mark-ink)' : 'var(--ink-2)'}
                  strokeWidth={isA || isB ? 1.35 : 1}
                />
                <text
                  x={x}
                  y="70"
                  textAnchor="middle"
                  fill={isB ? 'var(--holds)' : isA ? 'var(--mark-ink)' : 'var(--muted)'}
                  fontSize="10"
                  fontWeight={isA || isB ? '600' : '400'}
                  fontFamily="var(--font-serif)"
                  fontStyle="italic"
                >
                  {isA ? `s${i}: A` : isB ? `s${i}: B` : `s${i}`}
                </text>
              </g>
            );
          })}
        </g>

        {/* Row 2: Stability */}
        <g transform="translate(0, 96)">
          <text x="6" y="34" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-serif)">
            Stability
          </text>
          <text x="72" y="34" fill="var(--code-type)" fontSize="11.5" fontFamily="var(--font-serif)" fontStyle="italic">
            ◇□ P
          </text>
          <text x="6" y="53" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
            eventually {'{ always { P } }'}
          </text>

          {/* Timeline rail */}
          <line x1="272" y1="48" x2="652" y2="48" stroke="var(--rule-strong)" strokeWidth="1" />

          {/* Bracket over s2..inf */}
          <path d="M 400 28 L 400 22 L 654 22" fill="none" stroke="var(--holds)" strokeWidth="1.1" />
          <text
            x="527"
            y="16"
            textAnchor="middle"
            fill="var(--holds)"
            fontSize="9.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            P holds from s₂ onward (□ P)
          </text>

          {xs.map((x, i) => {
            const holdsP = i >= 2;
            return (
              <g key={x}>
                <circle
                  cx={x}
                  cy="48"
                  r={holdsP ? 6 : 4.5}
                  fill={holdsP ? 'var(--holds-soft)' : 'var(--paper)'}
                  stroke={holdsP ? 'var(--holds)' : 'var(--ink-2)'}
                  strokeWidth={holdsP ? 1.35 : 1}
                />
                <text
                  x={x}
                  y="70"
                  textAnchor="middle"
                  fill={holdsP ? 'var(--holds)' : 'var(--muted)'}
                  fontSize="10"
                  fontWeight={holdsP ? '600' : '400'}
                  fontFamily="var(--font-serif)"
                  fontStyle="italic"
                >
                  {holdsP ? `s${i}: P` : `s${i}: ¬P`}
                </text>
              </g>
            );
          })}
        </g>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 202"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Leads-to □(A ⇒ ◇B), written always { A => eventually { B } }: every A is followed by B, now or later. Stability ◇□ P, written eventually { always { P } }: from some point s2 onward, P holds forever."
      >
        <defs>
          <StealthArrow id="tk-tp-m-ok" color="var(--holds)" />
        </defs>

        {/* Row 1: Leads-to */}
        <text x="6" y="16" fill="var(--ink)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-serif)">
          Leads-to
        </text>
        <text x="64" y="16" fill="var(--code-type)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          □(A ⇒ ◇B)
        </text>
        <text x="334" y="16" textAnchor="end" fill="var(--muted)" fontSize="9" fontFamily="var(--font-mono)">
          always {'{ A => eventually { B } }'}
        </text>
        <line x1="28" y1="56" x2="326" y2="56" stroke="var(--rule-strong)" strokeWidth="1" />
        <path
          d="M 84 49 C 102 26, 178 26, 194 48"
          fill="none"
          stroke="var(--holds)"
          strokeWidth="1.1"
          strokeDasharray="3 2"
          markerEnd="url(#tk-tp-m-ok)"
        />
        <path
          d="M 252 49 C 266 32, 294 32, 306 48"
          fill="none"
          stroke="var(--holds)"
          strokeWidth="1.1"
          strokeDasharray="3 2"
          markerEnd="url(#tk-tp-m-ok)"
        />
        {mxs.map((x, i) => {
          const isA = i === 1 || i === 4;
          const isB = i === 3 || i === 5;
          return (
            <g key={x}>
              <circle
                cx={x}
                cy="56"
                r={isA || isB ? 5.5 : 4}
                fill={isB ? 'var(--holds-soft)' : isA ? 'var(--surface)' : 'var(--paper)'}
                stroke={isB ? 'var(--holds)' : isA ? 'var(--mark-ink)' : 'var(--ink-2)'}
                strokeWidth={isA || isB ? 1.3 : 1}
              />
              <text
                x={x}
                y="76"
                textAnchor="middle"
                fill={isB ? 'var(--holds)' : isA ? 'var(--mark-ink)' : 'var(--muted)'}
                fontSize="9.5"
                fontFamily="var(--font-serif)"
                fontStyle="italic"
              >
                {isA ? 'A' : isB ? 'B' : `s${i}`}
              </text>
            </g>
          );
        })}

        {/* Row 2: Stability */}
        <g transform="translate(0, 100)">
          <text x="6" y="16" fill="var(--ink)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-serif)">
            Stability
          </text>
          <text x="64" y="16" fill="var(--code-type)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            ◇□ P
          </text>
          <text x="334" y="16" textAnchor="end" fill="var(--muted)" fontSize="9" fontFamily="var(--font-mono)">
            eventually {'{ always { P } }'}
          </text>
          <line x1="28" y1="56" x2="326" y2="56" stroke="var(--rule-strong)" strokeWidth="1" />
          <path d="M 134 38 L 134 32 L 326 32" fill="none" stroke="var(--holds)" strokeWidth="1.05" />
          <text
            x="230"
            y="27"
            textAnchor="middle"
            fill="var(--holds)"
            fontSize="9"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            P holds forever from s₂
          </text>
          {mxs.map((x, i) => {
            const holdsP = i >= 2;
            return (
              <g key={x}>
                <circle
                  cx={x}
                  cy="56"
                  r={holdsP ? 5.5 : 4}
                  fill={holdsP ? 'var(--holds-soft)' : 'var(--paper)'}
                  stroke={holdsP ? 'var(--holds)' : 'var(--ink-2)'}
                  strokeWidth={holdsP ? 1.3 : 1}
                />
                <text
                  x={x}
                  y="76"
                  textAnchor="middle"
                  fill={holdsP ? 'var(--holds)' : 'var(--muted)'}
                  fontSize="9.5"
                  fontFamily="var(--font-serif)"
                  fontStyle="italic"
                >
                  {holdsP ? 'P' : '¬P'}
                </text>
              </g>
            );
          })}
        </g>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 3.</span> In linear temporal logic (LTL),{' '}
        <code className="t-mono text-[0.9em]">always</code> is written <span className="font-serif italic">□</span> and{' '}
        <code className="t-mono text-[0.9em]">eventually</code> is written <span className="font-serif italic">◇</span>.
        Leads-to (<span className="font-serif italic">□(A ⇒ ◇B)</span>) pairs every{' '}
        <span className="font-serif italic">A</span> with a <span className="font-serif italic">B</span> in the same or
        a later state, while stability (<span className="font-serif italic">◇□ P</span>) settles into{' '}
        <span className="font-serif italic">P</span> for the rest of the run.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Properties — Step invariant checked on state-changing edges (not states)
   ========================================================================== */
export function StepInvariantFigure() {
  return (
    <figure className="not-prose my-8">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 148"
        className="hidden w-full sm:block"
        role="img"
        aria-label="How a step invariant is checked on the enter transition from parked=0, gate=Open to parked'=1, gate'=Closed: unprimed parked reads the pre-state (0), primed parked' reads the post-state (1), so parked' <= parked + 1 holds (1 <= 1) while parked' <= parked fails (1 <= 0); unchanged stuttering steps are skipped."
      >
        <defs>
          <StealthArrow id="tk-si-arr" />
          <StealthArrow id="tk-si-muted" color="var(--muted)" />
        </defs>

        {/* Pre-state box */}
        <text
          x="80"
          y="20"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          before step (unprimed)
        </text>
        <rect x="12" y="30" width="136" height="46" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.15" />
        <text
          x="80"
          y="49"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="10.5"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          parked = 0
        </text>
        <text x="80" y="66" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          gate = Open
        </text>

        {/* Transition edge */}
        <line x1="148" y1="53" x2="364" y2="53" stroke="var(--ink)" strokeWidth="1.2" markerEnd="url(#tk-si-arr)" />
        <text
          x="256"
          y="44"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="10.5"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          enter
        </text>

        {/* Step invariant verdicts attached to the edge */}
        <text x="256" y="20" textAnchor="middle" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-mono)">
          ✓ parked′ &lt;= parked + 1 (1 &lt;= 1)
        </text>
        <text x="256" y="78" textAnchor="middle" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-mono)">
          ✗ parked′ &lt;= parked (1 &lt;= 0)
        </text>

        {/* Post-state box */}
        <text
          x="436"
          y="20"
          textAnchor="middle"
          fill="var(--code-type)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          after step (primed)
        </text>
        <rect
          x="368"
          y="30"
          width="136"
          height="46"
          fill="var(--surface)"
          stroke="var(--code-type)"
          strokeWidth="1.15"
        />
        <text
          x="436"
          y="49"
          textAnchor="middle"
          fill="var(--code-type)"
          fontSize="10.5"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          parked′ = 1
        </text>
        <text x="436" y="66" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          gate′ = Closed
        </text>

        {/* Skipped stutter self-loop on right */}
        <circle cx="576" cy="53" r="6" fill="var(--paper)" stroke="var(--muted)" strokeWidth="1.1" />
        <path
          d="M 582 47 C 612 24, 622 80, 584 59"
          fill="none"
          stroke="var(--muted)"
          strokeWidth="1.05"
          strokeDasharray="3 2.5"
          markerEnd="url(#tk-si-muted)"
        />
        <text x="606" y="22" textAnchor="middle" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
          next {'{}'} or stutter
        </text>
        <text
          x="606"
          y="84"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          skipped (no change)
        </text>

        {/* Summary footer */}
        <text x="12" y="126" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
          State invariants check every state; step invariants check every transition that changes at least one variable.
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 156"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Step invariant on enter: pre-state parked=0, gate=Open to post-state parked'=1, gate'=Closed; parked' <= parked + 1 holds while parked' <= parked fails; state invariants check every state, step invariants every step that changes state, and unchanged steps such as next {} are skipped."
      >
        <defs>
          <StealthArrow id="tk-si-m-arr" />
        </defs>
        <rect x="6" y="18" width="112" height="36" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.1" />
        <text
          x="62"
          y="34"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="10"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          parked = 0
        </text>
        <text x="62" y="48" textAnchor="middle" fill="var(--muted)" fontSize="9" fontFamily="var(--font-mono)">
          gate = Open
        </text>
        <text
          x="62"
          y="12"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          before step (unprimed)
        </text>

        <line x1="118" y1="36" x2="216" y2="36" stroke="var(--ink)" strokeWidth="1.15" markerEnd="url(#tk-si-m-arr)" />
        <text
          x="167"
          y="28"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="10"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          enter
        </text>

        <rect
          x="220"
          y="18"
          width="114"
          height="36"
          fill="var(--surface)"
          stroke="var(--code-type)"
          strokeWidth="1.1"
        />
        <text
          x="277"
          y="34"
          textAnchor="middle"
          fill="var(--code-type)"
          fontSize="10"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          parked′ = 1
        </text>
        <text x="277" y="48" textAnchor="middle" fill="var(--muted)" fontSize="9" fontFamily="var(--font-mono)">
          gate′ = Closed
        </text>
        <text
          x="277"
          y="12"
          textAnchor="middle"
          fill="var(--code-type)"
          fontSize="9"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          after step (primed)
        </text>

        <text x="10" y="92" fill="var(--holds)" fontSize="10" fontFamily="var(--font-mono)">
          ✓ parked′ &lt;= parked + 1 (1 &lt;= 1)
        </text>
        <text x="10" y="114" fill="var(--violation)" fontSize="10" fontFamily="var(--font-mono)">
          ✗ parked′ &lt;= parked (1 &lt;= 0)
        </text>
        <text x="10" y="140" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          Invariants: every state. Step invariants: every changing step.
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 2.</span> A step invariant evaluates on each transition that
        changes state, comparing unprimed values before the step against primed values after it. Unchanged steps are
        skipped.
      </figcaption>
    </figure>
  );
}
