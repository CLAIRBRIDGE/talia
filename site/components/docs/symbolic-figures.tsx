/* schematic for docs/learn/symbolic-checking.mdx.
   Contrasts bounded model checking (steps 0..N from Init, leaving depths > N unchecked) with
   inductive invariant checking (Init => Inv and TypeOK /\ Inv /\ Next => Inv', showing why a
   counterexample to induction can start in an unreachable typed state). */

function StealthArrow({ id, color = 'var(--ink-2)' }: { id: string; color?: string }) {
  return (
    <marker id={id} viewBox="0 0 8 6" refX="7.2" refY="3" markerWidth="7" markerHeight="5.5" orient="auto">
      <path d="M0 0.4 L7.4 3 L0 5.6 L1.9 3 Z" fill={color} />
    </marker>
  );
}

export function BoundedVsInductiveFigure() {
  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 232"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Diagram contrasting bounded checking up to length N with inductive invariant checking: bounded checking unrolls states s0 through sN from Init and cannot see violations beyond step N; inductive checking proves Init is inside Inv and every Next step from any typed Inv state stays inside Inv, while showing how an unreachable state inside Inv can produce a counterexample to induction (CTI)."
      >
        <defs>
          <StealthArrow id="tk-sym-arr" />
          <StealthArrow id="tk-sym-ok" color="var(--holds)" />
          <StealthArrow id="tk-sym-err" color="var(--violation)" />
        </defs>

        {/* ==================== LEFT: Bounded check (0..N) ==================== */}
        <g>
          <text x="6" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
            Bounded (
            <tspan fontFamily="var(--font-mono)" fontSize="10.5">
              --length N
            </tspan>
            )
          </text>
          <text
            x="292"
            y="18"
            textAnchor="end"
            fill="var(--muted)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            depths 0…N from Init
          </text>

          {/* Checked region box */}
          <rect x="6" y="34" width="212" height="128" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
          <text x="16" y="52" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            checked by Z3 / Apalache
          </text>

          {/* Unchecked > N region (dashed) */}
          <rect
            x="218"
            y="34"
            width="84"
            height="128"
            fill="none"
            stroke="var(--rule-strong)"
            strokeWidth="1"
            strokeDasharray="3 3"
          />
          <text
            x="260"
            y="52"
            textAnchor="middle"
            fill="var(--muted)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            &gt; N
          </text>

          {/* State chain s0 -> s1 -> ... -> sN -> bug */}
          <line x1="36" y1="98" x2="78" y2="98" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-sym-arr)" />
          <line x1="88" y1="98" x2="122" y2="98" stroke="var(--ink-2)" strokeWidth="1" strokeDasharray="2 3" />
          <line x1="142" y1="98" x2="180" y2="98" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-sym-arr)" />
          <line
            x1="192"
            y1="98"
            x2="250"
            y2="98"
            stroke="var(--violation)"
            strokeWidth="1.1"
            strokeDasharray="3 2.5"
            markerEnd="url(#tk-sym-err)"
          />

          <circle cx="30" cy="98" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
          <text
            x="30"
            y="118"
            textAnchor="middle"
            fill="var(--ink)"
            fontSize="11"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            Init
          </text>

          <circle cx="84" cy="98" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
          <text
            x="84"
            y="118"
            textAnchor="middle"
            fill="var(--muted)"
            fontSize="11"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            s₁
          </text>

          <text x="132" y="102" textAnchor="middle" fill="var(--muted)" fontSize="12" fontFamily="var(--font-serif)">
            ⋯
          </text>

          <circle cx="186" cy="98" r="4.5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.1" />
          <text
            x="186"
            y="118"
            textAnchor="middle"
            fill="var(--ink)"
            fontSize="11"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            s
            <tspan dy="2" fontSize="8">
              N
            </tspan>
          </text>

          <circle cx="258" cy="98" r="5" fill="var(--violation)" stroke="var(--violation)" strokeWidth="1.2" />
          <text
            x="258"
            y="118"
            textAnchor="middle"
            fill="var(--violation)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            missed bug
          </text>

          <text x="6" y="184" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
            BoundedHolds
          </text>
          <text x="98" y="184" fill="var(--muted)" fontSize="11" fontFamily="var(--font-serif)">
            no violation up to N (not a proof beyond N)
          </text>
          <text x="6" y="202" fill="var(--violation)" fontSize="11" fontFamily="var(--font-mono)">
            Counterexample
          </text>
          <text x="112" y="202" fill="var(--muted)" fontSize="11" fontFamily="var(--font-serif)">
            shortest reachable trace ≤ N
          </text>
        </g>

        {/* Vertical divider */}
        <line x1="330" y1="16" x2="330" y2="212" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />

        {/* ==================== RIGHT: Inductive proof (--inductive Inv) ==================== */}
        <g transform="translate(352, 0)">
          <text x="0" y="18" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
            Inductive (
            <tspan fontFamily="var(--font-mono)" fontSize="10.5">
              --inductive Inv
            </tspan>
            )
          </text>
          <text
            x="322"
            y="18"
            textAnchor="end"
            fill="var(--muted)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            unbounded safety proof
          </text>

          {/* Outer TypeOK rectangle */}
          <rect
            x="0"
            y="34"
            width="322"
            height="128"
            fill="none"
            stroke="var(--ink-2)"
            strokeWidth="1"
            strokeDasharray="4 3"
          />
          <text x="10" y="50" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            TypeOK (all typed states)
          </text>

          {/* Inv ellipse */}
          <ellipse cx="140" cy="102" rx="108" ry="44" fill="none" stroke="var(--ink)" strokeWidth="1.15" />
          <text x="64" y="80" fill="var(--ink)" fontSize="11.5" fontFamily="var(--font-serif)" fontStyle="italic">
            Inv
          </text>

          {/* Init inner circle (reachable subset) */}
          <ellipse cx="96" cy="106" rx="34" ry="20" fill="var(--surface)" stroke="var(--holds)" strokeWidth="1.1" />
          <text
            x="96"
            y="110"
            textAnchor="middle"
            fill="var(--holds)"
            fontSize="11"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            Init
          </text>

          {/* Valid step staying inside Inv */}
          <circle cx="148" cy="122" r="3.5" fill="var(--holds)" />
          <path
            d="M151 122 C174 132, 194 122, 198 106"
            fill="none"
            stroke="var(--holds)"
            strokeWidth="1.15"
            markerEnd="url(#tk-sym-ok)"
          />
          <text
            x="176"
            y="138"
            textAnchor="middle"
            fill="var(--holds)"
            fontSize="10"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            Next ⊆ Inv
          </text>

          {/* Unreachable CTI jumping out of Inv */}
          <circle cx="204" cy="82" r="4" fill="var(--violation)" />
          <line
            x1="208"
            y1="81"
            x2="270"
            y2="70"
            stroke="var(--violation)"
            strokeWidth="1.2"
            strokeDasharray="3 2.5"
            markerEnd="url(#tk-sym-err)"
          />
          <circle cx="276" cy="69" r="4" fill="var(--paper)" stroke="var(--violation)" strokeWidth="1.2" />
          <text
            x="282"
            y="92"
            textAnchor="middle"
            fill="var(--violation)"
            fontSize="10.5"
            fontFamily="var(--font-serif)"
            fontStyle="italic"
          >
            CTI
          </text>
          <text x="282" y="106" textAnchor="middle" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)">
            (may be
          </text>
          <text x="282" y="118" textAnchor="middle" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)">
            unreachable)
          </text>

          <text x="0" y="184" fill="var(--holds)" fontSize="11" fontFamily="var(--font-mono)">
            InductiveHolds
          </text>
          <text x="108" y="184" fill="var(--muted)" fontSize="11" fontFamily="var(--font-serif)">
            proved for all depths
          </text>
          <text x="0" y="202" fill="var(--violation)" fontSize="11" fontFamily="var(--font-mono)">
            NotInductive
          </text>
          <text x="108" y="202" fill="var(--muted)" fontSize="11" fontFamily="var(--font-serif)">
            step CTI (strengthen Inv)
          </text>
        </g>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 318"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Vertical comparison of bounded checking versus inductive invariant checking."
      >
        <defs>
          <StealthArrow id="tk-sym-t" />
          <StealthArrow id="tk-sym-t-ok" color="var(--holds)" />
          <StealthArrow id="tk-sym-t-err" color="var(--violation)" />
        </defs>

        {/* Bounded */}
        <text x="8" y="16" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          Bounded (
          <tspan fontFamily="var(--font-mono)" fontSize="10.5">
            --length N
          </tspan>
          )
        </text>
        <rect x="8" y="26" width="224" height="72" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <rect
          x="232"
          y="26"
          width="100"
          height="72"
          fill="none"
          stroke="var(--rule-strong)"
          strokeWidth="1"
          strokeDasharray="3 3"
        />
        <text
          x="282"
          y="42"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          &gt; N unchecked
        </text>

        <line x1="34" y1="62" x2="94" y2="62" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-sym-t)" />
        <line
          x1="106"
          y1="62"
          x2="184"
          y2="62"
          stroke="var(--ink-2)"
          strokeWidth="1"
          strokeDasharray="2 3"
          markerEnd="url(#tk-sym-t)"
        />
        <line
          x1="196"
          y1="62"
          x2="274"
          y2="62"
          stroke="var(--violation)"
          strokeWidth="1.1"
          strokeDasharray="3 2.5"
          markerEnd="url(#tk-sym-t-err)"
        />

        <circle cx="28" cy="62" r="4.5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
        <text
          x="28"
          y="82"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="10.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          Init
        </text>
        <circle cx="100" cy="62" r="4" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
        <circle cx="190" cy="62" r="4.5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.1" />
        <text
          x="190"
          y="82"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="10.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          s
          <tspan dy="2" fontSize="8">
            N
          </tspan>
        </text>
        <circle cx="282" cy="62" r="4.5" fill="var(--violation)" />
        <text
          x="282"
          y="82"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          missed
        </text>

        <line x1="8" y1="118" x2="332" y2="118" stroke="var(--rule)" strokeWidth="0.9" strokeDasharray="2 4" />

        {/* Inductive */}
        <text x="8" y="140" fill="var(--ink)" fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
          Inductive (
          <tspan fontFamily="var(--font-mono)" fontSize="10.5">
            --inductive Inv
          </tspan>
          )
        </text>
        <rect
          x="8"
          y="150"
          width="324"
          height="122"
          fill="none"
          stroke="var(--ink-2)"
          strokeWidth="1"
          strokeDasharray="4 3"
        />
        <text x="18" y="166" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          TypeOK (all typed states)
        </text>
        <ellipse cx="144" cy="214" rx="108" ry="42" fill="none" stroke="var(--ink)" strokeWidth="1.15" />
        <text x="52" y="188" fill="var(--ink)" fontSize="11" fontFamily="var(--font-serif)" fontStyle="italic">
          Inv
        </text>
        <ellipse cx="96" cy="218" rx="34" ry="19" fill="var(--surface)" stroke="var(--holds)" strokeWidth="1.1" />
        <text
          x="96"
          y="222"
          textAnchor="middle"
          fill="var(--holds)"
          fontSize="11"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          Init
        </text>
        <circle cx="148" cy="234" r="3.5" fill="var(--holds)" />
        <path
          d="M151 234 C174 242, 194 234, 198 218"
          fill="none"
          stroke="var(--holds)"
          strokeWidth="1.1"
          markerEnd="url(#tk-sym-t-ok)"
        />

        <circle cx="206" cy="196" r="4" fill="var(--violation)" />
        <line
          x1="210"
          y1="195"
          x2="278"
          y2="184"
          stroke="var(--violation)"
          strokeWidth="1.2"
          strokeDasharray="3 2.5"
          markerEnd="url(#tk-sym-t-err)"
        />
        <circle cx="284" cy="183" r="4" fill="var(--paper)" stroke="var(--violation)" strokeWidth="1.2" />
        <text
          x="292"
          y="206"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          CTI
        </text>
        <text x="8" y="294" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-mono)">
          InductiveHolds{' '}
          <tspan fill="var(--muted)" fontFamily="var(--font-serif)">
            all depths
          </tspan>
        </text>
        <text x="8" y="311" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-mono)">
          NotInductive{' '}
          <tspan fill="var(--muted)" fontFamily="var(--font-serif)">
            step CTI (strengthen Inv)
          </tspan>
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 1.</span> Bounded checking explores steps{' '}
        <span className="italic">0…N</span> from <code className="t-mono text-[0.9em]">Init</code> and cannot rule out
        deeper violations. Inductive checking proves safety for all depths by checking every typed{' '}
        <code className="t-mono text-[0.9em]">Inv</code> state at once, which is why a failed step check can start from
        an unreachable state.
      </figcaption>
    </figure>
  );
}

export function BoundedLassoFigure() {
  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 156"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Diagram of bounded lasso search up to length N: a prefix from Init s0 to loop entry sl, loop steps from sl to sk where k is at most N, a back-edge closing sk equals sl where the temporal property fails and fairness holds on the loop, and a dashed boundary at depth N showing longer lassos remain unchecked."
      >
        <defs>
          <StealthArrow id="tk-bl-arr" />
          <StealthArrow id="tk-bl-err" color="var(--violation)" />
        </defs>

        {/* Checked horizon box 0..N */}
        <rect x="6" y="12" width="540" height="128" fill="none" stroke="var(--ink)" strokeWidth="1.05" />
        <text x="16" y="30" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          lasso search up to length N (tried k = 0, 1, …, N)
        </text>

        {/* Unchecked > N region */}
        <rect
          x="546"
          y="12"
          width="128"
          height="128"
          fill="none"
          stroke="var(--rule-strong)"
          strokeWidth="1"
          strokeDasharray="3 3"
        />
        <text
          x="610"
          y="30"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          &gt; N unchecked
        </text>
        <text
          x="610"
          y="80"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          longer lassos
        </text>
        <text
          x="610"
          y="96"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          not seen
        </text>

        {/* Prefix arrows: s0 -> s1 -> ... -> sl */}
        <line x1="46" y1="84" x2="108" y2="84" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-bl-arr)" />
        <line x1="120" y1="84" x2="154" y2="84" stroke="var(--ink-2)" strokeWidth="1" strokeDasharray="2 3" />
        <line x1="176" y1="84" x2="218" y2="84" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-bl-arr)" />

        {/* Loop arrows: sl -> sl+1 -> ... -> sk */}
        <line
          x1="232"
          y1="84"
          x2="316"
          y2="84"
          stroke="var(--violation)"
          strokeWidth="1.2"
          markerEnd="url(#tk-bl-err)"
        />
        <line x1="328" y1="84" x2="366" y2="84" stroke="var(--violation)" strokeWidth="1.1" strokeDasharray="2 3" />
        <line
          x1="392"
          y1="84"
          x2="454"
          y2="84"
          stroke="var(--violation)"
          strokeWidth="1.2"
          markerEnd="url(#tk-bl-err)"
        />

        {/* Back-edge closing the loop: sk -> sl */}
        <path
          d="M 462 77 C 462 34, 226 34, 226 76"
          fill="none"
          stroke="var(--violation)"
          strokeWidth="1.2"
          strokeDasharray="4 2.5"
          markerEnd="url(#tk-bl-err)"
        />
        <text
          x="344"
          y="42"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          s
          <tspan dy="2" fontSize="8">
            k
          </tspan>
          <tspan dy="-2"> = s</tspan>
          <tspan dy="2" fontSize="8">
            ℓ
          </tspan>
          <tspan dy="-2"> (loops back; every fair clause met on loop)</tspan>
        </text>

        {/* Nodes */}
        <circle cx="40" cy="84" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
        <text
          x="40"
          y="105"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="11"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          s₀ (Init)
        </text>

        <circle cx="114" cy="84" r="4.5" fill="var(--paper)" stroke="var(--ink-2)" strokeWidth="1.1" />
        <text
          x="114"
          y="105"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="11"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          s₁
        </text>
        <text x="165" y="88" textAnchor="middle" fill="var(--muted)" fontSize="12" fontFamily="var(--font-serif)">
          ⋯
        </text>

        <circle cx="226" cy="84" r="5.5" fill="var(--paper)" stroke="var(--violation)" strokeWidth="1.4" />
        <text
          x="226"
          y="105"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="11"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          s
          <tspan dy="2" fontSize="8">
            ℓ
          </tspan>
        </text>

        <circle cx="322" cy="84" r="4.5" fill="var(--paper)" stroke="var(--violation)" strokeWidth="1.2" />
        <text
          x="322"
          y="105"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="11"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          s
          <tspan dy="2" fontSize="8">
            ℓ+1
          </tspan>
        </text>
        <text x="379" y="88" textAnchor="middle" fill="var(--violation)" fontSize="12" fontFamily="var(--font-serif)">
          ⋯
        </text>

        <circle cx="462" cy="84" r="5.5" fill="var(--violation)" stroke="var(--violation)" strokeWidth="1.2" />
        <text
          x="462"
          y="105"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="11"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          s
          <tspan dy="2" fontSize="8">
            k
          </tspan>
          <tspan dy="-2"> (k ≤ N)</tspan>
        </text>

        {/* Bottom annotations */}
        <text
          x="128"
          y="128"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          finite prefix
        </text>
        <text
          x="344"
          y="128"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          repeating cycle (breaks temporal property)
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 164"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Compact bounded lasso search diagram up to length N."
      >
        <defs>
          <StealthArrow id="tk-bl-m-arr" />
          <StealthArrow id="tk-bl-m-err" color="var(--violation)" />
        </defs>

        <rect x="6" y="10" width="246" height="142" fill="none" stroke="var(--ink)" strokeWidth="1.05" />
        <rect
          x="252"
          y="10"
          width="82"
          height="142"
          fill="none"
          stroke="var(--rule-strong)"
          strokeWidth="1"
          strokeDasharray="3 3"
        />
        <text x="14" y="26" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          k = 0…N
        </text>
        <text
          x="293"
          y="26"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          &gt; N
        </text>
        <text
          x="293"
          y="86"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          unchecked
        </text>

        <line x1="32" y1="88" x2="88" y2="88" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-bl-m-arr)" />
        <line
          x1="100"
          y1="88"
          x2="154"
          y2="88"
          stroke="var(--violation)"
          strokeWidth="1.2"
          markerEnd="url(#tk-bl-m-err)"
        />
        <line
          x1="166"
          y1="88"
          x2="216"
          y2="88"
          stroke="var(--violation)"
          strokeWidth="1.2"
          strokeDasharray="2 2.5"
          markerEnd="url(#tk-bl-m-err)"
        />
        <path
          d="M 224 81 C 224 44, 94 44, 94 80"
          fill="none"
          stroke="var(--violation)"
          strokeWidth="1.15"
          strokeDasharray="3.5 2.5"
          markerEnd="url(#tk-bl-m-err)"
        />
        <text
          x="159"
          y="48"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          sₖ = sₗ (fair loop)
        </text>

        <circle cx="26" cy="88" r="4.5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
        <text x="26" y="108" textAnchor="middle" fill="var(--ink)" fontSize="10" fontFamily="var(--font-serif)">
          Init
        </text>
        <circle cx="94" cy="88" r="5" fill="var(--paper)" stroke="var(--violation)" strokeWidth="1.3" />
        <text x="94" y="108" textAnchor="middle" fill="var(--violation)" fontSize="10" fontFamily="var(--font-serif)">
          sₗ
        </text>
        <circle cx="160" cy="88" r="4" fill="var(--paper)" stroke="var(--violation)" strokeWidth="1.1" />
        <circle cx="224" cy="88" r="5" fill="var(--violation)" />
        <text x="224" y="108" textAnchor="middle" fill="var(--violation)" fontSize="10" fontFamily="var(--font-serif)">
          sₖ
        </text>
        <text
          x="128"
          y="138"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          no lasso ≤ N ⇒ BoundedHolds
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 2.</span> Bounded temporal checking asks Z3 for a lasso of at
        most <span className="italic">N</span> steps whose final state <span className="italic">s</span>
        <sub>
          <span className="italic">k</span>
        </sub>{' '}
        equals an earlier state <span className="italic">s</span>
        <sub>
          <span className="italic">ℓ</span>
        </sub>
        , breaking the property while satisfying every <code className="t-mono text-[0.9em]">fair</code> and{' '}
        <code className="t-mono text-[0.9em]">strong fair</code> clause on the cycle. Lassos longer than{' '}
        <span className="italic">N</span> stay unseen.
      </figcaption>
    </figure>
  );
}
