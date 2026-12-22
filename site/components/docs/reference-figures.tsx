/* Flat TikZ / monograph diagrams for Talia Learn & Reference docs.
 * Drawn directly on the paper sheet (no outer cards, no badges, no dot dividers).
 * Every figure provides a desktop (680px) and phone (340px) SVG view. */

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

/* ==========================================================================
   2. LassoAnatomyFigure (docs/learn/read-a-counterexample.md)
      Finite prefix (0 -> 1 -> 2) + repeating loop (3..8 back to 2) + stutter
   ========================================================================== */
export function LassoAnatomyFigure() {
  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 158"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Anatomy of a liveness counterexample lasso: a finite prefix of steps 0 to 2 leads into a repeating cycle of steps 3 through 8 that returns to the exact state of step 2, and a stuttering trace is the special case where one state loops back to itself."
      >
        <defs>
          <ArrowHead id="rf-la-arr" />
          <ArrowHead id="rf-la-loop" color="var(--violation)" />
        </defs>

        {/* Prefix bracket */}
        <line x1="28" y1="22" x2="178" y2="22" stroke="var(--rule-strong)" strokeWidth="0.9" />
        <text
          x="103"
          y="15"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          finite prefix
        </text>

        {/* Cycle bracket */}
        <line x1="194" y1="22" x2="452" y2="22" stroke="var(--violation)" strokeWidth="0.9" strokeDasharray="3 2" />
        <text
          x="323"
          y="15"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          repeating loop (steps 3..8 forever)
        </text>

        {/* Main path edges */}
        <line x1="36" y1="68" x2="96" y2="68" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#rf-la-arr)" />
        <line x1="112" y1="68" x2="178" y2="68" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#rf-la-arr)" />
        <line
          x1="196"
          y1="68"
          x2="262"
          y2="68"
          stroke="var(--violation)"
          strokeWidth="1.15"
          markerEnd="url(#rf-la-loop)"
        />
        <line
          x1="278"
          y1="68"
          x2="344"
          y2="68"
          stroke="var(--violation)"
          strokeWidth="1.15"
          strokeDasharray="3 2.5"
          markerEnd="url(#rf-la-loop)"
        />
        <line
          x1="360"
          y1="68"
          x2="426"
          y2="68"
          stroke="var(--violation)"
          strokeWidth="1.15"
          markerEnd="url(#rf-la-loop)"
        />

        {/* Back-edge returning from step 8 to step 2 */}
        <path
          d="M 434 76 C 434 128, 188 128, 188 78"
          fill="none"
          stroke="var(--violation)"
          strokeWidth="1.25"
          markerEnd="url(#rf-la-loop)"
        />
        <text x="311" y="128" textAnchor="middle" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-mono)">
          ↺ same state as step 2
        </text>

        {/* Nodes */}
        {[
          { x: 28, label: '0', sub: 'init', accent: false },
          { x: 104, label: '1', sub: '', accent: false },
          { x: 188, label: '2', sub: 'loop start', accent: true, subX: 176, subAnchor: 'end' as const },
          { x: 270, label: '3', sub: '', accent: false },
          { x: 352, label: '…', sub: '', accent: false },
          { x: 434, label: '8', sub: 'last step', accent: false, subX: 446, subAnchor: 'start' as const },
        ].map((n) => (
          <g key={n.x}>
            <circle
              cx={n.x}
              cy={68}
              r={n.accent ? 8 : 6.5}
              fill={n.accent ? 'var(--violation-soft)' : 'var(--paper)'}
              stroke={n.accent ? 'var(--violation)' : 'var(--ink)'}
              strokeWidth={n.accent ? 1.4 : 1.15}
            />
            <text
              x={n.x}
              y={50}
              textAnchor="middle"
              fill={n.accent ? 'var(--violation)' : 'var(--ink)'}
              fontSize="10.5"
              fontWeight={n.accent ? '600' : '400'}
              fontFamily="var(--font-mono)"
            >
              {n.label}
            </text>
            {n.sub && (
              <text
                x={n.subX ?? n.x}
                y={90}
                textAnchor={n.subAnchor ?? 'middle'}
                fill={n.accent ? 'var(--violation)' : 'var(--muted)'}
                fontSize="9.5"
                fontFamily="var(--font-serif)"
                fontStyle="italic"
              >
                {n.sub}
              </text>
            )}
          </g>
        ))}

        {/* Divider & stutter special case on right */}
        <text
          x="586"
          y="18"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          stuttering special case
        </text>
        <line x1="528" y1="68" x2="580" y2="68" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#rf-la-arr)" />
        <circle cx="522" cy="68" r="6" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.15" />
        <circle cx="588" cy="68" r="7" fill="var(--violation-soft)" stroke="var(--violation)" strokeWidth="1.35" />
        <path
          d="M 594 62 C 624 38, 634 94, 596 74"
          fill="none"
          stroke="var(--violation)"
          strokeWidth="1.2"
          markerEnd="url(#rf-la-loop)"
        />
        <text x="588" y="102" textAnchor="middle" fill="var(--violation)" fontSize="10" fontFamily="var(--font-mono)">
          ↺ stays here forever
        </text>
        <text
          x="588"
          y="118"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          (nothing changes)
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 124"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Liveness lasso: prefix 0 to 2 followed by cycle 3..8 returning to state 2."
      >
        <defs>
          <ArrowHead id="rf-la-m-arr" />
          <ArrowHead id="rf-la-m-loop" color="var(--violation)" />
        </defs>
        <text
          x="54"
          y="16"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          prefix
        </text>
        <text
          x="218"
          y="16"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          loop repeats forever
        </text>
        <line x1="28" y1="48" x2="78" y2="48" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#rf-la-m-arr)" />
        <line x1="94" y1="48" x2="148" y2="48" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#rf-la-m-arr)" />
        <line
          x1="164"
          y1="48"
          x2="220"
          y2="48"
          stroke="var(--violation)"
          strokeWidth="1.1"
          markerEnd="url(#rf-la-m-loop)"
        />
        <line
          x1="236"
          y1="48"
          x2="294"
          y2="48"
          stroke="var(--violation)"
          strokeWidth="1.1"
          strokeDasharray="3 2"
          markerEnd="url(#rf-la-m-loop)"
        />
        <path
          d="M 302 55 C 302 98, 156 98, 156 57"
          fill="none"
          stroke="var(--violation)"
          strokeWidth="1.15"
          markerEnd="url(#rf-la-m-loop)"
        />
        <circle cx="22" cy="48" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.1" />
        <circle cx="86" cy="48" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.1" />
        <circle cx="156" cy="48" r="6.5" fill="var(--violation-soft)" stroke="var(--violation)" strokeWidth="1.3" />
        <circle cx="228" cy="48" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.1" />
        <circle cx="302" cy="48" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.1" />
        <text x="22" y="34" textAnchor="middle" fill="var(--ink)" fontSize="9.5" fontFamily="var(--font-mono)">
          0
        </text>
        <text x="86" y="34" textAnchor="middle" fill="var(--ink)" fontSize="9.5" fontFamily="var(--font-mono)">
          1
        </text>
        <text
          x="156"
          y="34"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="9.5"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          2
        </text>
        <text x="228" y="34" textAnchor="middle" fill="var(--ink)" fontSize="9.5" fontFamily="var(--font-mono)">
          3
        </text>
        <text x="302" y="34" textAnchor="middle" fill="var(--ink)" fontSize="9.5" fontFamily="var(--font-mono)">
          8
        </text>
        <text x="170" y="112" textAnchor="middle" fill="var(--violation)" fontSize="9.5" fontFamily="var(--font-mono)">
          ↺ returns to step 2 (or stutters)
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 1.</span> Anatomy of a liveness counterexample lasso: a finite
        prefix reaches the loop start, then a cycle repeats forever (returning to the same state). Stuttering is the
        special case of a one-state loop where nothing changes.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   3. MemoryThresholdsFigure (check-in-ci-and-with-agents.md, check-options.md)
      Horizontal threshold ladder: 0 -> 0.75L spill -> L stop -> 1.25L hard -> cgroup
   ========================================================================== */
export function MemoryThresholdsFigure() {
  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 124"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Memory limit thresholds on a number line: at 75%, the default of --eviction-threshold, the native engine starts to move data to disk; at the limit the run stops and reports memory limit (ToolError, exit 1); at the limit plus a quarter of it, at least 64 MB more, the hard stop ends the whole run; a container limit should sit above the hard stop. Memory is read every 10 ms."
      >
        {/* Main horizontal axis */}
        <line x1="24" y1="58" x2="656" y2="58" stroke="var(--ink)" strokeWidth="1.25" />

        {/* Segment ticks & labels */}
        {[
          { x: 24, top: '0', bot1: '', bot2: '', color: 'var(--ink)' },
          {
            x: 214,
            top: '0.75 × limit',
            bot1: 'native: move to disk',
            bot2: '--eviction-threshold default',
            color: 'var(--code-type)',
          },
          { x: 356, top: '1.0 × limit', bot1: 'stop', bot2: 'memory limit, exit 1', color: 'var(--mark-ink)' },
          { x: 492, top: '1.25 × limit', bot1: 'hard stop', bot2: '(at least +64 MB)', color: 'var(--violation)' },
          {
            x: 656,
            top: 'container',
            bot1: 'cgroup limit',
            bot2: 'set above hard stop',
            color: 'var(--muted)',
          },
        ].map((t) => (
          <g key={t.x}>
            <line
              x1={t.x}
              y1="46"
              x2={t.x}
              y2="70"
              stroke={t.color}
              strokeWidth={t.x === 656 ? 1.2 : 1.5}
              strokeDasharray={t.x === 656 ? '3 2' : undefined}
            />
            <text
              x={t.x}
              y="34"
              textAnchor={t.x === 24 ? 'start' : t.x === 656 ? 'end' : 'middle'}
              fill={t.color}
              fontSize="10.5"
              fontWeight="600"
              fontFamily="var(--font-mono)"
            >
              {t.top}
            </text>
            <text
              x={t.x}
              y="88"
              textAnchor={t.x === 24 ? 'start' : t.x === 656 ? 'end' : 'middle'}
              fill={t.color}
              fontSize="10.5"
              fontFamily="var(--font-serif)"
            >
              {t.bot1}
            </text>
            {t.bot2 && (
              <text
                x={t.x}
                y="104"
                textAnchor={t.x === 24 ? 'start' : t.x === 656 ? 'end' : 'middle'}
                fill="var(--muted)"
                fontSize="9.5"
                fontFamily="var(--font-serif)"
                fontStyle="italic"
              >
                {t.bot2}
              </text>
            )}
          </g>
        ))}

        {/* Example callout */}
        <text
          x="128"
          y="48"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          sampled every 10 ms
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 132"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Memory limit thresholds: at 75% the native engine moves data to disk, at 100% the run stops and reports memory limit, at 125% (at least 64 MB above the limit) the hard stop ends the run, container limit above."
      >
        <line x1="16" y1="42" x2="324" y2="42" stroke="var(--ink)" strokeWidth="1.2" />
        <line x1="16" y1="34" x2="16" y2="50" stroke="var(--ink)" strokeWidth="1.3" />
        <line x1="112" y1="34" x2="112" y2="50" stroke="var(--code-type)" strokeWidth="1.4" />
        <line x1="184" y1="34" x2="184" y2="50" stroke="var(--mark-ink)" strokeWidth="1.4" />
        <line x1="254" y1="34" x2="254" y2="50" stroke="var(--violation)" strokeWidth="1.4" />
        <line x1="316" y1="32" x2="316" y2="52" stroke="var(--muted)" strokeWidth="1.2" strokeDasharray="3 2" />

        <text x="16" y="24" fill="var(--ink)" fontSize="9.5" fontFamily="var(--font-mono)">
          0
        </text>
        <text
          x="112"
          y="24"
          textAnchor="middle"
          fill="var(--code-type)"
          fontSize="9.5"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          0.75L
        </text>
        <text
          x="184"
          y="24"
          textAnchor="middle"
          fill="var(--mark-ink)"
          fontSize="9.5"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          1.0L
        </text>
        <text
          x="254"
          y="24"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="9.5"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          1.25L
        </text>
        <text x="324" y="24" textAnchor="end" fill="var(--muted)" fontSize="9" fontFamily="var(--font-mono)">
          cgroup
        </text>

        <text x="10" y="74" fill="var(--code-type)" fontSize="10" fontFamily="var(--font-serif)">
          0.75L: native engine moves data to disk
        </text>
        <text x="10" y="92" fill="var(--mark-ink)" fontSize="10" fontFamily="var(--font-serif)">
          1.0L: stop, reports memory limit (exit 1)
        </text>
        <text x="10" y="110" fill="var(--violation)" fontSize="10" fontFamily="var(--font-serif)">
          1.25L (at least +64 MB): hard stop; keep cgroup higher
        </text>
      </svg>
    </figure>
  );
}

/* ==========================================================================
   4. CertificationPipelineFigure (docs/reference/certification.md)
      Translation proof bracket + talia-ref trace verification strip
   ========================================================================== */
export function CertificationPipelineFigure() {
  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 184"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Certification boundary diagram: in translation certification, Lean checks that the scalar source plan and the target IR lowered through ISLE denote the same Next relation, while the parser, checker, extraction and TLA+ printing are in the trusted boundary, not proved; in trace certification, talia-ref independently checks REPORT.json plus model files and reports accepted, rejected, not checked, or error."
      >
        <defs>
          <ArrowHead id="rf-cp-arr" />
          <ArrowHead id="rf-cp-ok" color="var(--holds)" />
        </defs>

        {/* Row 1: Translation certification */}
        <text x="6" y="16" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          translation certification (--certify-translation)
        </text>

        {/* Lean proof bracket */}
        <path d="M 136 28 L 136 22 L 484 22 L 484 28" fill="none" stroke="var(--holds)" strokeWidth="1.2" />
        <text
          x="310"
          y="17"
          textAnchor="middle"
          fill="var(--holds)"
          fontSize="10"
          fontWeight="600"
          fontFamily="var(--font-serif)"
        >
          Lean checks same Next relation
        </text>

        {/* Boxes */}
        {[
          { x: 6, w: 94, label: '.tal source', proved: false },
          { x: 138, w: 120, label: 'scalar plan', proved: true },
          { x: 294, w: 68, label: 'ISLE', proved: true },
          { x: 398, w: 86, label: 'target IR', proved: true },
          { x: 522, w: 146, label: 'printed TLA+', proved: false },
        ].map((b) => (
          <g key={b.x}>
            <rect
              x={b.x}
              y="32"
              width={b.w}
              height="32"
              fill={b.proved ? 'var(--holds-soft)' : 'var(--surface)'}
              stroke={b.proved ? 'var(--holds)' : 'var(--ink-2)'}
              strokeWidth={b.proved ? 1.2 : 1}
              strokeDasharray={b.proved ? undefined : '3 2'}
            />
            <text
              x={b.x + b.w / 2}
              y="52"
              textAnchor="middle"
              fill={b.proved ? 'var(--holds)' : 'var(--ink)'}
              fontSize="10.5"
              fontWeight={b.proved ? '600' : '400'}
              fontFamily="var(--font-mono)"
            >
              {b.label}
            </text>
          </g>
        ))}

        {/* Connecting arrows */}
        <line x1="100" y1="48" x2="134" y2="48" stroke="var(--ink-2)" strokeWidth="1.05" markerEnd="url(#rf-cp-arr)" />
        <line x1="258" y1="48" x2="290" y2="48" stroke="var(--holds)" strokeWidth="1.15" markerEnd="url(#rf-cp-ok)" />
        <line x1="362" y1="48" x2="394" y2="48" stroke="var(--holds)" strokeWidth="1.15" markerEnd="url(#rf-cp-ok)" />
        <line x1="484" y1="48" x2="518" y2="48" stroke="var(--ink-2)" strokeWidth="1.05" markerEnd="url(#rf-cp-arr)" />

        <text
          x="53"
          y="80"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          trusted: parser,
        </text>
        <text
          x="53"
          y="92"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          checker, extraction
        </text>
        <text
          x="595"
          y="80"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          trusted: TLA+ printing
        </text>

        {/* Row 2: Trace certification */}
        <text x="6" y="122" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          trace certification (--certify, talia-ref)
        </text>

        <rect
          x="6"
          y="134"
          width="214"
          height="32"
          fill="var(--surface)"
          stroke="var(--ink-2)"
          strokeWidth="1"
          strokeDasharray="3 2"
        />
        <text x="113" y="154" textAnchor="middle" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          REPORT.json + .tal files
        </text>

        <line
          x1="220"
          y1="150"
          x2="274"
          y2="150"
          stroke="var(--ink-2)"
          strokeWidth="1.05"
          markerEnd="url(#rf-cp-arr)"
        />

        <rect
          x="278"
          y="134"
          width="128"
          height="32"
          fill="var(--holds-soft)"
          stroke="var(--holds)"
          strokeWidth="1.2"
        />
        <text
          x="342"
          y="154"
          textAnchor="middle"
          fill="var(--holds)"
          fontSize="11"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          talia-ref
        </text>

        <line x1="406" y1="150" x2="454" y2="150" stroke="var(--holds)" strokeWidth="1.15" markerEnd="url(#rf-cp-ok)" />

        <text x="462" y="146" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          accepted, rejected,
        </text>
        <text x="462" y="163" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          not checked or error
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 162"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Certification flow: Lean checks that the scalar plan and the target IR after ISLE give the same Next; the parser and TLA+ printing are trusted, not proved; talia-ref checks REPORT.json and the .tal files and answers accepted, rejected, not checked or error."
      >
        <text x="6" y="16" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          translation certification (--certify-translation)
        </text>
        <text x="6" y="38" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          .tal (trusted) →
        </text>
        <text x="116" y="38" fill="var(--holds)" fontSize="10" fontWeight="600" fontFamily="var(--font-mono)">
          [plan → ISLE → IR]
        </text>
        <text x="260" y="38" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          → TLA+
        </text>
        <text x="116" y="56" fill="var(--holds)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          Lean checks same Next
        </text>
        <text x="260" y="56" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          (trusted)
        </text>
        <text x="6" y="96" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          trace certification (--certify, talia-ref)
        </text>
        <text x="6" y="118" fill="var(--ink)" fontSize="10" fontFamily="var(--font-mono)">
          REPORT.json + .tal → talia-ref
        </text>
        <text x="16" y="140" fill="var(--holds)" fontSize="10" fontFamily="var(--font-mono)">
          ⇒ accepted, rejected, not checked or error
        </text>
      </svg>
    </figure>
  );
}

/* ==========================================================================
   5. LayoutAnatomyFigure (docs/reference/layout.md)
      Forward chain A -> B -> C with return edge C -> A routed in lane below
   ========================================================================== */
export function LayoutAnatomyFigure() {
  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 176"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Layout geometry for left-to-right mode: state boxes A, B, and C sit in columns separated by gaps; forward edges leave right ports and enter left ports; a return edge from C to A leaves the bottom of C, runs back on a lane below the drawing, with lane spacing between runs, and enters the left side of A; shorter returns nest inside longer ones; arrow ends on one side of a state are port apart."
      >
        <defs>
          <ArrowHead id="rf-ly-arr" />
          <ArrowHead id="rf-ly-ret" color="var(--code-type)" />
        </defs>

        {/* Forward edges */}
        <line x1="138" y1="54" x2="262" y2="54" stroke="var(--ink-2)" strokeWidth="1.15" markerEnd="url(#rf-ly-arr)" />
        <line x1="362" y1="54" x2="486" y2="54" stroke="var(--ink-2)" strokeWidth="1.15" markerEnd="url(#rf-ly-arr)" />

        {/* Return edge: leaves bottom of C, runs in lane below, enters left of A */}
        <path
          d="M 540 82 L 540 132 L 16 132 L 16 62 L 34 62"
          fill="none"
          stroke="var(--code-type)"
          strokeWidth="1.2"
          markerEnd="url(#rf-ly-ret)"
        />
        <text
          x="280"
          y="124"
          textAnchor="middle"
          fill="var(--code-type)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          return lane (leaves bottom, enters left; shorter returns nest inside longer ones)
        </text>

        {/* Port spacing callout on A */}
        <circle cx="138" cy="46" r="2.2" fill="var(--mark-ink)" />
        <circle cx="138" cy="62" r="2.2" fill="var(--mark-ink)" />
        <text x="150" y="42" fill="var(--mark-ink)" fontSize="9.5" fontFamily="var(--font-mono)">
          port
        </text>

        {/* Track spacing callout */}
        <line x1="420" y1="132" x2="420" y2="152" stroke="var(--rule-strong)" strokeWidth="0.9" strokeDasharray="2 2" />
        <line x1="16" y1="152" x2="540" y2="152" stroke="var(--rule)" strokeWidth="0.85" strokeDasharray="3 3" />
        <text x="554" y="146" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
          lane
        </text>
        <text x="554" y="108" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
          lane
        </text>

        {/* State boxes */}
        {[
          { x: 38, label: 'A (init)', row: '' },
          { x: 266, label: 'B', row: '' },
          { x: 490, label: 'C', row: '' },
        ].map((b) => (
          <g key={b.x}>
            <rect x={b.x} y="26" width="100" height="56" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.2" />
            <text
              x={b.x + 50}
              y="49"
              textAnchor="middle"
              fill="var(--ink)"
              fontSize="11.5"
              fontWeight="600"
              fontFamily="var(--font-mono)"
            >
              {b.label}
            </text>
            {b.row && (
              <text
                x={b.x + 50}
                y="68"
                textAnchor="middle"
                fill="var(--muted)"
                fontSize="9.5"
                fontFamily="var(--font-mono)"
              >
                {b.row}
              </text>
            )}
          </g>
        ))}

        {/* Gap callout */}
        <line x1="142" y1="16" x2="262" y2="16" stroke="var(--rule-strong)" strokeWidth="0.9" />
        <text
          x="202"
          y="12"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          column gap (R: left→right; D: top→bottom)
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 138"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Layout for left-to-right mode: states A (initial), B, C in columns separated by column gaps, forward arrows from right ports to left ports, arrow ends on one side port apart, and a return from C to A that leaves the bottom of C, runs back on a lane below, lane spacing away, and enters A from the left; shorter returns nest inside longer ones."
      >
        <defs>
          <ArrowHead id="rf-ly-m-arr" />
          <ArrowHead id="rf-ly-m-ret" color="var(--code-type)" />
        </defs>
        <line x1="90" y1="42" x2="136" y2="42" stroke="var(--ink-2)" strokeWidth="1.05" markerEnd="url(#rf-ly-m-arr)" />
        <line
          x1="204"
          y1="42"
          x2="250"
          y2="42"
          stroke="var(--ink-2)"
          strokeWidth="1.05"
          markerEnd="url(#rf-ly-m-arr)"
        />
        <path
          d="M 288 64 L 288 102 L 10 102 L 10 48 L 22 48"
          fill="none"
          stroke="var(--code-type)"
          strokeWidth="1.15"
          markerEnd="url(#rf-ly-m-ret)"
        />
        <rect x="26" y="20" width="64" height="44" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.15" />
        <text x="58" y="46" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
          A (init)
        </text>
        <circle cx="90" cy="34" r="1.8" fill="var(--mark-ink)" />
        <circle cx="90" cy="50" r="1.8" fill="var(--mark-ink)" />
        <text x="96" y="32" fill="var(--mark-ink)" fontSize="9" fontFamily="var(--font-mono)">
          port
        </text>
        <text
          x="115"
          y="12"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          column gap (R: left→right; D: top→bottom)
        </text>
        <text x="294" y="88" fill="var(--muted)" fontSize="9" fontFamily="var(--font-mono)">
          lane
        </text>
        <rect x="140" y="20" width="64" height="44" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.15" />
        <text x="172" y="46" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
          B
        </text>
        <rect x="254" y="20" width="64" height="44" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.15" />
        <text x="286" y="46" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
          C
        </text>
        <text
          x="170"
          y="122"
          textAnchor="middle"
          fill="var(--code-type)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          return lane below (leaves bottom, enters left)
        </text>
        <text
          x="170"
          y="134"
          textAnchor="middle"
          fill="var(--code-type)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          shorter returns nest inside longer ones
        </text>
      </svg>
    </figure>
  );
}

/* ==========================================================================
   6. ImportParityFigure (docs/reference/tla-import.md)
      Spec.tla + .cfg -> import -> Spec.tal -> native vs TLC -> judge
   ========================================================================== */
export function ImportParityFigure() {
  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 144"
        className="hidden w-full sm:block"
        role="img"
        aria-label="TLA+ import and parity pipeline: Spec.tla and Spec.cfg go through talia import (subset and type check) to Spec.tal and Talia native checking on the top lane, while the original Spec.tla runs in TLC on the bottom lane; TLC is the judge, and each compared job gets one row: equal, DIFFERENT, or not judged."
      >
        <defs>
          <ArrowHead id="rf-ip-arr" />
          <ArrowHead id="rf-ip-ok" color="var(--holds)" />
        </defs>

        {/* Source */}
        <rect x="6" y="50" width="120" height="36" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.2" />
        <text
          x="66"
          y="72"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="10.5"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          Spec.tla + .cfg
        </text>

        {/* Top lane: import -> Spec.tal -> native */}
        <path
          d="M 126 60 C 154 60, 156 32, 184 32"
          fill="none"
          stroke="var(--ink-2)"
          strokeWidth="1.1"
          markerEnd="url(#rf-ip-arr)"
        />
        <rect x="188" y="14" width="128" height="36" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.15" />
        <text
          x="252"
          y="30"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="10.5"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          talia import
        </text>
        <text
          x="252"
          y="44"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          subset + types
        </text>

        <line x1="316" y1="32" x2="356" y2="32" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#rf-ip-arr)" />
        <rect
          x="360"
          y="14"
          width="138"
          height="36"
          fill="var(--holds-soft)"
          stroke="var(--holds)"
          strokeWidth="1.15"
        />
        <text
          x="429"
          y="36"
          textAnchor="middle"
          fill="var(--holds)"
          fontSize="10.5"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          Spec.tal → native
        </text>

        {/* Bottom lane: TLC */}
        <path
          d="M 126 76 C 154 76, 156 104, 184 104"
          fill="none"
          stroke="var(--ink-2)"
          strokeWidth="1.1"
          markerEnd="url(#rf-ip-arr)"
        />
        <rect
          x="188"
          y="86"
          width="310"
          height="36"
          fill="none"
          stroke="var(--ink-2)"
          strokeWidth="1.05"
          strokeDasharray="3 2.5"
        />
        <text x="343" y="108" textAnchor="middle" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          original Spec.tla → TLC (judge)
        </text>

        {/* Merge into verdict */}
        <path
          d="M 498 32 C 524 32, 526 62, 550 62"
          fill="none"
          stroke="var(--holds)"
          strokeWidth="1.1"
          markerEnd="url(#rf-ip-ok)"
        />
        <path
          d="M 498 104 C 524 104, 526 74, 550 74"
          fill="none"
          stroke="var(--ink-2)"
          strokeWidth="1.1"
          markerEnd="url(#rf-ip-arr)"
        />

        <text x="560" y="54" fill="var(--holds)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
          equal
        </text>
        <text x="560" y="72" fill="var(--violation)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
          DIFFERENT
        </text>
        <text x="560" y="90" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          not judged
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 134"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Import pipeline: Spec.tla and .cfg through talia import (subset and type check) to Spec.tal and native; the original Spec.tla runs in TLC, the judge; each compared job is equal, DIFFERENT, or not judged."
      >
        <text x="6" y="20" fill="var(--ink)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
          Spec.tla + .cfg
        </text>
        <text x="16" y="48" fill="var(--holds)" fontSize="10" fontFamily="var(--font-mono)">
          ├─ talia import (subset + types) → Spec.tal → native
        </text>
        <text x="16" y="74" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          └─ original .tla ──────────→ TLC (judge)
        </text>
        <text x="16" y="114" fill="var(--ink)" fontSize="10" fontFamily="var(--font-mono)">
          compare verdicts ⇒ equal, DIFFERENT or not judged
        </text>
      </svg>
    </figure>
  );
}

/* ==========================================================================
   7. GraphEncodingFigure (docs/reference/report-format.md)
      paths + values + states linked column tables decoding state 1 = [1, 1, 0]
   ========================================================================== */
export function GraphEncodingFigure() {
  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 156"
        className="hidden w-full sm:block"
        role="img"
        aria-label="How graph JSON encodes states without repeating values: each path (count, stage key 1, stage key 2) has its own value pool in values, and state 1 [1, 1, 0] indexes values[0][1] for count = 1, values[1][1] for stage[1] = Busy, and values[2][0] for stage[2] = Idle."
      >
        <defs>
          <ArrowHead id="rf-ge-arr" color="var(--code-type)" />
        </defs>

        {/* Left: paths */}
        <text x="6" y="18" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          paths (columns)
        </text>
        <rect x="6" y="28" width="132" height="78" fill="none" stroke="var(--rule-strong)" strokeWidth="1" />
        <text x="16" y="48" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          0: count
        </text>
        <text x="16" y="70" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          1: stage[1]
        </text>
        <text x="16" y="92" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          2: stage[2]
        </text>

        {/* Middle: values pools */}
        <text x="182" y="18" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          values (unique pool per path)
        </text>
        <rect x="182" y="28" width="212" height="78" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.1" />
        <text x="192" y="48" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          [0]: [0,{' '}
          <tspan fill="var(--code-type)" fontWeight="600">
            1
          </tspan>
          ]
        </text>
        <text x="192" y="70" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          [1]: [&quot;Idle&quot;,{' '}
          <tspan fill="var(--code-type)" fontWeight="600">
            &quot;Busy&quot;
          </tspan>
          ]
        </text>
        <text x="192" y="92" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          [2]: [
          <tspan fill="var(--code-type)" fontWeight="600">
            &quot;Idle&quot;
          </tspan>
          , &quot;Busy&quot;]
        </text>

        {/* Right: state row */}
        <text x="444" y="18" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          states[1] (index vector)
        </text>
        <rect x="444" y="28" width="224" height="78" fill="none" stroke="var(--code-type)" strokeWidth="1.15" />
        <text x="456" y="48" fill="var(--code-type)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-mono)">
          [1, 1, 0]
        </text>
        <text x="456" y="66" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          count = values[0][1] = 1
        </text>
        <text x="456" y="82" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          stage[1] = values[1][1] = &quot;Busy&quot;
        </text>
        <text x="456" y="98" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          stage[2] = values[2][0] = &quot;Idle&quot;
        </text>

        {/* Connecting arrows */}
        <line x1="138" y1="67" x2="178" y2="67" stroke="var(--code-type)" strokeWidth="1" markerEnd="url(#rf-ge-arr)" />
        <line x1="444" y1="67" x2="398" y2="67" stroke="var(--code-type)" strokeWidth="1" markerEnd="url(#rf-ge-arr)" />

        <text x="6" y="136" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)">
          Each distinct value of a path is stored once in values[path]; every state row stores only integer indices.
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 132"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Decoding graph state 1 = [1, 1, 0]: values[0][1] gives count = 1, values[1][1] gives stage[1] = Busy, values[2][0] gives stage[2] = Idle; each value is stored once per path and states store integer indices."
      >
        <text x="6" y="18" fill="var(--code-type)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
          states[1] = [1, 1, 0]
        </text>
        <text x="14" y="44" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          path 0 (count): values[0][1] = 1
        </text>
        <text x="14" y="66" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          path 1 (stage[1]): values[1][1] = &quot;Busy&quot;
        </text>
        <text x="14" y="88" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          path 2 (stage[2]): values[2][0] = &quot;Idle&quot;
        </text>
        <text x="6" y="116" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)">
          Values stored once per path; states store integer indices.
        </text>
      </svg>
    </figure>
  );
}

/* ==========================================================================
   8. GraphTreeDirectionFigure (docs/reference/libraries.md)
      4-node child -> parent tree + successors / reachable / reachable - starts
   ========================================================================== */
export function GraphTreeDirectionFigure() {
  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 144"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Edge direction in talia:graphs: is_tree_with_root(nodes, edges, root) expects edges pointing from child to parent (2 to 1, 3 to 1, 4 to 2); for starting set {4}, successors is {2}, reachable is {4, 2, 1}, and reachable minus starts is {2, 1}."
      >
        <defs>
          <ArrowHead id="rf-gt-arr" color="var(--code-type)" />
        </defs>

        {/* Left: 4-node child -> parent tree */}
        <text x="6" y="18" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          child → parent: is_tree_with_root(nodes, edges, 1)
        </text>

        {/* Edges pointing UP to root 1 */}
        <line
          x1="78"
          y1="74"
          x2="122"
          y2="48"
          stroke="var(--code-type)"
          strokeWidth="1.15"
          markerEnd="url(#rf-gt-arr)"
        />
        <line
          x1="194"
          y1="74"
          x2="150"
          y2="48"
          stroke="var(--code-type)"
          strokeWidth="1.15"
          markerEnd="url(#rf-gt-arr)"
        />
        <line
          x1="72"
          y1="114"
          x2="72"
          y2="90"
          stroke="var(--code-type)"
          strokeWidth="1.15"
          markerEnd="url(#rf-gt-arr)"
        />

        {/* Nodes */}
        {[
          { x: 136, y: 40, label: '1', note: 'root' },
          { x: 72, y: 78, label: '2', note: '' },
          { x: 200, y: 78, label: '3', note: '' },
          { x: 72, y: 122, label: '4', note: 'start' },
        ].map((n) => (
          <g key={n.label}>
            <circle
              cx={n.x}
              cy={n.y}
              r="11"
              fill={n.label === '1' ? 'var(--holds-soft)' : 'var(--surface)'}
              stroke={n.label === '1' ? 'var(--holds)' : 'var(--ink)'}
              strokeWidth="1.2"
            />
            <text
              x={n.x}
              y={n.y + 4}
              textAnchor="middle"
              fill="var(--ink)"
              fontSize="11"
              fontWeight="600"
              fontFamily="var(--font-mono)"
            >
              {n.label}
            </text>
            {n.note && (
              <text
                x={n.x + 18}
                y={n.y + 4}
                fill="var(--muted)"
                fontSize="9.5"
                fontFamily="var(--font-serif)"
                fontStyle="italic"
              >
                {n.note}
              </text>
            )}
          </g>
        ))}

        {/* Right: query outputs */}
        <text x="296" y="34" fill="var(--ink)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
          edges = {'{(2, 1), (3, 1), (4, 2)}'}
        </text>
        <text x="296" y="64" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          successors(edges, 4) = {'{2}'}
        </text>
        <text x="296" y="88" fill="var(--code-type)" fontSize="10.5" fontFamily="var(--font-mono)">
          reachable(edges, {'{4}'}) = {'{4, 2, 1}'}
        </text>
        <text x="296" y="112" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-mono)">
          reachable(edges, {'{4}'}) - {'{4}'} = {'{2, 1}'}
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 132"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Tree edges point child to parent: 4 to 2 to 1 and 3 to 1; reachable from {4} is {4, 2, 1}."
      >
        <text x="6" y="18" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          child → parent (root = 1)
        </text>
        <text x="6" y="42" fill="var(--ink)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
          4 → 2 → 1 and 3 → 1
        </text>
        <text x="10" y="78" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          successors(edges, 4) = {'{2}'}
        </text>
        <text x="10" y="98" fill="var(--code-type)" fontSize="10" fontFamily="var(--font-mono)">
          reachable(edges, {'{4}'}) = {'{4, 2, 1}'}
        </text>
        <text x="10" y="118" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
          reachable - starts = {'{2, 1}'}
        </text>
      </svg>
    </figure>
  );
}

/* ==========================================================================
   9. ReleaseFlowFigure (docs/reference/release-procedure.md)
      The ten Publish steps of the page, in its order and numbering
   ========================================================================== */
export function ReleaseFlowFigure() {
  const steps = [
    { l1: '1. benchmark', l2: 'the release benchmark' },
    { l1: '2. version', l2: 'and changelog, to main' },
    { l1: '3. release tier', l2: 'commit receipt, push tag' },
    { l1: '4. approve', l2: 'the release environment' },
    { l1: '5. review', l2: 'the draft, SHA256SUMS' },
    { l1: '6. wasm, site', l2: 'wasm-check, site-check' },
    { l1: '7. publish', l2: 'the draft' },
    { l1: '8. site-deploy', l2: 'to Cloudflare Pages' },
    { l1: '9. crates.io', l2: 'skip in beta' },
    { l1: '10. announce', l2: 'the release' },
  ];
  const xs = [6, 142, 278, 414, 550];

  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 144"
        className="hidden w-full sm:block"
        role="img"
        aria-label="The ten steps of Publish, in order: 1 run the release benchmark; 2 update the version and the changelog and merge to main; 3 run the release tier, commit its receipt and push the tag; 4 approve the release environment; 5 review the draft and verify SHA256SUMS; 6 check the wasm build and the site; 7 publish the draft; 8 let site-deploy.yml deploy the site to Cloudflare Pages; 9 skip crates.io in beta (publish is false); 10 announce the release."
      >
        <defs>
          <ArrowHead id="rf-rl-arr" />
          <ArrowHead id="rf-rl-h" color="var(--mark-ink)" />
        </defs>

        {steps.map((s, i) => {
          const x = xs[i % 5];
          const y = i < 5 ? 14 : 88;
          return (
            <g key={s.l1}>
              <rect
                x={x}
                y={y}
                width="118"
                height="42"
                fill="var(--surface)"
                stroke="var(--mark-ink)"
                strokeWidth="1.15"
              />
              <text
                x={x + 59}
                y={y + 18}
                textAnchor="middle"
                fill="var(--ink)"
                fontSize="10"
                fontWeight="600"
                fontFamily="var(--font-mono)"
              >
                {s.l1}
              </text>
              <text
                x={x + 59}
                y={y + 33}
                textAnchor="middle"
                fill="var(--muted)"
                fontSize="9.5"
                fontFamily="var(--font-serif)"
                fontStyle="italic"
              >
                {s.l2}
              </text>
              {i % 5 < 4 && (
                <line
                  x1={x + 118}
                  y1={y + 21}
                  x2={x + 134}
                  y2={y + 21}
                  stroke="var(--ink-2)"
                  strokeWidth="1.05"
                  markerEnd="url(#rf-rl-arr)"
                />
              )}
            </g>
          );
        })}

        {/* Turn down to row 2 */}
        <path
          d="M 609 56 L 609 70 L 65 70 L 65 84"
          fill="none"
          stroke="var(--mark-ink)"
          strokeWidth="1.1"
          markerEnd="url(#rf-rl-h)"
        />
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 146"
        className="block w-full sm:hidden"
        role="img"
        aria-label="The ten steps of Publish, in order: benchmark; version and changelog; release tier, receipt and tag; approve the release environment; review the draft; wasm and site check; publish the draft; site-deploy to Cloudflare Pages; skip crates.io in beta; announce."
      >
        {steps.map((s, i) => (
          <text key={s.l1} x="6" y={14 + i * 13.5} fill="var(--ink)" fontSize="9.5" fontFamily="var(--font-mono)">
            {s.l1}: {s.l2}
          </text>
        ))}
      </svg>
    </figure>
  );
}
