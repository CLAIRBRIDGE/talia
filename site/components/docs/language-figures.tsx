/* Flat monograph schematics for docs/reference/language.md.
   - ModelAnatomyFigure: four-part structure (Data, Behavior, Claims, Run configuration).
   - ExpressionLevelsFigure: four temporal levels (Constant, State, Step, Run) and what each may read.
   - InstanceKindsFigure: plain inst vs. indexed inst[i in D] vs. mapped inst ... maps { ... }.
   - ActionStepFigure: atomic step pipeline (pre-state -> require -> assert -> simultaneous next + automatic carry-over -> post-state). */

import refinementRecorded from '@/lib/docs-models/refinement/recorded.json';

function StealthArrow({ id, color = 'var(--ink-2)' }: { id: string; color?: string }) {
  return (
    <marker id={id} viewBox="0 0 8 6" refX="7.2" refY="3" markerWidth="7" markerHeight="5.5" orient="auto">
      <path d="M0 0.4 L7.4 3 L0 5.6 L1.9 3 Z" fill={color} />
    </marker>
  );
}

/* ==========================================================================
   Figure 1 — Four-part anatomy of a Talia model
   ========================================================================== */
export function ModelAnatomyFigure() {
  const boxes = [
    { x: 6, w: 148, title: 'Data', sub: 'what exists', items: ['type, param, const', 'state, derived', 'init'] },
    { x: 180, w: 148, title: 'Behavior', sub: 'what can happen', items: ['action, update', 'env action', 'step'] },
    { x: 354, w: 148, title: 'Claims', sub: 'what you ask', items: ['invariant, reach', 'assert', 'temporal'] },
    {
      x: 526,
      w: 148,
      title: 'Run config',
      sub: 'how you check it',
      items: ['spec (fair, view)', 'expect, allow', 'scenario'],
    },
  ];

  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 144"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Four-part structure of a Talia model: Data declarations (type, param, state, init) feed Behavior (action, update, step), which is checked against Claims (invariant, reach, temporal), configured externally by Run config (spec and scenario)."
      >
        <defs>
          <StealthArrow id="tk-ma-arr" />
        </defs>

        {boxes.map((b, i) => (
          <g key={b.title}>
            <rect
              x={b.x}
              y="10"
              width={b.w}
              height="108"
              fill={i === 3 ? 'var(--surface)' : 'none'}
              stroke={i === 3 ? 'var(--mark-ink)' : 'var(--ink)'}
              strokeWidth={i === 3 ? '1.15' : '1.05'}
              strokeDasharray={i === 3 ? '4 2.5' : undefined}
            />
            <text
              x={b.x + 10}
              y="28"
              fill={i === 3 ? 'var(--mark-ink)' : 'var(--ink)'}
              fontSize="12"
              fontWeight="600"
              fontFamily="var(--font-serif)"
            >
              {b.title}
            </text>
            <text
              x={b.x + 10}
              y="43"
              fill="var(--muted)"
              fontSize="10"
              fontFamily="var(--font-serif)"
              fontStyle="italic"
            >
              {b.sub}
            </text>
            <line x1={b.x + 10} y1="51" x2={b.x + b.w - 10} y2="51" stroke="var(--rule)" strokeWidth="0.8" />
            {b.items.map((item, j) => (
              <text
                key={item}
                x={b.x + 10}
                y={69 + j * 18}
                fill="var(--ink-2)"
                fontSize="10.5"
                fontFamily="var(--font-mono)"
              >
                {item}
              </text>
            ))}
          </g>
        ))}

        {/* Flow arrows: Data -> Behavior -> Claims <- Run config */}
        <line x1="154" y1="64" x2="178" y2="64" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#tk-ma-arr)" />
        <line x1="328" y1="64" x2="352" y2="64" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#tk-ma-arr)" />
        <line
          x1="526"
          y1="64"
          x2="504"
          y2="64"
          stroke="var(--mark-ink)"
          strokeWidth="1.1"
          markerEnd="url(#tk-ma-arr)"
        />

        <text x="253" y="136" textAnchor="middle" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)">
          model (shared across runs)
        </text>
        <text x="601" y="136" textAnchor="middle" fill="var(--mark-ink)" fontSize="10.5" fontFamily="var(--font-serif)">
          varied per check
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 228"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Four-part structure of a Talia model: Data (type, param, const, state, derived, init) feeds Behavior (action, update, env action, step), which is checked against Claims (invariant, reach, assert, temporal), configured externally by Run config (spec with fair and view, expect, allow, scenario)."
      >
        <defs>
          <StealthArrow id="tk-ma-m-arr" />
        </defs>
        {[
          { x: 6, y: 8, title: 'Data', items: ['type, param, const', 'state, derived, init'], dashed: false },
          { x: 176, y: 8, title: 'Behavior', items: ['action, update', 'env action, step'], dashed: false },
          { x: 6, y: 122, title: 'Claims', items: ['invariant, reach', 'assert, temporal'], dashed: false },
          {
            x: 176,
            y: 122,
            title: 'Run config',
            items: ['spec (fair, view)', 'expect, allow, scenario'],
            dashed: true,
          },
        ].map((b) => (
          <g key={b.title}>
            <rect
              x={b.x}
              y={b.y}
              width="158"
              height="82"
              fill={b.dashed ? 'var(--surface)' : 'none'}
              stroke={b.dashed ? 'var(--mark-ink)' : 'var(--ink)'}
              strokeWidth="1.05"
              strokeDasharray={b.dashed ? '4 2.5' : undefined}
            />
            <text
              x={b.x + 10}
              y={b.y + 24}
              fill={b.dashed ? 'var(--mark-ink)' : 'var(--ink)'}
              fontSize="12"
              fontWeight="600"
              fontFamily="var(--font-serif)"
            >
              {b.title}
            </text>
            {b.items.map((item, j) => (
              <text
                key={item}
                x={b.x + 10}
                y={b.y + 46 + j * 16}
                fill="var(--ink-2)"
                fontSize="10"
                fontFamily="var(--font-mono)"
              >
                {item}
              </text>
            ))}
          </g>
        ))}
        <line x1="164" y1="49" x2="174" y2="49" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-ma-m-arr)" />
        <line x1="200" y1="92" x2="152" y2="120" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-ma-m-arr)" />
        <line
          x1="176"
          y1="163"
          x2="166"
          y2="163"
          stroke="var(--mark-ink)"
          strokeWidth="1"
          markerEnd="url(#tk-ma-m-arr)"
        />
        <text x="170" y="220" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)">
          One model checked under many specs and scenarios
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 1.</span> A Talia model keeps run assumptions (
        <code className="t-mono text-[0.9em]">spec</code>, <code className="t-mono text-[0.9em]">scenario</code>)
        outside the state machine so the same model can be checked under fair and unfair specs or different parameter
        sizes without editing its actions.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Figure 2 — Four temporal expression levels (dependency spine, no boxes)
   ========================================================================== */
export function ExpressionLevelsFigure() {
  const rows = [
    { y: 24, level: 'Constant', decls: 'param, const, assume', adds: 'no state', color: 'var(--ink-2)' },
    {
      y: 66,
      level: 'State',
      decls: 'state, derived, fn, invariant, reach',
      adds: '+ current state x',
      color: 'var(--ink)',
    },
    {
      y: 108,
      level: 'Step',
      decls: 'action, update, next, step invariant',
      adds: '+ next state x′',
      color: 'var(--code-type)',
    },
    {
      y: 150,
      level: 'Temporal',
      decls: 'temporal, fair, strong fair, spec',
      adds: '+ infinite runs (always, eventually)',
      color: 'var(--mark-ink)',
    },
  ];

  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 182"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Four ascending temporal levels in Talia connected along a dependency spine: Constant (param, const, assume; no state) feeds State (state, derived, fn, invariant, reach; adds current state x), which feeds Step (action, update, next, step invariant; adds next state x'), which feeds Temporal (temporal, fair, strong fair, spec; adds infinite runs). Lower levels cannot read higher levels."
      >
        <defs>
          <StealthArrow id="tk-el-arr" />
          <StealthArrow id="tk-el-err" color="var(--violation)" />
        </defs>

        {[0, 1, 2].map((i) => (
          <line
            key={rows[i].level}
            x1="22"
            y1={rows[i].y + 7}
            x2="22"
            y2={rows[i + 1].y - 9}
            stroke="var(--ink-2)"
            strokeWidth="1.1"
            markerEnd="url(#tk-el-arr)"
          />
        ))}

        {rows.map((r) => (
          <g key={r.level}>
            <circle cx="22" cy={r.y} r="5" fill="var(--paper)" stroke={r.color} strokeWidth="1.35" />
            <text x="40" y={r.y + 4} fill={r.color} fontSize="12" fontWeight="600" fontFamily="var(--font-serif)">
              {r.level}
            </text>
            <text x="120" y={r.y + 4} fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
              {r.decls}
            </text>
            <text
              x="592"
              y={r.y + 4}
              textAnchor="end"
              fill={r.color}
              fontSize="10.5"
              fontFamily="var(--font-serif)"
              fontStyle="italic"
            >
              {r.adds}
            </text>
          </g>
        ))}

        <path
          d="M 610 150 C 628 118, 628 56, 610 24"
          fill="none"
          stroke="var(--violation)"
          strokeWidth="1.05"
          strokeDasharray="3 2.5"
          markerEnd="url(#tk-el-err)"
        />
        <text x="634" y="83" fill="var(--violation)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          rejected
        </text>
        <text x="634" y="97" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          (upward)
        </text>

        <text x="22" y="174" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          each level may read everything above it
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 198"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Four temporal levels in Talia: Constant feeds State, State feeds Step, Step feeds Temporal. Lower levels cannot read higher levels."
      >
        <defs>
          <StealthArrow id="tk-el-m-arr" />
        </defs>
        {[0, 1, 2].map((i) => (
          <line
            key={rows[i].level}
            x1="16"
            y1={24 + i * 44 + 6}
            x2="16"
            y2={24 + (i + 1) * 44 - 8}
            stroke="var(--ink-2)"
            strokeWidth="1"
            markerEnd="url(#tk-el-m-arr)"
          />
        ))}
        {rows.map((r, i) => {
          const y = 24 + i * 44;
          return (
            <g key={r.level}>
              <circle cx="16" cy={y} r="4.5" fill="var(--paper)" stroke={r.color} strokeWidth="1.3" />
              <text x="30" y={y + 3} fill={r.color} fontSize="11.5" fontWeight="600" fontFamily="var(--font-serif)">
                {r.level}
              </text>
              <text
                x="332"
                y={y + 3}
                textAnchor="end"
                fill={r.color}
                fontSize="10"
                fontFamily="var(--font-serif)"
                fontStyle="italic"
              >
                {r.adds}
              </text>
              <text x="30" y={y + 19} fill="var(--ink-2)" fontSize="9.5" fontFamily="var(--font-mono)">
                {r.decls}
              </text>
            </g>
          );
        })}
        <text x="16" y="190" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          each level may read the levels above it, never those below
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 2.</span> Every declaration belongs to one temporal level.
        Higher levels may read lower ones, and the compiler rejects primes or temporal operators where a lower level is
        required.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Figure 1 (modules-and-refinement.md) — Plain, indexed, and mapped instances
   ========================================================================== */
export function InstanceKindsFigure() {
  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 176"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Three instance forms: plain inst creates one component with its own state like a struct field; indexed inst[i in D] creates one component per ID like a map over D; mapped inst ... maps adds no state and adapts your variables to a simpler reference spec for refines."
      >
        <defs>
          <StealthArrow id="tk-ik-arr" />
          <StealthArrow id="tk-ik-m" color="var(--mark-ink)" />
        </defs>

        {/* Panel 1: Plain */}
        <g>
          <text x="6" y="18" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-mono)">
            inst c = m(...)
          </text>
          <text x="6" y="34" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            one component (like a field)
          </text>
          <rect x="12" y="54" width="184" height="66" fill="none" stroke="var(--ink)" strokeWidth="1.05" />
          <text x="24" y="76" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
            c.buffer: List(Req)
          </text>
          <text x="24" y="96" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
            c.send(x), c.receive()
          </text>
          <text x="6" y="148" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
            Own copy of m&apos;s state and actions.
          </text>
        </g>

        {/* Panel 2: Indexed */}
        <g transform="translate(238, 0)">
          <text x="0" y="18" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-mono)">
            inst cs[i in D] = m()
          </text>
          <text x="0" y="34" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            one per ID (like Map(D, m))
          </text>
          <rect x="6" y="54" width="192" height="66" fill="none" stroke="var(--ink)" strokeWidth="1.05" />
          <text x="18" y="76" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
            cs[i].n (stored per i)
          </text>
          <text x="18" y="96" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
            cs[i].tick, fair cs[i].tick
          </text>
          <text x="0" y="148" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
            A family of components, one module.
          </text>
        </g>

        {/* Panel 3: Mapped */}
        <g transform="translate(472, 0)">
          <text x="0" y="18" fill="var(--mark-ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-mono)">
            inst a = m() maps {'{...}'}
          </text>
          <text x="0" y="34" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
            adapter to a spec (no new state)
          </text>
          <rect x="6" y="54" width="76" height="44" fill="none" stroke="var(--ink-2)" strokeWidth="1" />
          <text x="44" y="80" textAnchor="middle" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
            your state
          </text>
          <line
            x1="82"
            y1="76"
            x2="118"
            y2="76"
            stroke="var(--mark-ink)"
            strokeWidth="1.15"
            markerEnd="url(#tk-ik-m)"
          />
          <rect
            x="122"
            y="54"
            width="76"
            height="44"
            fill="var(--surface)"
            stroke="var(--mark-ink)"
            strokeWidth="1.1"
            strokeDasharray="3 2.5"
          />
          <text x="160" y="80" textAnchor="middle" fill="var(--mark-ink)" fontSize="10" fontFamily="var(--font-mono)">
            spec state
          </text>
          <text x="0" y="124" fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
            refines a; assert job a.ok
          </text>
          <text x="0" y="148" fill="var(--mark-ink)" fontSize="10.5" fontFamily="var(--font-serif)">
            Checks your model against a spec.
          </text>
        </g>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 202"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Three instance forms: plain inst adds one component, indexed inst adds one component per ID in D, mapped inst adds no state and adapts your variables to a reference spec."
      >
        {[
          {
            y: 8,
            code: 'inst c = m(...)',
            desc: 'One component with its own state and actions (like a field).',
            accent: false,
          },
          { y: 74, code: 'inst cs[i in D] = m()', desc: 'One component per ID in D (like Map(D, m)).', accent: false },
          {
            y: 140,
            code: 'inst a = m() maps { ... }',
            desc: 'No new state; adapts your state to a spec (refines a).',
            accent: true,
          },
        ].map((r) => (
          <g key={r.code}>
            <rect
              x="6"
              y={r.y}
              width="328"
              height="54"
              fill={r.accent ? 'var(--surface)' : 'none'}
              stroke={r.accent ? 'var(--mark-ink)' : 'var(--ink)'}
              strokeWidth="1"
              strokeDasharray={r.accent ? '4 2.5' : undefined}
            />
            <text
              x="14"
              y={r.y + 22}
              fill={r.accent ? 'var(--mark-ink)' : 'var(--ink)'}
              fontSize="11"
              fontWeight="600"
              fontFamily="var(--font-mono)"
            >
              {r.code}
            </text>
            <text x="14" y={r.y + 42} fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
              {r.desc}
            </text>
          </g>
        ))}
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 1.</span> Plain and indexed{' '}
        <code className="t-mono text-[0.9em]">inst</code> add concrete components (expanded into fixed state variables
        before checking). <code className="t-mono text-[0.9em]">maps</code> adds no state: it adapts your model&apos;s
        variables to a simpler spec so Talia can check <code className="t-mono text-[0.9em]">refines</code>.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Figure 4 — Atomic action step (require -> assert -> simultaneous next)
   ========================================================================== */
export function ActionStepFigure() {
  return (
    <figure className="not-prose my-9">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 154"
        className="hidden w-full sm:block"
        role="img"
        aria-label="How one action step executes: Pre-state (x, y) passes through require guards (false disables the action with no error) and optional assert checks (false reports a counterexample), then simultaneous next writes compute x' from pre-state while omitted y stays unchanged automatically, producing Post-state (x', y)."
      >
        <defs>
          <StealthArrow id="tk-as-arr" />
          <StealthArrow id="tk-as-err" color="var(--violation)" />
          <StealthArrow id="tk-as-ok" color="var(--holds)" />
        </defs>

        {/* Pre-state */}
        <rect x="6" y="28" width="96" height="58" fill="none" stroke="var(--ink)" strokeWidth="1.1" />
        <text
          x="54"
          y="51"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="11"
          fontWeight="600"
          fontFamily="var(--font-serif)"
        >
          Pre-state
        </text>
        <text x="54" y="70" textAnchor="middle" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          (x, y)
        </text>

        {/* Arrow -> require */}
        <line x1="102" y1="57" x2="132" y2="57" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#tk-as-arr)" />

        {/* require */}
        <rect x="134" y="28" width="112" height="58" fill="none" stroke="var(--ink)" strokeWidth="1.05" />
        <text
          x="190"
          y="51"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="11"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          require
        </text>
        <text
          x="190"
          y="70"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          guards (in order)
        </text>
        {/* false branch */}
        <line
          x1="190"
          y1="86"
          x2="190"
          y2="118"
          stroke="var(--muted)"
          strokeWidth="1"
          strokeDasharray="3 2.5"
          markerEnd="url(#tk-as-arr)"
        />
        <text
          x="190"
          y="136"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          false ⇒ disabled (no error)
        </text>

        {/* Arrow -> assert */}
        <line x1="246" y1="57" x2="276" y2="57" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#tk-as-arr)" />

        {/* assert */}
        <rect
          x="278"
          y="28"
          width="102"
          height="58"
          fill="none"
          stroke="var(--ink-2)"
          strokeWidth="1"
          strokeDasharray="3 2.5"
        />
        <text
          x="329"
          y="51"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="11"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          assert
        </text>
        <text
          x="329"
          y="70"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          optional check
        </text>
        <line
          x1="329"
          y1="86"
          x2="329"
          y2="118"
          stroke="var(--violation)"
          strokeWidth="1.1"
          markerEnd="url(#tk-as-err)"
        />
        <text
          x="329"
          y="136"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          false ⇒ counterexample
        </text>

        {/* Arrow -> next */}
        <line x1="380" y1="57" x2="410" y2="57" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#tk-as-arr)" />

        {/* next */}
        <rect x="412" y="22" width="136" height="70" fill="var(--surface)" stroke="var(--holds)" strokeWidth="1.15" />
        <text
          x="480"
          y="42"
          textAnchor="middle"
          fill="var(--holds)"
          fontSize="11"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          next {'{ ... }'}
        </text>
        <text x="480" y="61" textAnchor="middle" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          x′ = f(x, y)
        </text>
        <text
          x="480"
          y="79"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          omitted y′ = y kept
        </text>

        {/* Arrow -> Post-state */}
        <line x1="548" y1="57" x2="578" y2="57" stroke="var(--holds)" strokeWidth="1.2" markerEnd="url(#tk-as-ok)" />

        {/* Post-state */}
        <rect x="580" y="28" width="94" height="58" fill="none" stroke="var(--holds)" strokeWidth="1.15" />
        <text
          x="627"
          y="51"
          textAnchor="middle"
          fill="var(--holds)"
          fontSize="11"
          fontWeight="600"
          fontFamily="var(--font-serif)"
        >
          Post-state
        </text>
        <text x="627" y="70" textAnchor="middle" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          (x′, y)
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 162"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Action step pipeline: pre-state passes require and optional assert, then simultaneous next updates x' while keeping omitted y unchanged."
      >
        <defs>
          <StealthArrow id="tk-as-m-arr" />
          <StealthArrow id="tk-as-m-ok" color="var(--holds)" />
        </defs>
        <rect x="6" y="16" width="84" height="44" fill="none" stroke="var(--ink)" strokeWidth="1.05" />
        <text x="48" y="42" textAnchor="middle" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          require
        </text>
        <line x1="90" y1="38" x2="114" y2="38" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-as-m-arr)" />
        <rect
          x="116"
          y="16"
          width="84"
          height="44"
          fill="none"
          stroke="var(--ink-2)"
          strokeWidth="1"
          strokeDasharray="3 2.5"
        />
        <text x="158" y="42" textAnchor="middle" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          assert
        </text>
        <line x1="200" y1="38" x2="224" y2="38" stroke="var(--holds)" strokeWidth="1.1" markerEnd="url(#tk-as-m-ok)" />
        <rect x="226" y="16" width="108" height="44" fill="var(--surface)" stroke="var(--holds)" strokeWidth="1.1" />
        <text x="280" y="42" textAnchor="middle" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-mono)">
          next {'{ x′ = … }'}
        </text>
        <text x="14" y="88" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)">
          False require disables the action (not an error).
        </text>
        <text x="14" y="110" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-serif)">
          False assert reports a counterexample.
        </text>
        <text x="14" y="132" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-serif)">
          Unprimed reads see pre-state; omitted vars stay unchanged.
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 1.</span> Every action is one atomic step. Unprimed names read
        the pre-state, primed names read or write the post-state, and any variable you omit from{' '}
        <code className="t-mono text-[0.9em]">next</code> keeps its value without an{' '}
        <code className="t-mono text-[0.9em]">UNCHANGED</code> list.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Inline diagram — How derived expands unprimed vs. primed (no assignment)
   ========================================================================== */
export function DerivedExpansionFigure() {
  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 132"
        className="hidden w-full sm:block"
        role="img"
        aria-label="How a derived value expands: derived at_limit = count == limit expands unprimed at_limit to count == limit (pre-state) and primed at_limit' to count' == limit (post-state inside next or a step invariant), while assigning at_limit' = True is rejected."
      >
        <defs>
          <StealthArrow id="tk-de-arr" />
          <StealthArrow id="tk-de-ok" color="var(--code-type)" />
        </defs>

        <text x="6" y="42" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          definition
        </text>
        <text x="6" y="64" fill="var(--ink)" fontSize="11.5" fontWeight="600" fontFamily="var(--font-mono)">
          derived at_limit = count == limit
        </text>

        <path
          d="M 254 58 C 284 58, 286 24, 316 24"
          fill="none"
          stroke="var(--ink-2)"
          strokeWidth="1.05"
          markerEnd="url(#tk-de-arr)"
        />
        <path
          d="M 254 62 C 284 62, 286 68, 316 68"
          fill="none"
          stroke="var(--code-type)"
          strokeWidth="1.1"
          markerEnd="url(#tk-de-ok)"
        />

        <text x="324" y="28" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
          at_limit
        </text>
        <text x="394" y="28" fill="var(--muted)" fontSize="11" fontFamily="var(--font-serif)">
          ⇒
        </text>
        <text x="412" y="28" fill="var(--ink-2)" fontSize="11" fontFamily="var(--font-mono)">
          count == limit
        </text>
        <text x="530" y="28" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          (before step)
        </text>

        <text x="324" y="72" fill="var(--code-type)" fontSize="11" fontFamily="var(--font-mono)">
          at_limit′
        </text>
        <text x="394" y="72" fill="var(--code-type)" fontSize="11" fontFamily="var(--font-serif)">
          ⇒
        </text>
        <text x="412" y="72" fill="var(--code-type)" fontSize="11" fontFamily="var(--font-mono)">
          count′ == limit
        </text>
        <text x="530" y="72" fill="var(--code-type)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          (after step)
        </text>

        <text x="324" y="116" fill="var(--violation)" fontSize="11" fontFamily="var(--font-mono)">
          ✗ at_limit′ = True
        </text>
        <text x="466" y="116" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)" fontStyle="italic">
          not a stored variable (cannot assign; no cycles)
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 132"
        className="block w-full sm:hidden"
        role="img"
        aria-label="How derived at_limit = count == limit expands unprimed to count == limit and primed to count' == limit, while assignment is rejected."
      >
        <text x="6" y="18" fill="var(--ink)" fontSize="11" fontWeight="600" fontFamily="var(--font-mono)">
          derived at_limit = count == limit
        </text>
        <text x="14" y="48" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          at_limit ⇒ count == limit
        </text>
        <text
          x="332"
          y="48"
          textAnchor="end"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          pre-state
        </text>
        <text x="14" y="76" fill="var(--code-type)" fontSize="10.5" fontFamily="var(--font-mono)">
          at_limit′ ⇒ count′ == limit
        </text>
        <text
          x="332"
          y="76"
          textAnchor="end"
          fill="var(--code-type)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          post-state
        </text>
        <text x="14" y="116" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-mono)">
          ✗ at_limit′ = True
        </text>
        <text
          x="332"
          y="116"
          textAnchor="end"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          never assigned; no cycles
        </text>
      </svg>
    </figure>
  );
}

/* ==========================================================================
   Process desugaring diagram (docs/reference/language.md ## Processes)
   ========================================================================== */
export function ProcessDesugarFigure() {
  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 156"
        className="hidden w-full sm:block"
        role="img"
        aria-label="How a process declaration expands: process worker(ids) tracks phase: Phase start Idle generates type Phase, state phase[ids]: Phase, initial assignment phase |-> Idle, and group action worker(self); member action take(self: worker[Idle -> Busy]) adds require phase[self] == Idle and phase'[self] = Busy."
      >
        <defs>
          <StealthArrow id="tk-pd-arr" />
          <StealthArrow id="tk-pd-ok" color="var(--code-type)" />
        </defs>

        {/* Left: authored shorthand */}
        <text x="6" y="18" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          you write
        </text>
        <text x="6" y="42" fill="var(--ink)" fontSize="11" fontWeight="600" fontFamily="var(--font-mono)">
          process worker(ids)
        </text>
        <text x="18" y="60" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          tracks phase: Phase start Idle
        </text>

        <text x="6" y="106" fill="var(--code-type)" fontSize="11" fontWeight="600" fontFamily="var(--font-mono)">
          action take(
        </text>
        <text x="18" y="124" fill="var(--code-type)" fontSize="10.5" fontFamily="var(--font-mono)">
          self: worker[Idle -&gt; Busy])
        </text>

        {/* Arrows */}
        <line x1="252" y1="50" x2="314" y2="50" stroke="var(--ink-2)" strokeWidth="1.05" markerEnd="url(#tk-pd-arr)" />
        <line
          x1="252"
          y1="116"
          x2="314"
          y2="116"
          stroke="var(--code-type)"
          strokeWidth="1.1"
          markerEnd="url(#tk-pd-ok)"
        />

        {/* Right: generated declarations */}
        <text x="326" y="18" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          Talia generates
        </text>
        <text x="326" y="38" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          type Phase {'{ Idle, Busy, Done }'}
        </text>
        <text x="326" y="56" fill="var(--ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          state phase[ids]: Phase
        </text>
        <text x="326" y="74" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          init: phase |-&gt; Idle; group worker(self)
        </text>

        <text x="326" y="112" fill="var(--code-type)" fontSize="10.5" fontFamily="var(--font-mono)">
          require phase[self] == Idle
        </text>
        <text x="326" y="132" fill="var(--code-type)" fontSize="10.5" fontFamily="var(--font-mono)">
          next {'{ phase′[self] = Busy; ... }'}
        </text>
        <text x="326" y="150" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          step {'{ worker }'} expands to choose self in ids {'{ worker(self) }'}
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 162"
        className="block w-full sm:hidden"
        role="img"
        aria-label="How process worker(ids) tracks phase: Phase start Idle generates type Phase, state phase[ids], the init phase |-> Idle, and the group action worker(self); the member header worker[Idle -> Busy] adds the guard phase[self] == Idle and the write phase'[self] = Busy."
      >
        <text x="6" y="18" fill="var(--ink)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
          process worker(ids) tracks phase: Phase start Idle
        </text>
        <text x="14" y="38" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          ⇒ type Phase + state phase[ids] + init
        </text>
        <text x="14" y="56" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          ⇒ group action worker(self)
        </text>
        <text x="6" y="96" fill="var(--code-type)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-mono)">
          self: worker[Idle -&gt; Busy]
        </text>
        <text x="14" y="118" fill="var(--code-type)" fontSize="10" fontFamily="var(--font-mono)">
          ⇒ require phase[self] == Idle
        </text>
        <text x="14" y="136" fill="var(--code-type)" fontSize="10" fontFamily="var(--font-mono)">
          ⇒ next {'{ phase′[self] = Busy; ... }'}
        </text>
        <text x="14" y="156" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          step {'{ worker }'} is choose self in ids {'{ worker(self) }'}
        </text>
      </svg>
    </figure>
  );
}

/* ==========================================================================
   Stopped states under constraint / action constraint (docs/reference/semantics.md)
   ========================================================================== */
export function ConstraintStoppedFigure() {
  return (
    <figure className="not-prose my-8">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 144"
        className="hidden w-full sm:block"
        role="img"
        aria-label="How a stopped state behaves under constraint or action constraint: Init and normal states are property-checked, counted, and expanded; when a state fails a constraint or is reached by a transition failing an action constraint, it is property-checked but not expanded, not reported as a deadlock, and excluded from the distinct-state count."
      >
        <defs>
          <StealthArrow id="tk-cs-arr" />
          <StealthArrow id="tk-cs-warn" color="var(--mark-ink)" />
        </defs>

        {/* Init -> Normal -> Stopped -> (not expanded) */}
        <line x1="52" y1="54" x2="184" y2="54" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#tk-cs-arr)" />
        <line
          x1="202"
          y1="54"
          x2="352"
          y2="54"
          stroke="var(--mark-ink)"
          strokeWidth="1.15"
          markerEnd="url(#tk-cs-warn)"
        />
        <line x1="372" y1="54" x2="504" y2="54" stroke="var(--rule-strong)" strokeWidth="1" strokeDasharray="3 3" />

        {/* Boundary line */}
        <line x1="418" y1="16" x2="418" y2="108" stroke="var(--violation)" strokeWidth="1.2" strokeDasharray="4 2.5" />
        <text x="428" y="28" fill="var(--violation)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          expansion stops here
        </text>

        {/* Nodes */}
        <circle cx="44" cy="54" r="6" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.3" />
        <text
          x="44"
          y="76"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="11"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          Init
        </text>

        <circle cx="194" cy="54" r="6" fill="var(--holds-soft)" stroke="var(--holds)" strokeWidth="1.3" />
        <text
          x="194"
          y="76"
          textAnchor="middle"
          fill="var(--holds)"
          fontSize="11"
          fontWeight="600"
          fontFamily="var(--font-serif)"
        >
          Normal state
        </text>
        <text x="194" y="92" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)">
          checked, counted, expanded
        </text>

        <circle cx="362" cy="54" r="6.5" fill="var(--surface)" stroke="var(--mark-ink)" strokeWidth="1.4" />
        <text
          x="362"
          y="76"
          textAnchor="middle"
          fill="var(--mark-ink)"
          fontSize="11"
          fontWeight="600"
          fontFamily="var(--font-serif)"
        >
          Stopped state
        </text>
        <text x="362" y="92" textAnchor="middle" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)">
          constraint false or bad step
        </text>

        <circle
          cx="514"
          cy="54"
          r="5.5"
          fill="none"
          stroke="var(--rule-strong)"
          strokeWidth="1"
          strokeDasharray="2 2"
        />
        <text
          x="514"
          y="76"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          not generated
        </text>

        {/* Edge label */}
        <text
          x="278"
          y="42"
          textAnchor="middle"
          fill="var(--mark-ink)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          step still taken
        </text>

        {/* Summary footer */}
        <text x="6" y="130" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
          Stopped state: invariants and reach still checked; not a deadlock; omitted from distinct-state count.
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 132"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Stopped state under constraint: checked for properties, not expanded, not a deadlock, omitted from state count."
      >
        <defs>
          <StealthArrow id="tk-cs-m-arr" />
          <StealthArrow id="tk-cs-m-warn" color="var(--mark-ink)" />
        </defs>
        <line x1="34" y1="36" x2="118" y2="36" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-cs-m-arr)" />
        <line
          x1="132"
          y1="36"
          x2="216"
          y2="36"
          stroke="var(--mark-ink)"
          strokeWidth="1.1"
          markerEnd="url(#tk-cs-m-warn)"
        />
        <line x1="252" y1="14" x2="252" y2="62" stroke="var(--violation)" strokeWidth="1.15" strokeDasharray="3 2" />
        <text
          x="174"
          y="28"
          textAnchor="middle"
          fill="var(--mark-ink)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          step still taken
        </text>
        <circle cx="28" cy="36" r="5" fill="var(--paper)" stroke="var(--ink)" strokeWidth="1.2" />
        <text x="28" y="56" textAnchor="middle" fill="var(--ink)" fontSize="10" fontFamily="var(--font-serif)">
          Init
        </text>
        <circle cx="126" cy="36" r="5" fill="var(--holds-soft)" stroke="var(--holds)" strokeWidth="1.2" />
        <text x="126" y="56" textAnchor="middle" fill="var(--holds)" fontSize="10" fontFamily="var(--font-serif)">
          normal
        </text>
        <circle cx="224" cy="36" r="5.5" fill="var(--surface)" stroke="var(--mark-ink)" strokeWidth="1.3" />
        <text x="224" y="56" textAnchor="middle" fill="var(--mark-ink)" fontSize="10" fontFamily="var(--font-serif)">
          stopped
        </text>
        <text x="262" y="40" fill="var(--violation)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          no further steps
        </text>
        <text x="6" y="88" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
          Checked against invariants and reach.
        </text>
        <text x="6" y="108" fill="var(--muted)" fontSize="10.5" fontFamily="var(--font-serif)">
          Not a deadlock; excluded from distinct-state count.
        </text>
      </svg>
    </figure>
  );
}

/* ==========================================================================
   View merging & "kept by view" lasso jump (docs/reference/semantics.md)
   ========================================================================== */
export function ViewSafetyFigure() {
  return (
    <figure className="not-prose my-8">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 148"
        className="hidden w-full sm:block"
        role="img"
        aria-label="How view merging creates a kept by view step: starting at (a=0, b=0, h=0), action flip reaches (a=0, b=0, h=1); because both share view value (a=0, b=0), the search kept the first state and the replayed lasso shows a kept by view v jump back to step 0."
      >
        <defs>
          <StealthArrow id="tk-vs-arr" />
          <StealthArrow id="tk-vs-warn" color="var(--mark-ink)" />
        </defs>

        {/* Kept state box */}
        <rect x="24" y="46" width="174" height="44" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.2" />
        <text
          x="111"
          y="64"
          textAnchor="middle"
          fill="var(--ink)"
          fontSize="11"
          fontWeight="600"
          fontFamily="var(--font-mono)"
        >
          0: (a=0, b=0, h=0)
        </text>
        <text
          x="111"
          y="81"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          kept for view (0, 0)
        </text>

        {/* Action flip arrow */}
        <line x1="198" y1="68" x2="318" y2="68" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#tk-vs-arr)" />
        <text x="258" y="59" textAnchor="middle" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          1 flip
        </text>

        {/* Reached state box */}
        <rect
          x="322"
          y="46"
          width="174"
          height="44"
          fill="none"
          stroke="var(--mark-ink)"
          strokeWidth="1.1"
          strokeDasharray="3 2.5"
        />
        <text x="409" y="64" textAnchor="middle" fill="var(--mark-ink)" fontSize="11" fontFamily="var(--font-mono)">
          1: (a=0, b=0, h=1)
        </text>
        <text
          x="409"
          y="81"
          textAnchor="middle"
          fill="var(--muted)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          same view (0, 0)
        </text>

        {/* Return arc: kept by view v */}
        <path
          d="M 409 46 C 409 22, 111 22, 111 44"
          fill="none"
          stroke="var(--mark-ink)"
          strokeWidth="1.2"
          strokeDasharray="4 2.5"
          markerEnd="url(#tk-vs-warn)"
        />
        <text x="260" y="16" textAnchor="middle" fill="var(--mark-ink)" fontSize="10.5" fontFamily="var(--font-mono)">
          2 kept by view v (h: 1 → 0)
        </text>

        {/* Right callout */}
        <text x="520" y="60" fill="var(--ink)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-serif)">
          Safe view?
        </text>
        <text x="520" y="76" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)">
          Yes when h never affects
        </text>
        <text x="520" y="90" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)">
          a guard, a write or a property.
        </text>

        <text x="24" y="128" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
          Loop closes on the view value rather than a concrete state, so Talia marks the jump explicitly in the trace.
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 132"
        className="block w-full sm:hidden"
        role="img"
        aria-label="How kept by view v closes a loop: step 1 flip goes from (a=0, b=0, h=0) to (a=0, b=0, h=1); both have view value (0, 0), so step 2 kept by view v jumps back to the kept state. A view is safe when h never affects a guard, a write or a property."
      >
        <defs>
          <StealthArrow id="tk-vs-m-arr" />
          <StealthArrow id="tk-vs-m-warn" color="var(--mark-ink)" />
        </defs>
        <rect x="6" y="42" width="128" height="38" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.1" />
        <text x="70" y="65" textAnchor="middle" fill="var(--ink)" fontSize="10" fontFamily="var(--font-mono)">
          0: (0, 0, h=0)
        </text>
        <line x1="134" y1="61" x2="202" y2="61" stroke="var(--ink-2)" strokeWidth="1" markerEnd="url(#tk-vs-m-arr)" />
        <text x="168" y="54" textAnchor="middle" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          1 flip
        </text>
        <rect
          x="206"
          y="42"
          width="128"
          height="38"
          fill="none"
          stroke="var(--mark-ink)"
          strokeWidth="1.05"
          strokeDasharray="3 2.5"
        />
        <text x="270" y="65" textAnchor="middle" fill="var(--mark-ink)" fontSize="10" fontFamily="var(--font-mono)">
          1: (0, 0, h=1)
        </text>
        <path
          d="M 270 42 C 270 24, 70 24, 70 40"
          fill="none"
          stroke="var(--mark-ink)"
          strokeWidth="1.15"
          strokeDasharray="3.5 2.5"
          markerEnd="url(#tk-vs-m-warn)"
        />
        <text x="170" y="18" textAnchor="middle" fill="var(--mark-ink)" fontSize="10" fontFamily="var(--font-mono)">
          2 kept by view v (h: 1 → 0)
        </text>
        <text x="6" y="106" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)">
          Both states share view (0, 0); loop closes on view value.
        </text>
        <text x="6" y="124" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)">
          Safe when h never affects a guard, a write or a property.
        </text>
      </svg>
    </figure>
  );
}

/* ==========================================================================
   Assertions inside a mapped module ("fits a call") — language.md
   ========================================================================== */
export function MappedAssertFigure() {
  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 162"
        className="hidden w-full sm:block"
        role="img"
        aria-label="How Talia checks assertions inside a mapped module: a concrete step x from 0 to 1 is matched against the calls of the mapped module's step block; go(1) fits with assertion not_two holding, while go(2) fits with k equal to 2 and triggers the assertion counterexample."
      >
        <defs>
          <StealthArrow id="tk-map-arr" />
          <StealthArrow id="tk-map-ok" color="var(--holds)" />
          <StealthArrow id="tk-map-bad" color="var(--violation)" />
        </defs>

        {/* Top lane: concrete model step */}
        <text x="6" y="20" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          concrete model step
        </text>
        <rect x="6" y="30" width="96" height="32" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.15" />
        <text x="54" y="50" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
          x = 0
        </text>
        <line x1="102" y1="46" x2="178" y2="46" stroke="var(--ink-2)" strokeWidth="1.1" markerEnd="url(#tk-map-arr)" />
        <text x="140" y="39" textAnchor="middle" fill="var(--ink-2)" fontSize="10" fontFamily="var(--font-mono)">
          step
        </text>
        <rect x="182" y="30" width="96" height="32" fill="var(--surface)" stroke="var(--ink)" strokeWidth="1.15" />
        <text x="230" y="50" textAnchor="middle" fill="var(--ink)" fontSize="11" fontFamily="var(--font-mono)">
          x′ = 1
        </text>

        {/* Mapping projection down to abstract calls */}
        <path
          d="M 278 46 C 320 46, 326 30, 366 30"
          fill="none"
          stroke="var(--holds)"
          strokeWidth="1.1"
          markerEnd="url(#tk-map-ok)"
        />
        <text
          x="322"
          y="22"
          textAnchor="middle"
          fill="var(--holds)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          fits call?
        </text>
        <path
          d="M 278 50 C 320 50, 326 92, 366 92"
          fill="none"
          stroke="var(--violation)"
          strokeWidth="1.15"
          markerEnd="url(#tk-map-bad)"
        />

        {/* Right: abstract module calls */}
        <text x="376" y="18" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          module calls that fit (n = 0 → n′ = 1)
        </text>

        <text x="376" y="34" fill="var(--holds)" fontSize="11" fontWeight="600" fontFamily="var(--font-mono)">
          go(1)
        </text>
        <text x="424" y="34" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          k = 1 → assert k != 2
        </text>
        <text x="598" y="34" fill="var(--holds)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-serif)">
          holds
        </text>

        <text x="376" y="96" fill="var(--violation)" fontSize="11" fontWeight="600" fontFamily="var(--font-mono)">
          go(2)
        </text>
        <text x="424" y="96" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-mono)">
          k = 2 → assert k != 2
        </text>
        <text x="598" y="96" fill="var(--violation)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-serif)">
          fails
        </text>

        <text x="6" y="136" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
          The module&apos;s actions do not run; Talia checks each call of the module&apos;s step block that the step
          fits.
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 144"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Concrete step x=0 to x'=1 matched against mapped module calls go(1) (holds) and go(2) (fails assert k != 2)."
      >
        <text x="6" y="16" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          concrete step
        </text>
        <text x="6" y="38" fill="var(--ink)" fontSize="11" fontWeight="600" fontFamily="var(--font-mono)">
          x = 0 ──step──▶ x′ = 1
        </text>
        <text x="6" y="72" fill="var(--muted)" fontSize="10" fontFamily="var(--font-serif)" fontStyle="italic">
          module calls that fit (n = 0 → n′ = 1)
        </text>
        <text x="12" y="96" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-mono)">
          ✓ go(1): k != 2 holds
        </text>
        <text x="12" y="118" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-mono)">
          ✗ go(2): k != 2 fails → counterexample
        </text>
      </svg>
    </figure>
  );
}

/* ==========================================================================
   Refinement step-by-step timeline (refines) — modules-and-refinement.md
   Derived from one recorded dataset (`lib/docs-models/refinement/recorded.json`),
   shared by desktop and phone views so they cannot drift from each other or `talia`.
   ========================================================================== */
type TimelineStep = {
  index: number;
  header: string;
  phoneStep: string;
  action: string | null;
  holder: string;
  ttl: number;
  owner: string;
  lockAction: string | null;
  internal: boolean;
  phoneNote: string;
};

type TimelineBug = {
  fromStepIndex: number;
  fromTtl: number;
  action: string;
  holder: string;
  ttl: number;
  owner: string;
};

function formatRecordedOption(value: unknown): string {
  if (value && typeof value === 'object' && 'record' in value) {
    const rec = value as { record: string; fields?: Record<string, unknown> };
    if (rec.record === 'None') return 'None';
    if (rec.record === 'Some' && rec.fields && 'value' in rec.fields) return `Some(${String(rec.fields.value)})`;
  }
  throw new Error(`Unexpected Option(Int) value in refinement/recorded.json: ${JSON.stringify(value)}`);
}

function shortCall(call: string): string {
  const dot = call.lastIndexOf('.');
  return dot >= 0 ? call.slice(dot + 1) : call;
}

function buildRefinementTimeline(): { steps: TimelineStep[]; bug: TimelineBug } {
  const owners = refinementRecorded.refinement_owners as Record<string, string>;
  const bugJob = refinementRecorded.lease_lock_bug.jobs.find((j) => j.property === 'spec_lock.main');
  const traceSteps = bugJob?.trace?.steps;
  if (
    !bugJob ||
    bugJob.actual !== 'Counterexample' ||
    bugJob.matched !== false ||
    !traceSteps ||
    traceSteps.length !== 4
  ) {
    throw new Error('refinement/recorded.json is missing the expected 4-step lease_lock_bug counterexample trace');
  }

  let holder = 'None';
  let ttl = 0;
  const traceStates = traceSteps.map((step) => {
    for (const ch of step.changes) {
      if (ch.path === 'holder') holder = formatRecordedOption(ch.after);
      if (ch.path === 'ttl') ttl = Number(ch.after);
    }
    const owner = formatRecordedOption(step.mapped?.spec_lock?.owner);
    return {
      index: step.index,
      call: shortCall(step.action.call),
      holder,
      ttl,
      owner,
    };
  });

  // Steps 0..2 are the shared prefix; step 3 of the bug trace is the failing branch.
  const prefix = traceStates.slice(0, 3);
  const bugStep = traceStates[3];
  const branchFrom = prefix[2];

  // Good step 3: verify a `tick` edge from branchFrom (holder, ttl=1) -> (holder, ttl=0) in lease_lock.graph,
  // and verify `release` from owner -> None in lock.graph.
  const leaseGraph = refinementRecorded.lease_lock.graph;
  const lockGraph = refinementRecorded.lock.graph;
  const holderVar = leaseGraph.variables.indexOf('holder');
  const ttlVar = leaseGraph.variables.indexOf('ttl');
  const decodeLeaseState = (row: (number | null)[]) => {
    let h = '';
    let t = -1;
    for (let i = 0; i < leaseGraph.paths.length; i++) {
      if (row[i] === null) continue;
      const p = leaseGraph.paths[i];
      const val = leaseGraph.values[i][row[i] as number];
      if (p.variable === holderVar) {
        if (p.steps.length === 0) h = formatRecordedOption(val);
        else if ('record' in p.steps[0] && p.steps[0].record === 'Some') h = `Some(${String(val)})`;
      } else if (p.variable === ttlVar && p.steps.length === 0) {
        t = Number(val);
      }
    }
    return { holder: h, ttl: t };
  };
  const decodedLease = leaseGraph.states.map(decodeLeaseState);
  const fromLeaseId = decodedLease.findIndex((s) => s.holder === branchFrom.holder && s.ttl === branchFrom.ttl);
  let goodNext: { holder: string; ttl: number } | null = null;
  for (let i = 0; i + 2 < leaseGraph.edges.length; i += 3) {
    if (leaseGraph.edges[i] !== fromLeaseId) continue;
    const act = shortCall(leaseGraph.actions[leaseGraph.edges[i + 2]].action);
    const target = decodedLease[leaseGraph.edges[i + 1]];
    if (act === 'tick' && target.ttl === 0) {
      goodNext = target;
      break;
    }
  }
  if (!goodNext) {
    throw new Error('refinement/recorded.json lease_lock.graph has no expiring tick step from step 2');
  }
  const goodNextOwner = owners[`${goodNext.holder}|${goodNext.ttl}`];
  if (!goodNextOwner) {
    throw new Error(`refinement/recorded.json has no recorded owner for ${goodNext.holder}|${goodNext.ttl}`);
  }

  // Confirm lock.tal has acquire (None -> owner) and release (owner -> None).
  const lockOwnerVar = lockGraph.variables.indexOf('owner');
  const lockOwners = lockGraph.states.map((row) => {
    for (let i = 0; i < lockGraph.paths.length; i++) {
      if (lockGraph.paths[i].variable !== lockOwnerVar || row[i] === null) continue;
      const p = lockGraph.paths[i];
      const val = lockGraph.values[i][row[i] as number];
      if (p.steps.length === 0) return formatRecordedOption(val);
      if ('record' in p.steps[0] && p.steps[0].record === 'Some') return `Some(${String(val)})`;
    }
    throw new Error('Could not decode lock owner in refinement/recorded.json');
  });
  const lockEdgeAction = (fromOwner: string, toOwner: string): string => {
    for (let i = 0; i + 2 < lockGraph.edges.length; i += 3) {
      if (lockOwners[lockGraph.edges[i]] === fromOwner && lockOwners[lockGraph.edges[i + 1]] === toOwner) {
        return shortCall(lockGraph.actions[lockGraph.edges[i + 2]].action);
      }
    }
    throw new Error(`refinement/recorded.json lock.graph has no edge ${fromOwner} -> ${toOwner}`);
  };

  const clientArg = (owner: string): string => {
    const m = /^Some\((.+)\)$/.exec(owner);
    return m ? `(${m[1]})` : '';
  };

  const rawGood = [
    ...prefix,
    { index: 3, call: 'tick', holder: goodNext.holder, ttl: goodNext.ttl, owner: goodNextOwner },
  ];

  const steps: TimelineStep[] = rawGood.map((st, idx) => {
    if (idx === 0) {
      return {
        index: st.index,
        header: '0 init',
        phoneStep: '0 init',
        action: null,
        holder: st.holder,
        ttl: st.ttl,
        owner: st.owner,
        lockAction: null,
        internal: false,
        phoneNote: '✓ start',
      };
    }
    const prev = rawGood[idx - 1];
    const internal = prev.owner === st.owner;
    const lockAction = internal
      ? null
      : `${lockEdgeAction(prev.owner, st.owner)}${clientArg(st.owner === 'None' ? prev.owner : st.owner)}`;
    return {
      index: st.index,
      header: `step ${st.index}`,
      phoneStep: `${st.index} ${st.call}`,
      action: st.call,
      holder: st.holder,
      ttl: st.ttl,
      owner: st.owner,
      lockAction,
      internal,
      phoneNote: internal ? '✓ internal' : `✓ ${lockAction}`,
    };
  });

  return {
    steps,
    bug: {
      fromStepIndex: branchFrom.index,
      fromTtl: branchFrom.ttl,
      action: bugStep.call,
      holder: bugStep.holder,
      ttl: bugStep.ttl,
      owner: bugStep.owner,
    },
  };
}

const REFINEMENT_TIMELINE = buildRefinementTimeline();

export function RefinementTimelineFigure() {
  const { steps, bug } = REFINEMENT_TIMELINE;
  const stepX = (i: number) => 128 + i * 162;
  const phoneY = (i: number) => 28 + i * 52;
  const branchX = stepX(bug.fromStepIndex);
  const lastX = stepX(steps.length - 1);
  const bugRowY = phoneY(steps.length) + 10;

  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 220"
        className="hidden w-full sm:block"
        role="img"
        aria-label={`Step-by-step refinement timeline: top track steps lease_lock.tal through ${steps
          .map((s) => `${s.action ?? 'init'} (${s.holder}, ttl=${s.ttl})`)
          .join(', ')}. At each step, maps reads owner on the bottom track for lock.tal: ${steps
          .slice(1)
          .map((s, i) =>
            s.internal
              ? `${steps[i].owner} to ${s.owner} is an allowed internal step`
              : `${steps[i].owner} to ${s.owner} matches ${s.lockAction}`,
          )
          .join(
            ', ',
          )}. A red branch from step ${bug.fromStepIndex} shows a buggy ${bug.action} jumping owner from ${steps[bug.fromStepIndex].owner} to ${bug.owner}, which fails refines.`}
      >
        <defs>
          <StealthArrow id="tk-rt-arr" />
          <StealthArrow id="tk-rt-map" color="var(--code-type)" />
          <StealthArrow id="tk-rt-ok" color="var(--holds)" />
          <StealthArrow id="tk-rt-bad" color="var(--violation)" />
        </defs>

        {/* Row labels */}
        <text x="6" y="42" fill="var(--ink)" fontSize="11" fontWeight="600" fontFamily="var(--font-serif)">
          lease_lock
        </text>
        <text x="6" y="56" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          holder, ttl
        </text>

        <text x="6" y="132" fill="var(--holds)" fontSize="11" fontWeight="600" fontFamily="var(--font-serif)">
          lock sees
        </text>
        <text x="6" y="146" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
          owner
        </text>

        {/* Step numbers, boxes, vertical maps arrows, and transitions — all from REFINEMENT_TIMELINE.steps */}
        {steps.map((s, i) => {
          const cx = stepX(i);
          const prevX = i > 0 ? stepX(i - 1) : 0;
          const x1 = prevX + 40;
          const x2 = cx - 44;
          const midX = (x1 + x2) / 2;
          return (
            <g key={s.index}>
              <text x={cx} y="14" textAnchor="middle" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
                {s.header}
              </text>

              {/* Top track box (lease_lock.tal) */}
              <rect
                x={cx - 40}
                y="22"
                width="80"
                height="38"
                fill="var(--surface)"
                stroke="var(--ink)"
                strokeWidth="1.15"
              />
              <text x={cx} y="38" textAnchor="middle" fill="var(--ink)" fontSize="10" fontFamily="var(--font-mono)">
                {s.holder}
              </text>
              <text x={cx} y="52" textAnchor="middle" fill="var(--ink-2)" fontSize="9.5" fontFamily="var(--font-mono)">
                {`ttl = ${s.ttl}`}
              </text>

              {/* Vertical maps arrow */}
              <line
                x1={cx}
                y1="60"
                x2={cx}
                y2="112"
                stroke="var(--code-type)"
                strokeWidth="1.05"
                strokeDasharray="3 2.5"
                markerEnd="url(#tk-rt-map)"
              />

              {/* Bottom track box (lock.tal sees owner) */}
              <rect x={cx - 40} y="116" width="80" height="30" fill="none" stroke="var(--holds)" strokeWidth="1.15" />
              <text
                x={cx}
                y="135"
                textAnchor="middle"
                fill="var(--holds)"
                fontSize="10.5"
                fontFamily="var(--font-mono)"
              >
                {s.owner}
              </text>

              {/* Incoming arrows from step i - 1 */}
              {i > 0 && (
                <>
                  <line
                    x1={x1}
                    y1="41"
                    x2={x2}
                    y2="41"
                    stroke="var(--ink)"
                    strokeWidth="1.15"
                    markerEnd="url(#tk-rt-arr)"
                  />
                  <text
                    x={midX}
                    y="33"
                    textAnchor="middle"
                    fill="var(--ink-2)"
                    fontSize="9.5"
                    fontFamily="var(--font-mono)"
                  >
                    {s.action}
                  </text>

                  <line
                    x1={x1}
                    y1="131"
                    x2={x2}
                    y2="131"
                    stroke="var(--holds)"
                    strokeWidth={s.internal ? 1.1 : 1.15}
                    strokeDasharray={s.internal ? '3 2.5' : undefined}
                    markerEnd="url(#tk-rt-ok)"
                  />
                  <text
                    x={midX}
                    y="123"
                    textAnchor="middle"
                    fill={s.internal ? 'var(--muted)' : 'var(--holds)'}
                    fontSize="9.5"
                    fontFamily={s.internal ? 'var(--font-serif)' : 'var(--font-mono)'}
                    fontStyle={s.internal ? 'italic' : undefined}
                  >
                    {s.internal ? 'unchanged' : s.lockAction}
                  </text>
                  <text
                    x={midX}
                    y="146"
                    textAnchor="middle"
                    fill={s.internal ? 'var(--holds)' : 'var(--muted)'}
                    fontSize="9.5"
                    fontFamily="var(--font-serif)"
                    fontStyle="italic"
                  >
                    {s.internal ? '✓ internal' : '✓ allowed'}
                  </text>
                </>
              )}
            </g>
          );
        })}

        <text x="136" y="90" fill="var(--code-type)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          maps
        </text>

        {/* Bug branch from REFINEMENT_TIMELINE.bug */}
        <path
          d={`M ${branchX} 146 L ${branchX} 191 L ${lastX - 44} 191`}
          fill="none"
          stroke="var(--violation)"
          strokeWidth="1.2"
          markerEnd="url(#tk-rt-bad)"
        />
        <text
          x={branchX - 12}
          y="194"
          textAnchor="end"
          fill="var(--violation)"
          fontSize="9.5"
          fontFamily="var(--font-mono)"
        >
          {`bug: ${bug.action} at ttl=${bug.fromTtl}`}
        </text>
        <text
          x={(branchX + lastX - 44) / 2}
          y="183"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="9.5"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          ✗ fails refines
        </text>
        <rect
          x={lastX - 40}
          y="176"
          width="80"
          height="30"
          fill="var(--violation-soft)"
          stroke="var(--violation)"
          strokeWidth="1.2"
        />
        <text
          x={lastX}
          y="195"
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10.5"
          fontFamily="var(--font-mono)"
        >
          {bug.owner}
        </text>
      </svg>

      {/* Phone — renders the exact same REFINEMENT_TIMELINE data */}
      <svg
        viewBox="0 0 340 286"
        className="block w-full sm:hidden"
        role="img"
        aria-label={`Vertical step-by-step refinement timeline: ${steps
          .map((s) => `${s.action ?? 'init'} maps ${s.holder}, ttl=${s.ttl} to ${s.owner} (${s.phoneNote})`)
          .join('; ')}; a buggy ${bug.action} at ttl=${bug.fromTtl} jumps owner to ${bug.owner} and fails refines.`}
      >
        <defs>
          <StealthArrow id="tk-rt-m-map" color="var(--code-type)" />
          <StealthArrow id="tk-rt-m-bad" color="var(--violation)" />
        </defs>

        <text x="10" y="16" fill="var(--ink)" fontSize="11" fontWeight="600" fontFamily="var(--font-serif)">
          lease_lock.tal
        </text>
        <text x="196" y="16" fill="var(--holds)" fontSize="11" fontWeight="600" fontFamily="var(--font-serif)">
          lock.tal sees (owner)
        </text>

        {steps.map((s, i) => {
          const y = phoneY(i);
          return (
            <g key={s.index}>
              <text x="10" y={y + 9} fill="var(--muted)" fontSize="10" fontFamily="var(--font-mono)">
                {s.phoneStep}
              </text>
              <rect
                x="10"
                y={y + 14}
                width="136"
                height="26"
                fill="var(--surface)"
                stroke="var(--ink)"
                strokeWidth="1.1"
              />
              <text x="78" y={y + 31} textAnchor="middle" fill="var(--ink)" fontSize="10" fontFamily="var(--font-mono)">
                {`${s.holder}, ttl=${s.ttl}`}
              </text>
              <line
                x1="146"
                y1={y + 27}
                x2="190"
                y2={y + 27}
                stroke="var(--code-type)"
                strokeWidth="1.05"
                strokeDasharray="3 2"
                markerEnd="url(#tk-rt-m-map)"
              />
              <rect x="196" y={y + 14} width="134" height="26" fill="none" stroke="var(--holds)" strokeWidth="1.1" />
              <text
                x="234"
                y={y + 31}
                textAnchor="middle"
                fill="var(--holds)"
                fontSize="10"
                fontFamily="var(--font-mono)"
              >
                {s.owner}
              </text>
              <text
                x="324"
                y={y + 31}
                textAnchor="end"
                fill="var(--muted)"
                fontSize="10"
                fontFamily="var(--font-serif)"
                fontStyle="italic"
              >
                {s.phoneNote}
              </text>
            </g>
          );
        })}

        {/* Bug row */}
        <text x="10" y={bugRowY} fill="var(--violation)" fontSize="10" fontFamily="var(--font-mono)">
          {`bug from step ${bug.fromStepIndex}: ${bug.action}`}
        </text>
        <rect
          x="10"
          y={bugRowY + 6}
          width="136"
          height="26"
          fill="var(--violation-soft)"
          stroke="var(--violation)"
          strokeWidth="1.15"
        />
        <text
          x="78"
          y={bugRowY + 23}
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10"
          fontFamily="var(--font-mono)"
        >
          {`${bug.holder}, ttl=${bug.ttl}`}
        </text>
        <line
          x1="146"
          y1={bugRowY + 19}
          x2="190"
          y2={bugRowY + 19}
          stroke="var(--violation)"
          strokeWidth="1.1"
          markerEnd="url(#tk-rt-m-bad)"
        />
        <rect
          x="196"
          y={bugRowY + 6}
          width="134"
          height="26"
          fill="var(--violation-soft)"
          stroke="var(--violation)"
          strokeWidth="1.15"
        />
        <text
          x="234"
          y={bugRowY + 23}
          textAnchor="middle"
          fill="var(--violation)"
          fontSize="10"
          fontFamily="var(--font-mono)"
        >
          {bug.owner}
        </text>
        <text
          x="324"
          y={bugRowY + 23}
          textAnchor="end"
          fill="var(--violation)"
          fontSize="10"
          fontFamily="var(--font-serif)"
          fontStyle="italic"
        >
          ✗ fails
        </text>
      </svg>

      <figcaption className="mt-3 font-serif text-[14px] leading-relaxed text-(--ink-2)">
        <span className="font-medium text-(--ink)">Figure 3.</span> Watching{' '}
        <code className="t-mono text-[0.9em]">lease_lock.tal</code> step alongside{' '}
        <code className="t-mono text-[0.9em]">lock.tal</code>: at every step,{' '}
        <code className="t-mono text-[0.9em]">maps</code> computes <code className="t-mono text-[0.9em]">owner</code>,
        which must stay unchanged or take a step <code className="t-mono text-[0.9em]">lock.tal</code> allows.
      </figcaption>
    </figure>
  );
}

/* ==========================================================================
   Recursion rules — rejected vs. accepted forms (docs/reference/language.md)
   ========================================================================== */
export function RecursionRulesFigure() {
  return (
    <figure className="not-prose my-7">
      {/* Desktop */}
      <svg
        viewBox="0 0 680 170"
        className="hidden w-full sm:block"
        role="img"
        aria-label="Which forms of recursion Talia accepts: mutual recursion and unrecognized shrinks without decreases are rejected at compile time; direct self-recursion using p - k, list.rest(p), or p - {x} is accepted automatically; any other direct self-recursion requires a decreases integer measure that stays nonnegative and strictly shrinks at runtime."
      >
        {/* Column 1: Rejected */}
        <text x="6" y="18" fill="var(--violation)" fontSize="11" fontWeight="600" fontFamily="var(--font-serif)">
          Rejected at compile time
        </text>
        <text x="6" y="44" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-mono)">
          ✗ fn a() ↔ fn b()
        </text>
        <text x="18" y="60" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          mutual recursion (never allowed)
        </text>
        <text x="6" y="88" fill="var(--violation)" fontSize="10.5" fontFamily="var(--font-mono)">
          {'✗ fn halvings(n) { .. n // 2 }'}
        </text>
        <text x="18" y="104" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          missing decreases on header
        </text>

        {/* Column 2: Accepted automatically */}
        <text x="234" y="18" fill="var(--holds)" fontSize="11" fontWeight="600" fontFamily="var(--font-serif)">
          Accepted automatically
        </text>
        <text x="234" y="44" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-mono)">
          ✓ down(n - 1)
        </text>
        <text x="246" y="60" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)" fontStyle="italic">
          p - k (literal k &gt; 0, stays ≥ 0)
        </text>
        <text x="234" y="82" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-mono)">
          ✓ count(list.rest(xs))
        </text>
        <text x="234" y="104" fill="var(--holds)" fontSize="10.5" fontFamily="var(--font-mono)">
          ✓ drain(s - {'{x}'})
        </text>

        {/* Column 3: Accepted with decreases */}
        <text x="444" y="18" fill="var(--code-type)" fontSize="11" fontWeight="600" fontFamily="var(--font-serif)">
          Accepted with decreases
        </text>
        <text x="444" y="44" fill="var(--code-type)" fontSize="10.5" fontFamily="var(--font-mono)">
          ✓ fn halvings(n) decreases n
        </text>
        <text x="456" y="60" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
          {'{ ... halvings(n // 2) }'}
        </text>
        <text x="444" y="88" fill="var(--code-type)" fontSize="10.5" fontFamily="var(--font-mono)">
          ✓ fn close(cur, u)
        </text>
        <text x="456" y="104" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-mono)">
          decreases set.size(u - cur)
        </text>

        {/* Footer rule */}
        <text x="6" y="156" fill="var(--ink-2)" fontSize="10.5" fontFamily="var(--font-serif)">
          Runtime checks (not static proofs): depth cap 2,048 on native; Z3 and Apalache must derive a finite unroll
          bound from the model.
        </text>
      </svg>

      {/* Phone */}
      <svg
        viewBox="0 0 340 204"
        className="block w-full sm:hidden"
        role="img"
        aria-label="Rejected: mutual recursion and unrecognized shrinks without decreases. Accepted automatically: p - k, list.rest(p), p - {x}. Accepted with decreases: any nonnegative shrinking Int measure."
      >
        <text x="6" y="16" fill="var(--violation)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-serif)">
          Rejected at compile time
        </text>
        <text x="12" y="36" fill="var(--violation)" fontSize="10" fontFamily="var(--font-mono)">
          ✗ fn a() ↔ fn b() (mutual recursion)
        </text>
        <text x="12" y="54" fill="var(--violation)" fontSize="10" fontFamily="var(--font-mono)">
          {'✗ fn halvings(n) { .. n // 2 } (no decreases)'}
        </text>

        <text x="6" y="88" fill="var(--holds)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-serif)">
          Accepted automatically (no decreases)
        </text>
        <text x="12" y="108" fill="var(--holds)" fontSize="10" fontFamily="var(--font-mono)">
          ✓ p - k list.rest(p) p - {'{x}'}
        </text>

        <text x="6" y="142" fill="var(--code-type)" fontSize="10.5" fontWeight="600" fontFamily="var(--font-serif)">
          Accepted with decreases &lt;Int&gt;
        </text>
        <text x="12" y="162" fill="var(--code-type)" fontSize="10" fontFamily="var(--font-mono)">
          {'✓ fn halvings(n) decreases n { .. n // 2 }'}
        </text>
        <text x="6" y="182" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)">
          Checked at runtime; native depth cap 2,048.
        </text>
        <text x="6" y="196" fill="var(--muted)" fontSize="9.5" fontFamily="var(--font-serif)">
          Z3 and Apalache need a bound.
        </text>
      </svg>
    </figure>
  );
}
