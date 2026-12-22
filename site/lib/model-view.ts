/* The model view: what the source declares, drawn without running a checker. The site keeps its own shape and adapts
   `talia view --json` (talia-view-v1, docs/reference/cli.md in the Talia repo) into it. The JSON is generated ahead
   of time today; the WASM build's view_json() will hand over the same object live. */

/* ---------- talia-view-v1, the fields the site reads ---------- */

type V1Span = { file: string; line: number; column: number; start: number; end: number };
type V1Expr = { source: string; span: V1Span };
type V1Target = { kind: 'state'; name: string } | { kind: 'any'; source: string | null };
type V1Edge = {
  action: string;
  from: string;
  to: V1Target;
  preserves: boolean;
  qualifier: string | null;
  condition: V1Expr | null;
  source: V1Span;
};
type V1Machine = {
  state: string;
  enum: string;
  map: boolean;
  domain: string | null;
  trivial: boolean;
  nodes: { name: string; kind: 'any' | 'variant'; initial: boolean }[];
  edges: V1Edge[];
};
export type ViewV1 = {
  format: 'talia-view-v1';
  machines: V1Machine[];
  actions: {
    name: string;
    env: boolean;
    reads: string[];
    writes: string[];
    source: V1Span;
    // What the action takes and requires, in order (talia-view-v1 `card`; the site reads only these kinds).
    card?: { kind: string; condition?: V1Expr | null; binder?: V1Expr | null; from?: V1Expr | null }[];
  }[];
  flow: {
    through: string;
    message: string;
    sent_by: string[];
    read_by: { kind: 'action' | 'property'; name: string; how: 'takes' | 'reads' }[];
  }[];
  properties: {
    kind: string;
    name: string;
    reads: string[];
    body?: { source: string } | null;
  }[];
};

/* ---------- The site's shape ---------- */

export type MachineNode = { name: string; initial: boolean; any: boolean };
/** Every action that moves between the same two nodes shares one arrow; an action appears once per arrow.
    `conditions` are the arrow's own `when` guards. `needs` is the action's whole condition on this arrow, one part per
    entry, all of them required; `guard` is the part the diagram shows under the name (see guards below). `effects`
    are the other variables the action writes, shown after its name as a statechart effect (`/ msgs`).
    `group`: the arrow starts on a frame around these states (lib/diagram-layout.ts), not on `from` alone. */
export type MachineEdge = {
  from: string;
  to: string;
  preserves: boolean;
  actions: {
    name: string;
    qualifier: string | null;
    conditions: string[];
    needs: string[];
    guard: string[];
    effects: string[];
  }[];
  group?: string[];
};
/** `each`: the key set of a map-valued variable, which is one machine for each key. */
export type Machine = {
  state: string;
  label: string;
  enum: string;
  each: string | null;
  nodes: MachineNode[];
  edges: MachineEdge[];
};
export type ActionCard = { name: string; env: boolean; reads: string[]; writes: string[]; line: number };
export type PropertyCard = { kind: string; name: string; reads: string[]; body?: string | null };
export type Flow = ViewV1['flow'];
export type ModelView = {
  file: string;
  source: string;
  machines: Machine[];
  actions: ActionCard[];
  flow: Flow;
  properties: PropertyCard[];
};

/* Guards: the diagram shows the conditions. Each action shows what it takes, then what it
   requires, then the arrow's `when`. A require that only tests this machine's start state (`pc[self] == Li0`) is left
   out, because the arrow already shows it. A dashed arrow (the action keeps the value) shows none: its actions leave
   this variable alone, and their guards are about other variables. Actions that run one another (Dijkstra's active,
   li4b, p) share one guard: it is shown once, after the last name on the arrow. */
function guards(
  m: V1Machine,
  edges: MachineEdge[],
  cards: Map<string, NonNullable<ViewV1['actions'][number]['card']>>,
) {
  const variable = m.state.replace(/[$^*+?.()|[\]{}\\]/g, '\\$&');
  const onlyState = new RegExp(`^${variable}(\\[[^\\]]*\\])?\\s*==\\s*\\w+$`);
  const testsState = (c: string) => c.split('||').every((p) => onlyState.test(p.trim()));
  for (const e of edges) {
    if (e.preserves) continue;
    const all = e.actions.map((a) => {
      const card = cards.get(a.name) ?? [];
      return [
        ...card.flatMap((it) =>
          it.kind === 'takes' && it.binder && it.from ? [`${it.binder.source} in ${it.from.source}`] : [],
        ),
        ...card.flatMap((it) =>
          it.kind === 'requires' && it.condition && !testsState(it.condition.source) ? [it.condition.source] : [],
        ),
        ...(a.conditions.length ? [a.conditions.join(' || ')] : []),
      ];
    });
    const same = all.every((g) => g.join('\n') === all[0].join('\n'));
    e.actions.forEach((a, i) => {
      a.needs = all[i];
      a.guard = same && i < all.length - 1 ? [] : all[i];
    });
  }
}

export function fromView(v: ViewV1, file: string, source: string): ModelView {
  const cards = new Map(v.actions.map((a) => [a.name, a.card ?? []]));
  // Effects: the view gives an action's writes for the whole action, not for each arrow. An action that can split
  // into branches (a `when` or `else` on one of its arrows, or more than one target in one machine) may write a
  // variable on one branch only, so its arrows show no effect.
  const branches = new Set<string>();
  for (const m of v.machines) {
    const targets = new Map<string, Set<string>>();
    for (const e of m.edges) {
      if (e.condition) branches.add(e.action);
      const to = e.to.kind === 'state' ? e.to.name : 'any';
      targets.set(e.action, (targets.get(e.action) ?? new Set()).add(to));
    }
    for (const [name, to] of targets) if (to.size > 1) branches.add(name);
  }
  const writes = new Map(v.actions.map((a) => [a.name, branches.has(a.name) ? [] : a.writes]));
  return {
    file,
    source,
    // Trivial machines (the variable only ever takes computed values) say nothing; the text view hides them too.
    machines: v.machines
      .filter((m) => !m.trivial)
      .map((m) => {
        const edges = new Map<string, MachineEdge>();
        for (const e of m.edges) {
          const to = e.to.kind === 'state' ? e.to.name : 'any';
          // A dashed `any` to `any` loop is not drawn, and must not make a solid one of another action dashed.
          if (e.preserves && e.from === 'any' && to === 'any') continue;
          const key = `${e.from}>${to}`;
          const edge = edges.get(key) ?? { from: e.from, to, preserves: e.preserves, actions: [] };
          let action = edge.actions.find((a) => a.name === e.action);
          if (!action) {
            const effects = (writes.get(e.action) ?? []).filter((w) => w !== m.state);
            action = { name: e.action, qualifier: e.qualifier, conditions: [], needs: [], guard: [], effects };
            edge.actions.push(action);
          }
          if (e.condition) action.conditions.push(e.condition.source);
          edges.set(key, edge);
        }
        guards(m, [...edges.values()], cards);
        return {
          state: m.state,
          label: m.domain ? `${m.state}[${m.domain}]` : m.state,
          enum: m.enum,
          each: m.map ? m.domain : null,
          nodes: [
            // The view lists the `any` box only when an arrow starts there. An arrow that ends there (the new value
            // is computed) needs the box too: without it the layout engine gets an arrow with no target.
            ...(m.nodes.every((n) => n.kind !== 'any') && [...edges.values()].some((e) => e.to === 'any')
              ? [{ name: 'any', initial: false, any: true }]
              : []),
            ...m.nodes.map((n) => ({ name: n.name, initial: n.initial, any: n.kind === 'any' })),
          ],
          edges: [...edges.values()],
        };
      }),
    actions: v.actions.map((a) => ({
      name: a.name,
      env: a.env,
      reads: a.reads,
      writes: a.writes,
      line: a.source.line,
    })),
    flow: v.flow,
    properties: v.properties.map((p) => ({
      kind: p.kind,
      name: p.name,
      reads: p.reads,
      body: p.body?.source ?? null,
    })),
  };
}
