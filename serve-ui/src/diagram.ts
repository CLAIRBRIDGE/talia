import type { CardItem, DiagramEdge, Machine, MachineKind, Model, Value } from './types';

/* Which arrows of a machine the page draws. The layout is in layout.ts. */

/** At most this many fallback (`tags` or `bool`) machines auto-open on the canvas; any beyond it sit in Add view. */
export const MAX_AUTO_FALLBACK_MACHINES = 4;

export function machineKind(diagram: Pick<Machine, 'kind'>): MachineKind {
  return diagram.kind ?? 'enum';
}

export function isFallbackMachine(diagram: Pick<Machine, 'kind'>): boolean {
  const kind = machineKind(diagram);
  return kind === 'tags' || kind === 'bool';
}

/** True for a fallback (`tags` or `bool`) machine that no action writes (every edge preserves the variable). */
export function isUnwrittenFallbackMachine(m: Machine): boolean {
  return isFallbackMachine(m) && m.edges.every((e) => e.preserves);
}

/** Fallback machines that no action writes. */
export function unwrittenFallbackMachines(machines: Machine[]): Machine[] {
  return machines.filter((m) => isUnwrittenFallbackMachine(m));
}

/** Trivial fallback (`tags` or `bool`) machines that ARE written, but only with computed values (no named target). */
export function computedOnlyFallbackMachines(machines: Machine[]): Machine[] {
  return machines.filter(
    (m) => Boolean(m.trivial) && isFallbackMachine(m) && m.edges.some((e) => !e.preserves),
  );
}

/** Strict mapping from a flattened runtime value to a known node name in a machine of `kind`, or `null` when unknown.
    Never returns a name outside `knownNodes`, so an unrecognized value shows no highlight instead of a wrong node.
    - `enum`: exact node name (`"Placed"`)
    - `tags`: leading constructor identifier, including module-qualified names (`"Some(value: 1)"` -> `"Some"`,
      `"mod.Held(by: 2)"` -> `"mod.Held"`, `"None"` -> `"None"`)
    - `bool`: Talia constructor case (`"true"` -> `"True"`, `"false"` -> `"False"`) */
export function machineNodeOf(
  value: string,
  kind: MachineKind = 'enum',
  knownNodes?: ReadonlySet<string>,
): string | null {
  let candidate: string | null = null;
  if (kind === 'bool') {
    if (value === 'true' || value === 'True') candidate = 'True';
    else if (value === 'false' || value === 'False') candidate = 'False';
  } else if (kind === 'tags') {
    const match = /^([A-Za-z_][A-Za-z0-9_.]*)(?:\(|$)/.exec(value);
    candidate = match ? (match[1] as string) : null;
  } else {
    candidate = value;
  }
  if (!candidate) return null;
  if (knownNodes && !knownNodes.has(candidate)) return null;
  return candidate;
}

/** Strict mapping from a structured checker `Value` to a known node name in a machine of `kind`, or `null` when unknown.
    Reads `value.record` directly for `{ record, fields }` values, booleans for `bool`, and strings for zero-arg
    constructors/enums, always validating against `knownNodes`. */
export function machineNodeFromValue(
  value: Value,
  kind: MachineKind = 'enum',
  knownNodes?: ReadonlySet<string>,
): string | null {
  let candidate: string | null = null;
  if (kind === 'bool') {
    if (typeof value === 'boolean') candidate = value ? 'True' : 'False';
    else if (value === 'true' || value === 'True') candidate = 'True';
    else if (value === 'false' || value === 'False') candidate = 'False';
  } else if (kind === 'tags') {
    if (typeof value === 'string') candidate = value;
    else if (value && typeof value === 'object' && 'record' in value) candidate = value.record;
  } else {
    if (typeof value === 'string') candidate = value;
    else if (value && typeof value === 'object' && 'record' in value) candidate = value.record;
  }
  if (!candidate) return null;
  if (knownNodes && !knownNodes.has(candidate)) return null;
  return candidate;
}

/** Non-trivial machines opened automatically on the canvas. Enum models show every non-trivial machine;
    models with fallback (`tags` / `bool`) machines exclude unwritten ones and open up to `MAX_AUTO_FALLBACK_MACHINES`
    (tags first, then bool). */
export function autoVisibleMachines(machines: Machine[]): Machine[] {
  const active = machines.filter((m) => !m.trivial && !isUnwrittenFallbackMachine(m));
  if (active.some((m) => !isFallbackMachine(m))) return active;
  return active.slice(0, MAX_AUTO_FALLBACK_MACHINES);
}

/** Non-trivial written fallback machines past the auto-open cap, available in Add view. */
export function overflowFallbackMachines(machines: Machine[]): Machine[] {
  const active = machines.filter((m) => !m.trivial && !isUnwrittenFallbackMachine(m));
  if (active.some((m) => !isFallbackMachine(m))) return [];
  return active.slice(MAX_AUTO_FALLBACK_MACHINES);
}

export function edgeTarget(edge: DiagramEdge): string {
  return edge.to.kind === 'state' ? (edge.to.name as string) : 'any';
}

/** True for a card that only picks arguments and runs other actions: no guard and no write of its own. */
function onlyRuns(items: CardItem[]): boolean {
  return items.every(
    (item) =>
      item.kind === 'takes' ||
      item.kind === 'runs' ||
      (item.kind === 'branch' && /^alternative \d+$/.test(item.label || '') && onlyRuns(item.items || [])),
  );
}

/** Two arrows make the same step when they join the same states by the same writes in the source. */
function stepKey(edge: DiagramEdge): string | null {
  if (!edge.delta_full?.length) return null;
  const writes = edge.delta_full.map(
    (write) => `${write.target}=${write.value?.span?.file}:${write.value?.span?.start}`,
  );
  return JSON.stringify([edge.from, edgeTarget(edge), edge.preserves, edge.condition?.source, writes]);
}

/** The arrows a machine draws. An action that only runs other actions adds no step, so its arrow goes and the arrow of
    the action it runs stands for it. */
export function keptEdges(model: Model | null | undefined, diagram: { edges: DiagramEdge[] }): DiagramEdge[] {
  const edges = diagram.edges.filter(
    (edge) => !(edge.preserves && (edge.from === 'any' || edge.to.kind !== 'state')),
  );
  const wrappers = new Set(
    model?.actions
      .filter((action) => action.card.length && onlyRuns(action.card))
      .map((action) => action.name),
  );
  const also = new Map<string, Set<string>>();
  const steps = new Set<string>();
  for (const edge of edges) {
    const key = stepKey(edge);
    if (key && !wrappers.has(edge.action)) steps.add(key);
  }
  for (const edge of edges) {
    const key = stepKey(edge);
    if (!key || !wrappers.has(edge.action) || !steps.has(key)) continue;
    also.set(key, (also.get(key) || new Set()).add(edge.action));
  }
  return edges.flatMap((edge) => {
    const key = stepKey(edge);
    if (!key || !steps.has(key)) return [edge];
    if (wrappers.has(edge.action)) return [];
    const names = also.get(key);
    return names ? [{ ...edge, also: [...names] }] : [edge];
  });
}

/** The name of one key of a map state: `rm_state[r1]` in machine `rm_state` is `r1`. A plain state has none. */
export const keyLabel = (key: string, diagram: string): string =>
  key.slice(diagram.length).replace(/^\[(.*)\]$/, '$1');

export function edgeRuns(edge: DiagramEdge, name: string | null | undefined): boolean {
  return edge.action === name || !!(name && edge.also?.includes(name));
}
