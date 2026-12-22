// What the stand-in sends for a step, in the shape and with the values of the real server, from a recorded graph.

import type { Argument, Change, Value } from './src/types';
import { changesKey, keyText } from './src/walk';

type Held = Record<string, unknown>;

const equal = (a: unknown, b: unknown) => JSON.stringify(a) === JSON.stringify(b);

const entriesOf = (value: Value) =>
  value !== null && typeof value === 'object' && 'map' in value ? value.map : undefined;

/** The changes between two values, named as the checker names them. A map that keeps all its keys opens into the
    entries of the later map that are new or different; a map that loses a key, and anything else, changes as a whole.
    A key is written with `keyText`: a recording holds a string and an enum name alike, so a string that is a name is
    written as a name. */
export function diffValues(before: Value, after: Value, path: string, out: Change[]): void {
  if (equal(before, after)) return;
  const old = entriesOf(before);
  const now = entriesOf(after);
  if (old && now && old.every((entry) => now.some((item) => equal(item.key, entry.key)))) {
    for (const entry of now) {
      const nested = `${path}[${keyText(entry.key)}]`;
      const had = old.find((item) => equal(item.key, entry.key));
      if (had) diffValues(had.value, entry.value, nested, out);
      else out.push({ path: nested, after: entry.value });
    }
    return;
  }
  out.push({ path, before, after });
}

export type Source = { file: string; line: number; column: number; start: number; end: number };
export type Model = { model?: { actions?: { name: string; parameters?: unknown[]; source?: Source }[] } };
type TraceStep = { action: { name: string; arguments: Argument[] }; changes: Change[] };

const hintKey = (action: string, changes: Change[]) => JSON.stringify([action, changesKey(changes)]);

/** What a recording says about the arguments of a step. The trace steps give the arguments of each action with the
    changes it made; an action with no parameters has none. Two trace steps that name one action and one change set
    with different arguments leave that step unknown. */
export function argumentsOf(model: Model, steps: TraceStep[]) {
  const seen = new Map<string, Argument[] | null>();
  for (const step of steps) {
    const key = hintKey(step.action.name, step.changes);
    const had = seen.get(key);
    seen.set(key, had === undefined || equal(had, step.action.arguments) ? step.action.arguments : null);
  }
  const bare = new Set(
    (model.model?.actions ?? []).filter((item) => !item.parameters?.length).map((item) => item.name),
  );
  return (action: string, changes: Change[]): Argument[] | undefined => {
    if (bare.has(action)) return [];
    return seen.get(hintKey(action, changes)) ?? undefined;
  };
}

type Edge = { from: number | string; to: number | string; action: string; line?: number };
type State = { id: number | string; values: Held };

/** The transitions out of state `id`, as the server sends them. `unknown` collects the actions whose arguments the
    recording does not hold; their arguments go out empty. */
export function transitionsFrom(
  graph: { states: State[]; edges: Edge[] },
  model: Model,
  steps: TraceStep[],
  id: string,
  unknown: Set<string> = new Set(),
) {
  const states = new Map(graph.states.map((state) => [String(state.id), state.values]));
  const arguments_ = argumentsOf(model, steps);
  const actions = model.model?.actions ?? [];
  return graph.edges
    .filter((edge) => String(edge.from) === id)
    .map((edge) => {
      const changes: Change[] = [];
      const from = states.get(String(edge.from)) as Held;
      const to = states.get(String(edge.to)) as Held;
      for (const name of Object.keys(from)) diffValues(from[name] as Value, to[name] as Value, name, changes);
      const known = arguments_(edge.action, changes);
      if (!known) unknown.add(edge.action);
      return {
        action: edge.action,
        arguments: known ?? [],
        source: actions.find((item) => item.name === edge.action)?.source ?? null,
        changes,
        successor: String(edge.to),
      };
    });
}
