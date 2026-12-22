import { formatValue } from './format';
import type { Change, Machine, ModelAction, StateVariable, Value } from './types';
import { parseKey, splitPath as splitChangePath } from './walk';

/* A path as a sequence chart. Each key of a machine over a map is a lane. The model does not say which variable is a
   channel, so the chart guesses from the path: a variable that holds a list for each lane, and loses a value from the
   front of one of them, is a channel. A value another lane adds at the end is sent, and a value taken from the front
   is received, first in, first out. Every other change is a note on the step.
   A lane is one key of one machine: two machines over the same keys have a lane each, and a change of a machine goes to
   the lane of that machine and key, never to a lane that only prints the same key. */

export type Lane = { id: string; variable: string; keyed: boolean; first: string };
export type SequenceStep = { label: string; action: string | null; args: string[]; changes: Change[] };
export type SequenceRow = {
  row: number;
  label: string;
  /** The lane that takes the step, or null when no lane does. */
  actor: number | null;
  states: { lane: number; value: string }[];
  notes: string[];
};
export type Message = {
  from: number;
  fromRow: number;
  to: number;
  /** The row that receives it, or null when it is still in the list at the end of the path. */
  toRow: number | null;
  label: string;
};
export type Sequence = { lanes: Lane[]; rows: SequenceRow[]; messages: Message[] };

const same = (a: Value[], b: Value[]) => JSON.stringify(a) === JSON.stringify(b);

/** The lane of a machine at a key, or of a machine without a map (key null). */
const laneKey = (variable: string, key: string | null) => `${variable}\u0000${key ?? ''}`;

type Lanes = {
  /** The lane of each machine and key. */
  own: Map<string, number>;
  /** The first lane, in the order of the machines, that has a key: the lane a list kept for that key belongs to. */
  byKey: Map<string, number>;
};

function indexOf(lanes: Lane[]): Lanes {
  const own = new Map<string, number>();
  const byKey = new Map<string, number>();
  lanes.forEach((lane, index) => {
    own.set(laneKey(lane.variable, lane.keyed ? lane.id : null), index);
    if (lane.keyed && !byKey.has(lane.id)) byKey.set(lane.id, index);
  });
  return { own, byKey };
}

/** `network[B]` is the variable `network` at the key shown as `B`. A path that opens more than one map level names no
    lane, so its key is its whole text. */
function splitPath(path: string): { variable: string; key: string | null } {
  const split = splitChangePath(path);
  if (!split || !split.keys.length) return { variable: split?.name ?? path, key: null };
  const [first] = split.keys;
  const value = split.keys.length === 1 && first !== undefined ? parseKey(first) : undefined;
  return { variable: split.name, key: value === undefined ? split.keys.join('][') : formatValue(value) };
}

function listOf(value: Value | undefined): Value[] | null {
  if (!value || typeof value !== 'object') return null;
  if ('list' in value) return value.list as Value[];
  if ('sequence' in value) return value.sequence as Value[];
  return null;
}

/** One lane for each key of a machine over a map, then one for each machine without a map. */
function lanesOf(machines: Machine[], initial: Map<string, Value>): Lane[] {
  const lanes: Lane[] = [];
  for (const machine of machines) {
    const value = initial.get(machine.state);
    if (value === undefined) continue;
    if (machine.map && value && typeof value === 'object' && 'map' in value) {
      for (const entry of value.map) {
        lanes.push({
          id: formatValue(entry.key),
          variable: machine.state,
          keyed: true,
          first: formatValue(entry.value),
        });
      }
    } else if (!machine.map) {
      lanes.push({ id: machine.state, variable: machine.state, keyed: false, first: formatValue(value) });
    }
  }
  return lanes;
}

/** The printed keys of a map value, or null for a value that is no map. */
function keysOf(value: Value | undefined): string[] | null {
  if (!value || typeof value !== 'object' || !('map' in value)) return null;
  return value.map.map((entry) => formatValue(entry.key));
}

/** The lane that an argument of a step names: a key of a machine over a map, when the action reads or writes that
    machine, or reads or writes a variable kept for each key of that machine, or the step changes such a variable at
    that key. A lane of a machine the action touches comes before one that only shares its keys. */
function laneNamed(
  lanes: Lane[],
  args: string[],
  touched: Set<string>,
  changed: { variable: string; key: string | null }[],
  keyedLike: Map<string, Set<string>>,
): number | null {
  for (const arg of args) {
    const named = lanes.flatMap((lane, index) => (lane.keyed && lane.id === arg ? [index] : []));
    const own = named.find((index) => touched.has((lanes[index] as Lane).variable));
    if (own !== undefined) return own;
    const like = named.find((index) =>
      [...(keyedLike.get((lanes[index] as Lane).variable) ?? [])].some((name) => touched.has(name)),
    );
    if (like !== undefined) return like;
    const atKey = named.find((index) => {
      const like = keyedLike.get((lanes[index] as Lane).variable);
      return changed.some((change) => change.key === arg && like?.has(change.variable));
    });
    if (atKey !== undefined) return atKey;
  }
  return null;
}

/** The values a list lost from its front, and the values added at its end, or null when it changed another way. */
function queueChange(before: Value[], after: Value[]): { taken: Value[]; added: Value[] } | null {
  for (let removed = 0; removed <= before.length; removed++) {
    const kept = before.slice(removed);
    if (kept.length <= after.length && same(kept, after.slice(0, kept.length))) {
      return { taken: before.slice(0, removed), added: after.slice(kept.length) };
    }
  }
  return null;
}

type Moved = { to: number; taken: Value[]; added: Value[] };

/** How a change moves values through a list kept for lane `to`, or null when it is no such list or changed another way. */
function movedOf(change: Change, index: Lanes): Moved | null {
  const key = splitPath(change.path).key;
  const to = key === null ? undefined : index.byKey.get(key);
  const before = listOf(change.before);
  const after = listOf(change.after);
  if (to === undefined || !before || !after) return null;
  const moved = queueChange(before, after);
  return moved && { to, ...moved };
}

/** A sent value waiting in a list. `lane` is null for a value no other lane sent: one there from the start, or one a
    lane put in its own list. */
type Waiting = { lane: number | null; row: number; label: string };

/** The chart of a path: `initial` holds the value of each variable at its first state, `steps` the steps after it, and
    `actions` the model's actions with the variables each reads and writes, `variables` the view's state variables with
    the declared domain of their keys. */
export function buildSequence(
  machines: Machine[],
  initial: Map<string, Value>,
  steps: SequenceStep[],
  actions: ModelAction[] = [],
  variables: StateVariable[] = [],
): Sequence | null {
  const lanes = lanesOf(machines, initial);
  if (lanes.length < 2) return null;
  const lookup = indexOf(lanes);
  const touches = new Map(
    actions.map((action) => [action.name, new Set([...action.reads, ...action.writes])]),
  );
  // The variables kept for each key of a machine: those over the same declared domain, as the view gives it. Only when
  // the view gives no domain for one of the two, a map whose first value has the same printed keys counts.
  const domainOf = new Map(variables.map((variable) => [variable.name, variable.domain ?? null]));
  const keyedLike = new Map<string, Set<string>>();
  for (const machine of machines) {
    const keys = keysOf(initial.get(machine.state));
    if (!machine.map || !keys) continue;
    const domain = machine.domain ?? domainOf.get(machine.state) ?? null;
    const like = new Set<string>();
    for (const [name, value] of initial) {
      const other = keysOf(value);
      if (!other) continue;
      const otherDomain = domainOf.get(name) ?? null;
      if (domain !== null && otherDomain !== null) {
        if (otherDomain === domain) like.add(name);
      } else if (other.length === keys.length && other.every((key) => keys.includes(key))) like.add(name);
    }
    keyedLike.set(machine.state, like);
  }
  const machineVars = new Set(machines.map((machine) => machine.state));
  // The model does not say which variable is a channel. One whose lists only grow is a log or a history, not a
  // channel, so a variable counts only when the path takes a value from the front of one of its lists.
  const channels = new Set<string>();
  for (const step of steps) {
    for (const change of step.changes) {
      if (movedOf(change, lookup)?.taken.length) channels.add(splitPath(change.path).variable);
    }
  }
  const queues = new Map<string, Waiting[]>();
  const rows: SequenceRow[] = [];
  const messages: Message[] = [];
  steps.forEach((step, index) => {
    const row = index + 1;
    const states: SequenceRow['states'] = [];
    for (const change of step.changes) {
      const { variable, key } = splitPath(change.path);
      if (!machineVars.has(variable)) continue;
      const lane = lookup.own.get(laneKey(variable, key));
      if (lane !== undefined) states.push({ lane, value: formatValue(change.after) });
    }
    // The lane that acts: one whose machine moved; else one that an argument names (see laneNamed); else none. A step
    // that only names a key, and touches nothing kept for it, is taken by no lane: reading a machine in a guard does
    // not make the step that machine's (FlashProtocol's remote steps read `home`, the home node's name).
    let actor: number | null = states[0]?.lane ?? null;
    if (actor === null) {
      const touched = step.action === null ? undefined : touches.get(step.action);
      const changed = step.changes.map((change) => splitPath(change.path));
      actor = laneNamed(lanes, step.args, touched ?? new Set(), changed, keyedLike);
    }
    const notes: string[] = [];
    for (const change of step.changes) {
      const { variable } = splitPath(change.path);
      if (machineVars.has(variable)) continue;
      const moved = channels.has(variable) ? movedOf(change, lookup) : null;
      let plain = !moved;
      if (moved) {
        // The list as it was before this step, so a value there from the start keeps its place in the order.
        let queue = queues.get(change.path);
        if (!queue) {
          queue = (listOf(change.before) as Value[]).map((value) => ({
            lane: null,
            row: 0,
            label: formatValue(value),
          }));
          queues.set(change.path, queue);
        }
        for (const value of moved.taken) {
          const sent = queue.shift();
          if (sent?.lane == null) plain = true;
          else
            messages.push({
              from: sent.lane,
              fromRow: sent.row,
              to: moved.to,
              toRow: row,
              label: formatValue(value),
            });
        }
        const from = actor === moved.to ? null : actor;
        if (moved.added.length && from === null) plain = true;
        for (const value of moved.added) queue.push({ lane: from, row, label: formatValue(value) });
      }
      if (plain) notes.push(`${change.path} ${formatValue(change.before)} → ${formatValue(change.after)}`);
    }
    rows.push({ row, label: step.label, actor, states, notes });
  });
  for (const [path, queue] of queues) {
    const to = lookup.byKey.get(splitPath(path).key as string) as number;
    for (const sent of queue) {
      if (sent.lane !== null)
        messages.push({ from: sent.lane, fromRow: sent.row, to, toRow: null, label: sent.label });
    }
  }
  return { lanes, rows, messages };
}
