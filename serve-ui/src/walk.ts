import { stepName } from './format';
import { type Flat, flatten } from './grid';
import type { Argument, Change, StepState, TraceStep, Transition, Value } from './types';

/* The pure part of a walk by hand: the page builds each next state from the changes of the transition taken.

   The server names a change by a path: the state name, then one `[key]` for each map level it opens. Only maps open;
   a record or any other value changes as a whole. A key is written as Talia source text: an integer such as `3` or
   `-2`, `True` or `False`, an enum name such as `Waiting` or `lib.Waiting`, a string in double quotes with `\\`, `\"`,
   `\n`, `\r` and `\t` escaped, a record as `Msg(to: 1, body: "x")` with its fields in declared order or as its bare
   name when it has none, an option as `Some(1)` or `None`, a tuple as `(a, b)`, a set as `{a, b}` or `{}`, a list as
   `[a, b]` and a map as `{k: v}` or `{:}`. A key the map does not have yet comes with no `before`. A map that loses a
   key comes as one change of the whole map at the map's own path.

   In JSON a string and an enum name are both strings, and a record without fields has the same text as an enum name.
   So the page reads each key text into a value, writes it again with `keyText`, and takes the entries whose key
   writes the same text. */

export type StateValues = { name: string; value: Value }[];

/** The state name and the text of each `[key]` of a path, or null when the path is not a name followed by complete
    `[key]` parts. Outside a string, `[`, `(` and `{` open a level and `]`, `)` and `}` close it, and the `]` at level
    zero ends a key. A string runs from `"` to the next `"` that no backslash escapes. */
export function splitPath(path: string): { name: string; keys: string[] } | null {
  const open = path.indexOf('[');
  const nameEnd = open < 0 ? path.length : open;
  if (nameEnd === 0) return null;
  const keys: string[] = [];
  for (let at = nameEnd; at < path.length; ) {
    if (path[at] !== '[') return null;
    const end = keyEnd(path, at + 1);
    if (end < 0) return null;
    keys.push(path.slice(at + 1, end));
    at = end + 1;
  }
  return { name: path.slice(0, nameEnd), keys };
}

/** The position of the `]` that ends the key starting at `from`, or -1 when there is none. */
function keyEnd(path: string, from: number): number {
  let depth = 0;
  let quoted = false;
  let escaped = false;
  for (let at = from; at < path.length; at++) {
    const c = path[at];
    if (quoted) {
      if (escaped) escaped = false;
      else if (c === '\\') escaped = true;
      else if (c === '"') quoted = false;
    } else if (c === '"') quoted = true;
    else if (c === '[' || c === '(' || c === '{') depth++;
    else if (c === ']' || c === ')' || c === '}') {
      if (depth === 0) return c === ']' ? at : -1;
      depth--;
    }
  }
  return -1;
}

const NAME = /^[A-Za-z_][A-Za-z0-9_.]*/;
const ESCAPE: Record<string, string> = { '\\': '\\\\', '"': '\\"', '\n': '\\n', '\r': '\\r', '\t': '\\t' };
const UNESCAPE: Record<string, string> = { '\\': '\\', '"': '"', n: '\n', r: '\r', t: '\t' };

const stringLiteral = (text: string): string => `"${text.replace(/[\\"\n\r\t]/g, (c) => ESCAPE[c] ?? c)}"`;

/** A key as the server writes it in a change path. JSON gives a string and an enum name alike, so a string that is a
    name is written as a name, and any other string in quotes. */
export function keyText(key: Value): string {
  if (typeof key === 'boolean') return key ? 'True' : 'False';
  if (typeof key === 'number') return String(key);
  if (typeof key === 'string') {
    const name = NAME.exec(key)?.[0] === key && key !== 'True' && key !== 'False';
    return name ? key : stringLiteral(key);
  }
  if (key === null) return 'null';
  const items = (values: Value[]) => values.map(keyText).join(', ');
  if ('map' in key) {
    if (!key.map.length) return '{:}';
    return `{${key.map.map((entry) => `${keyText(entry.key)}: ${keyText(entry.value)}`).join(', ')}}`;
  }
  if ('set' in key) return `{${items(key.set)}}`;
  if ('tuple' in key) return `(${items(key.tuple)})`;
  if ('list' in key) return `[${items(key.list)}]`;
  if ('sequence' in key) return `[${items(key.sequence)}]`;
  const fields = Object.entries(key.fields ?? {});
  const [first] = fields;
  if (!first) return key.record;
  if (key.record === 'Some' && fields.length === 1) return `Some(${keyText(first[1])})`;
  return `${key.record}(${fields.map(([name, item]) => `${name}: ${keyText(item)}`).join(', ')})`;
}

/** The value a key text names, or undefined when the text is not a key in source form. A string and an enum name
    both read as a string, a bare name as an enum name, and `Name(v)` as a record with the one field `value`. */
export function parseKey(text: string): Value | undefined {
  let at = 0;
  const space = () => {
    while (text[at] === ' ') at++;
  };
  const take = (c: string): boolean => {
    if (text[at] !== c) return false;
    at++;
    return true;
  };
  const name = (): string | undefined => {
    const word = NAME.exec(text.slice(at))?.[0];
    if (word) at += word.length;
    return word;
  };

  function value(): Value | undefined {
    space();
    const c = text[at];
    if (c === '"') return quoted();
    if (c === '(') {
      at++;
      const values = items(')');
      return values && values.length > 1 ? { tuple: values } : undefined;
    }
    if (c === '[') {
      at++;
      const values = items(']');
      return values ? { list: values } : undefined;
    }
    if (c === '{') {
      at++;
      return braced();
    }
    if (c === '-' || (c >= '0' && c <= '9')) return integer();
    return named();
  }

  /** Values separated by commas up to `close`. */
  function items(close: string): Value[] | undefined {
    const out: Value[] = [];
    for (;;) {
      space();
      if (take(close)) return out;
      const item = value();
      if (item === undefined) return undefined;
      out.push(item);
      space();
      if (!take(',')) {
        space();
        return take(close) ? out : undefined;
      }
    }
  }

  /** `{:}`, `{}`, `{a, b}` or `{k: v, ...}`, after the `{`. */
  function braced(): Value | undefined {
    space();
    if (take(':')) {
      space();
      return take('}') ? { map: [] } : undefined;
    }
    if (take('}')) return { set: [] };
    let key = value();
    if (key === undefined) return undefined;
    space();
    if (!take(':')) {
      if (!take(',')) return take('}') ? { set: [key] } : undefined;
      const rest = items('}');
      return rest ? { set: [key, ...rest] } : undefined;
    }
    const entries: { key: Value; value: Value }[] = [];
    for (;;) {
      const item = value();
      if (item === undefined) return undefined;
      entries.push({ key, value: item });
      space();
      if (take('}')) return { map: entries };
      if (!take(',')) return undefined;
      key = value();
      if (key === undefined) return undefined;
      space();
      if (!take(':')) return undefined;
    }
  }

  function integer(): Value | undefined {
    const digits = /^-?\d+/.exec(text.slice(at))?.[0];
    if (!digits) return undefined;
    at += digits.length;
    return Number(digits);
  }

  /** `True`, `False`, a name, `Name(field: value, ...)` or `Name(value)`. */
  function named(): Value | undefined {
    const word = name();
    if (word === undefined) return undefined;
    if (word === 'True' || word === 'False') return word === 'True';
    if (!take('(')) return word;
    const start = at;
    space();
    const field = name();
    space();
    if (field !== undefined && take(':')) {
      at = start;
      const fields: [string, Value][] = [];
      for (;;) {
        space();
        const label = name();
        space();
        if (label === undefined || !take(':')) return undefined;
        const item = value();
        if (item === undefined) return undefined;
        fields.push([label, item]);
        space();
        if (take(')')) return { record: word, fields: Object.fromEntries(fields) };
        if (!take(',')) return undefined;
      }
    }
    at = start;
    const payload = value();
    space();
    return payload !== undefined && take(')') ? { record: word, fields: { value: payload } } : undefined;
  }

  /** A string in double quotes, with its escapes read. */
  function quoted(): string | undefined {
    at++;
    let out = '';
    while (at < text.length) {
      const c = text[at++];
      if (c === '"') return out;
      if (c !== '\\') {
        out += c;
        continue;
      }
      const escaped = UNESCAPE[text.charAt(at++)];
      if (escaped === undefined) return undefined;
      out += escaped;
    }
    return undefined;
  }

  const result = value();
  space();
  return at === text.length ? result : undefined;
}

/** A key read from a path, made in the shape of `like`, a key the map has: a name becomes a record without fields,
    and a list a sequence, where `like` has one there. */
function shaped(value: Value, like: Value | undefined): Value {
  if (like === null || typeof like !== 'object' || value === null) return value;
  if (typeof value === 'string') return 'record' in like ? { record: value, fields: {} } : value;
  if (typeof value !== 'object') return value;
  if ('tuple' in value) {
    const items = 'tuple' in like ? like.tuple : [];
    return { tuple: value.tuple.map((item, index) => shaped(item, items[index])) };
  }
  if ('set' in value) {
    const first = 'set' in like ? like.set[0] : undefined;
    return { set: value.set.map((item) => shaped(item, first)) };
  }
  if ('list' in value) {
    const sequence = 'sequence' in like ? like.sequence : undefined;
    const first = sequence ? sequence[0] : 'list' in like ? like.list[0] : undefined;
    const items = value.list.map((item) => shaped(item, first));
    return sequence ? { sequence: items } : { list: items };
  }
  if ('map' in value) {
    const first = 'map' in like ? like.map[0] : undefined;
    return {
      map: value.map.map((item) => ({
        key: shaped(item.key, first?.key),
        value: shaped(item.value, first?.value),
      })),
    };
  }
  if ('record' in value) {
    const known: Record<string, Value> =
      'record' in like && like.record === value.record ? (like.fields ?? {}) : {};
    const fields = Object.entries(value.fields ?? {}).map(([name, item]): [string, Value] => [
      name,
      shaped(item, Object.hasOwn(known, name) ? known[name] : undefined),
    ]);
    return { record: value.record, fields: Object.fromEntries(fields) };
  }
  return value;
}

/** A value in one form whatever the order of its map entries and record fields, to compare two values. A record
    without fields takes the form of its name, since a key text cannot tell it from an enum name. */
function canonical(value: Value | undefined): unknown {
  if (value === null || typeof value !== 'object') return value;
  if ('map' in value)
    return {
      map: value.map.map((entry) => JSON.stringify([canonical(entry.key), canonical(entry.value)])).sort(),
    };
  if ('record' in value) {
    const fields = Object.entries(value.fields ?? {}).map(([name, item]) =>
      JSON.stringify([name, canonical(item)]),
    );
    return fields.length ? { record: value.record, fields: fields.sort() } : value.record;
  }
  const [kind, items] = Object.entries(value)[0] as [string, Value[]];
  return { [kind]: items.map(canonical) };
}

const same = (a: Value | undefined, b: Value | undefined): boolean =>
  JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));

/** A key of a path: the value its text reads as, and that value written again, to compare with the keys of a map. */
type Key = { value: Value; text: string };

/** A place in the state that a path names. `current` is undefined for a map key that is not there yet. */
type Slot = { current: Value | undefined; set: (value: Value) => void };

/** The places that `keys` from `depth` on name inside `value`. A key that fits no entry of the last map is a new
    entry. */
function slots(value: Value, set: (value: Value) => void, keys: Key[], depth: number, out: Slot[]): void {
  const key = keys[depth];
  if (!key) {
    out.push({ current: value, set });
    return;
  }
  if (!value || typeof value !== 'object' || !('map' in value)) return;
  const entries = value.map;
  const fits = entries.filter((entry) => keyText(entry.key) === key.text);
  for (const entry of fits) {
    const put = (next: Value) => {
      entry.value = next;
    };
    slots(entry.value, put, keys, depth + 1, out);
  }
  if (fits.length || depth !== keys.length - 1) return;
  const added = shaped(key.value, entries[0]?.key);
  // A new integer key goes in order; the page cannot know the order of other keys, so they go last.
  const insert = (next: Value) => {
    const after =
      typeof added === 'number'
        ? entries.findIndex((item) => typeof item.key === 'number' && item.key > added)
        : -1;
    entries.splice(after < 0 ? entries.length : after, 0, { key: added, value: next });
  };
  out.push({ current: undefined, set: insert });
}

/** Applies one change to `values` in place. Returns a message that names the path when the page cannot apply it, when
    more than one entry fits it, or when the value there was not the one the server had before the step. */
export function applyChange(values: StateValues, change: Change): string | undefined {
  const { path } = change;
  const split = splitPath(path);
  if (!split)
    return `The walk cannot apply the change to ${path}: the path is not a name followed by [key] parts.`;
  const keys: Key[] = [];
  for (const text of split.keys) {
    const value = parseKey(text);
    if (value === undefined)
      return `The walk cannot apply the change to ${path}: the key ${text} does not read as a value.`;
    keys.push({ value, text: keyText(value) });
  }
  const found: Slot[] = [];
  for (const item of values) {
    if (item.name !== split.name) continue;
    const set = (next: Value) => {
      item.value = next;
    };
    slots(item.value, set, keys, 0, found);
  }
  const before = change.before ?? undefined;
  const exact = found.filter((slot) =>
    slot.current === undefined ? before === undefined : before !== undefined && same(slot.current, before),
  );
  const slot = exact.length === 1 ? exact[0] : found.length === 1 ? found[0] : undefined;
  if (!found.length) return `The walk cannot apply the change to ${path}: the state has no such entry.`;
  if (!slot) return `The walk cannot apply the change to ${path}: the path names more than one entry.`;
  slot.set(structuredClone(change.after));
  if (exact.length !== 1)
    return `The value at ${path} before this step is not the one the server had, so the state on show may be wrong.`;
  return undefined;
}

/** Builds the successor of `item` from the state `from`, unless it is known. Returns a message for each change the
    page could not apply as the server sent it. */
export function addSuccessor(states: Map<string, StepState>, from: string, item: Transition): string[] {
  if (states.has(item.successor)) return [];
  const values = structuredClone((states.get(from) as StepState).values);
  const problems = item.changes.flatMap((change) => applyChange(values, change) ?? []);
  if (!item.changes.length && item.successor !== from)
    problems.push(
      `The step ${stepName(item)} leads to another state but changes nothing, so the state on show may be wrong.`,
    );
  states.set(item.successor, { id: item.successor, values });
  return problems;
}

/** Prefer a state the walk has not seen, so repeated presses do not circle. A step that changes nothing never comes next. */
export function nextTransition(
  walk: { history: { id: string }[] },
  options: Transition[],
): Transition | undefined {
  const seen = new Set(walk.history.map((entry) => entry.id));
  const moving = options.filter((item) => item.changes.length);
  return moving.find((item) => !seen.has(item.successor)) ?? moving[0];
}

export function flatOfValues(values: StateValues): Flat {
  const out: Flat = {};
  for (const item of values) flatten(item.value, item.name, out);
  return out;
}

export const flatKey = (flat: Flat): string => JSON.stringify(Object.entries(flat).sort());

/** The changes of a step in one string, in any order. `via` is left out: a trace has it and a transition does not. */
export const changesKey = (changes: Change[]): string =>
  changes
    .map((change) =>
      JSON.stringify([change.path, canonical(change.before ?? undefined) ?? null, canonical(change.after)]),
    )
    .sort()
    .join();

const argumentsKey = (items: Argument[]): string =>
  JSON.stringify(items.map((item) => [item.name ?? null, canonical(item.value)]));

/** The transition that is the trace step: the same action, the same arguments and the same changes. Undefined when
    there is none, or when such transitions lead to different states. */
export function matchStep(transitions: Transition[], step: TraceStep): Transition | undefined {
  const args = argumentsKey(step.action.arguments);
  const changes = changesKey(step.changes);
  const same = transitions.filter(
    (item) =>
      item.action === step.action.name &&
      argumentsKey(item.arguments) === args &&
      changesKey(item.changes) === changes,
  );
  return new Set(same.map((item) => item.successor)).size === 1 ? same[0] : undefined;
}
