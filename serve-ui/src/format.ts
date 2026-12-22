import type { Argument, Change, Value } from './types';

export function basename(value: string): string {
  return value.split(/[\\/]/).pop() || value;
}

export function formatValue(value: Value | undefined): string {
  if (value === null || value === undefined) return 'null';
  if (typeof value !== 'object') return String(value);
  if ('map' in value)
    return `{${value.map.map((item) => `${formatValue(item.key)}: ${formatValue(item.value)}`).join(', ')}}`;
  if ('set' in value) return `{${value.set.map(formatValue).join(', ')}}`;
  if ('tuple' in value) return `(${value.tuple.map(formatValue).join(', ')})`;
  if ('list' in value) return `[${value.list.map(formatValue).join(', ')}]`;
  if ('sequence' in value) return `[${value.sequence.map(formatValue).join(', ')}]`;
  if ('record' in value) {
    const fields = Object.entries(value.fields || {});
    if (!fields.length) return value.record;
    return `${value.record}(${fields.map(([name, item]) => `${name}: ${formatValue(item)}`).join(', ')})`;
  }
  return JSON.stringify(value);
}

export function actionName(action: { name: string; arguments: Argument[] }): string {
  const args = action.arguments.map((item) => formatValue(item.value)).join(', ');
  return args ? `${action.name}(${args})` : action.name;
}

export function stepName(item: { action: string; arguments: Argument[] }): string {
  return actionName({ name: item.action, arguments: item.arguments });
}

/** One line for a change. A set can be long, so a change to one names only what went in and what came out. */
export function stepChange(change: Change): string {
  const { path, before, after } = change;
  if (before && after && typeof before === 'object' && typeof after === 'object') {
    if ('set' in before && 'set' in after) {
      const had = new Set(before.set.map(formatValue));
      const has = new Set(after.set.map(formatValue));
      const added = [...has].filter((item) => !had.has(item)).map((item) => `+ ${item}`);
      const removed = [...had].filter((item) => !has.has(item)).map((item) => `- ${item}`);
      return `${path}: ${[...added, ...removed].join(', ')}`;
    }
  }
  return `${path}: ${before == null ? '' : `${formatValue(before)} → `}${formatValue(after)}`;
}

export function count(value: number): string {
  return value.toLocaleString('en-US');
}
