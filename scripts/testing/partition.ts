import { expressible, key, type listing, type Match, type Profile, schedule, type Task, usesLean } from "./matrix.ts";

export type List = (lane: Profile, filter: string, shard?: number, parts?: number) => ReturnType<typeof listing>;

export function argsFor(lane: Profile, filter: string, shard: number, parts = 2) {
  const args = ["--profile", lane === "default" ? "default" : "full", "-E", filter];
  if (shard && lane !== "tools") args.push("--partition", "hash:" + shard + "/" + parts);
  return args;
}

export function partitionCount(lane: Profile, count: number, isolate: boolean, cap = 8) {
  if (!isolate) return 1;
  if (lane === "release" && count >= 1600) {
    if (cap >= 4) return 4;
    return cap >= 2 ? 2 : 1;
  }
  const minimum = { release: 1600, default: 1024, tools: 256, hooks: Infinity };
  return cap >= 2 && count >= minimum[lane] ? 2 : 1;
}

function toolsFilter(tests: Match[]) {
  const binaries = new Map<string, string[]>();
  for (const { binary, name } of tests) {
    const names = binaries.get(binary) ?? [];
    names.push("test(=" + name + ")");
    binaries.set(binary, names);
  }
  return [...binaries].map(([id, names]) => "(binary_id(=" + id + ") & (" + names.join(" | ") + "))").join(" | ");
}

function toolsFilters(ordinary: Match[]) {
  if (!ordinary.every(expressible)) return [];
  const ordered = ordinary.toSorted((a, b) => (key(a) < key(b) ? -1 : 1));
  const first = ordered.filter(usesLean);
  const rest = ordered.filter((test) => !usesLean(test));
  const second: Match[] = [];
  const slots = Math.floor(ordinary.length / 2) - first.length;
  if (slots < 0) return [];
  for (const [i, test] of rest.entries()) {
    const next = Math.floor(((i + 1) * slots) / rest.length) > Math.floor((i * slots) / rest.length);
    (next ? first : second).push(test);
  }
  const filters = [first, second].map(toolsFilter);
  return filters.some((expression) => Buffer.byteLength(expression) > 96 * 1024) ? [] : filters;
}

function partitions(list: List, lane: Profile, filter: string, ordinary: Match[], parts: number) {
  const filters = lane === "tools" ? toolsFilters(ordinary) : Array<string>(parts).fill(filter);
  if (!filters.length) return [];
  const remaining = new Set(ordinary.map(key));
  const groups: Task[] = [];
  for (const [index, expression] of filters.entries()) {
    const matches = list(lane, expression, index + 1, parts).matches;
    for (const test of matches)
      if (!remaining.delete(key(test))) throw Error("Duplicate or unexpected partition test " + key(test));
    groups.push(...schedule(lane, expression, matches, new Set(), index + 1, parts));
  }
  if (remaining.size) throw Error("Unassigned partition tests");
  if (groups.length !== parts || groups.some(({ row }) => row.count < 2)) return [];
  if (lane === "tools" && groups[1]?.row.lean) throw Error("Unexpected Lean reader in second tools group");
  return groups;
}

export function split(
  list: List,
  lane: Profile,
  filter: string,
  alone: Set<string>,
  partition = false,
  isolate = false,
  cap = 8,
) {
  const selected = list(lane, filter).matches;
  const pending = new Set(selected.map(key));
  if (pending.size !== selected.length) throw Error("Duplicate selected tests");
  const tasks: Task[] = [];
  for (const shard of partition ? [1, 2] : [0]) {
    const tests = shard ? list(lane, filter, shard).matches : selected;
    for (const task of schedule(lane, filter, tests, alone, shard)) {
      const assigned =
        task.row.single && task.row.count === 1
          ? tests.filter((test) => key(test) === task.row.name)
          : task.filter === filter
            ? tests
            : list(lane, task.filter, shard).matches;
      if (assigned.length !== task.row.count) throw Error("Unexpected count for " + task.row.name);
      for (const test of assigned) if (!pending.delete(key(test))) throw Error("Duplicate or unexpected " + key(test));
      const parts = partitionCount(lane, assigned.length, isolate && !partition && !task.row.single, cap);
      const groups = parts > 1 ? partitions(list, lane, task.filter, assigned, parts) : [];
      tasks.push(...(groups.length ? groups : [task]));
    }
  }
  if (pending.size) throw Error("Unassigned tests: " + [...pending].join(", "));
  return tasks;
}
