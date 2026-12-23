import { readFileSync } from "node:fs";
import type { Listing } from "../ci/hook_only_filter.ts";
import { ROOT } from "./select_tests.ts";
import { toolReaders } from "./selector_tool_readers.ts";

export type Profile = "default" | "tools" | "release" | "hooks";
export type Row = {
  lane: Profile | "seeds" | "reports";
  id: string;
  name: string;
  count: number;
  single: boolean;
  jvm: boolean;
  lean: boolean;
  shard: number;
  selected?: string[];
  parts?: number;
};
export type Task = { row: Row; filter: string };
export type Match = { binary: string; name: string };
export const key = ({ binary, name }: Match) => binary + " " + name;

function object(value: unknown): Record<string, unknown> {
  if (!value || typeof value !== "object" || Array.isArray(value)) throw Error("Expected an object");
  return value as Record<string, unknown>;
}

// Ask Nextest to evaluate the same overrides that protect local test runs.
export function exclusiveFilter(text = readFileSync(ROOT + "/.config/nextest.toml", "utf8")) {
  const profile = object(object(Bun.TOML.parse(text)).profile);
  const overrides = object(profile.default).overrides;
  if (!Array.isArray(overrides)) throw Error("Missing Nextest overrides");
  const filters: string[] = [];
  for (const value of overrides) {
    const rule = object(value);
    if (rule["threads-required"] !== "num-test-threads") continue;
    if (typeof rule.filter !== "string" || !rule.filter.trim() || rule.platform)
      throw Error("Invalid exclusive override");
    filters.push("(" + rule.filter + ")");
  }
  if (!filters.length) throw Error("Missing exclusive overrides");
  return filters.join(" | ");
}

export function listing(data: unknown) {
  const suites = object(object(data)["rust-suites"]);
  const matches: Match[] = [];
  const inventory: Listing = { "rust-suites": {} };
  let count = 0;
  for (const [binary, value] of Object.entries(suites)) {
    const suite = object(value);
    if (suite["binary-id"] !== binary || !["skipped", "listed"].includes(String(suite.status)))
      throw Error("Invalid suite " + binary);
    const testcases: Record<string, unknown> = {};
    for (const [name, details] of Object.entries(object(suite.testcases))) {
      const test = object(details);
      const status = object(test["filter-match"]).status;
      if (
        suite.status !== "listed" ||
        typeof test.ignored !== "boolean" ||
        (status !== "matches" && status !== "mismatch") ||
        (test.ignored && status === "matches")
      )
        throw Error("Invalid Nextest case " + name);
      if (status === "matches") matches.push({ binary, name });
      testcases[name] = {};
      count++;
    }
    inventory["rust-suites"][binary] = { testcases };
  }
  if (object(data)["test-count"] !== count || !Object.keys(suites).length) throw Error("Incomplete Nextest listing");
  return { inventory, matches };
}

export function validateInventory(value: unknown) {
  const data = object(value),
    suites = object(object(data.inventory)["rust-suites"]);
  let count = 0;
  for (const [binary, suite] of Object.entries(suites)) {
    if (!binary) throw Error("Missing inventory binary");
    count += Object.keys(object(object(suite).testcases)).length;
  }
  if (!count || count !== data.count) throw Error("Incomplete release inventory");
  return data.inventory as Listing;
}

export function validateTask({ row, filter }: Task) {
  if (!row.single) return;
  if (row.count === 1) {
    const [binary, name, ...rest] = row.name.split(" ");
    if (!name || rest.length || filter !== exact({ binary, name }))
      throw Error("Exclusive test does not match the planned filter");
    return;
  }
  const parts = filter.split(" | ");
  const seen = new Set<string>();
  if (parts.length !== row.count) throw Error("Exclusive group does not match the planned count");
  for (const part of parts) {
    const match = /^\(binary_id\(=([\w:/.-]+)\) & test\(=([\w:]+)\)\)$/.exec(part);
    if (!match || seen.has(`${match[1]} ${match[2]}`))
      throw Error("Exclusive group contains an invalid or duplicate selector");
    seen.add(`${match[1]} ${match[2]}`);
  }
}

export function expressible(test: Match) {
  return /^[\w:/.-]+$/.test(test.binary) && /^[\w:]+$/.test(test.name);
}

export function exact(test: Match) {
  if (!expressible(test)) throw Error("Cannot express exclusive case " + key(test));
  return "binary_id(=" + test.binary + ") & test(=" + test.name + ")";
}

export function usesLean({ name }: Match) {
  const [readers] = toolReaders(ROOT);
  return /(?:^|::)tool_lean(_[a-z_]+)?::/.test(name) || readers.get(name)?.includes("lean") === true;
}

export function schedule(
  lane: Profile,
  filter: string,
  tests: Match[],
  exclusive: Set<string>,
  shard = 0,
  parts?: number,
  groupExclusive = true,
): Task[] {
  const [readers] = toolReaders(ROOT);
  const tasks: Task[] = [];
  const normal = tests.filter((test) => !exclusive.has(key(test)));
  const alone = tests.filter((test) => exclusive.has(key(test)));
  const needsJvm = ({ name }: Match) =>
    /(?:^|::)tool_(apalache|tlc)(_[a-z_]+)?::/.test(name) ||
    readers.get(name)?.some((tool) => tool === "apalache" || tool === "tlc") === true;
  const add = (cases: Match[], expression: string, single: boolean, customName?: string, customId?: string) => {
    const name = customName ?? (single ? key(cases[0]) : lane + (shard ? " " + shard + "/" + (parts ?? 2) : ""));
    const id =
      customId ??
      lane +
        (shard ? "-" + shard + (parts ? "-of-" + parts : "") : "") +
        (single ? "-" + Bun.hash(name).toString(16) : "");
    const jvm = cases.some(needsJvm);
    const lean = cases.some(usesLean);
    tasks.push({
      row: { lane, id, name, single, count: cases.length, jvm, lean, shard, ...(parts === undefined ? {} : { parts }) },
      filter: expression,
    });
  };
  if (normal.length)
    add(
      normal,
      alone.length ? "(" + filter + ") - (" + alone.map((test) => "(" + exact(test) + ")").join(" | ") + ")" : filter,
      false,
    );
  if (!groupExclusive) {
    for (const test of alone) add([test], exact(test), true);
  } else {
    const plain = alone.filter((test) => !needsJvm(test) && !usesLean(test));
    const tool = alone.filter((test) => needsJvm(test) || usesLean(test));
    for (const [suffix, bucket] of [
      ["", plain],
      ["-jvm", tool],
    ] as const) {
      if (!bucket.length) continue;
      if (bucket.length === 1) {
        add(bucket, exact(bucket[0]), true);
      } else {
        const ordered = bucket.toSorted((a, b) => (key(a) < key(b) ? -1 : 1));
        const expr = ordered.map((test) => "(" + exact(test) + ")").join(" | ");
        const groupName = lane + " exclusive" + (suffix ? " jvm" : "");
        const groupId = lane + (shard ? "-" + shard : "") + "-exclusive" + suffix;
        add(ordered, expr, true, groupName, groupId);
      }
    }
  }
  return tasks;
}

export function parallelism(value: string | undefined) {
  if (!value) return 8;
  if (!/^(?:[1-9]|1[0-6])$/.test(value)) throw Error("TALIA_EXCLUSIVE_MAX_PARALLEL must be 1 to 16");
  return Number(value);
}

function validShard({ lane, name, shard, parts, single }: Record<string, unknown>) {
  if (parts === undefined) return shard === 0 || (lane === "default" && (shard === 1 || shard === 2));
  const validParts = lane === "release" ? parts === 2 || parts === 4 : parts === 2;
  return (
    !single &&
    (lane === "release" || lane === "tools" || lane === "default") &&
    validParts &&
    typeof shard === "number" &&
    Number.isSafeInteger(shard) &&
    shard >= 1 &&
    shard <= (parts as number) &&
    name === lane + " " + shard + "/" + parts
  );
}

export function rows(value: string | undefined, allowed: readonly string[]) {
  const data: unknown = JSON.parse(value ?? "null");
  if (!Array.isArray(data) || data.length > 256) throw Error("Missing or oversized test matrix");
  const ids = new Set<string>(),
    names = new Set<string>();
  return data.map((item): Row => {
    const row = object(item);
    if (
      typeof row.lane !== "string" ||
      !allowed.includes(row.lane) ||
      typeof row.id !== "string" ||
      !/^[a-z0-9-]+$/.test(row.id) ||
      ids.has(row.id) ||
      (row.label !== undefined && (typeof row.label !== "string" || !/^[A-Za-z0-9 ·/,.-]{1,64}$/.test(row.label))) ||
      typeof row.name !== "string" ||
      !row.name ||
      names.has(row.name) ||
      typeof row.single !== "boolean" ||
      typeof row.jvm !== "boolean" ||
      typeof row.lean !== "boolean" ||
      typeof row.count !== "number" ||
      !Number.isSafeInteger(row.count) ||
      row.count < 1 ||
      !validShard(row)
    )
      throw Error("Invalid test matrix row");
    ids.add(row.id);
    names.add(row.name);
    return item as Row;
  });
}

export function verifyMatrix(data: string | undefined, total: string | undefined, allowed: readonly string[]) {
  const matrix = rows(data, allowed);
  if (String(matrix.reduce((n, row) => n + row.count, 0)) !== total) throw Error("Incomplete test matrix");
  for (const lane of allowed) {
    const group = matrix.filter((row) => row.lane === lane);
    const parts = group.find((row) => row.parts !== undefined)?.parts;
    if (!parts) continue;
    const ordinary = group.filter((row) => !row.single);
    if (
      group.some((row) => (row.single ? row.shard !== 0 : row.parts !== parts)) ||
      ordinary.length !== parts ||
      new Set(ordinary.map((row) => row.shard)).size !== parts
    )
      throw Error("Incomplete " + lane + " partitions");
  }
  return matrix;
}
