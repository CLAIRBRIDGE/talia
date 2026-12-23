import { expect, test } from "bun:test";
import { key, type Match, verifyMatrix } from "./matrix.ts";
import { argsFor, type List, partitionCount, split } from "./partition.ts";

const cases = (size: number) =>
  Array.from({ length: size }, (_, i) => ({ binary: "talia::it", name: "cli::test_" + i }));
const response = (matches: Match[]) => ({ matches, inventory: { "rust-suites": {} } });

test("large isolated selections share a bounded number of jobs", () => {
  expect(partitionCount("release", 3610, true)).toBe(4);
  expect(partitionCount("release", 3610, true, 3)).toBe(2);
  expect(partitionCount("tools", 565, true)).toBe(2);
  expect(partitionCount("default", 2959, true)).toBe(2);
  for (const lane of ["release", "default", "tools", "hooks"] as const) {
    expect(partitionCount(lane, 19, true)).toBe(1);
    expect(partitionCount(lane, 4000, true, 1)).toBe(1);
    expect(partitionCount(lane, 4000, false)).toBe(1);
  }
  expect(partitionCount("hooks", 489, true)).toBe(1);
});

test("a filtered release keeps exclusive jobs exact and checks the ordinary partition union", () => {
  const filter = "test(cli)";
  const tests = cases(3201);
  const [solo, ...ordinary] = tests;
  const selected = new Set([key(solo)]);
  const list: List = (_lane, expr, shard, parts) => {
    if (expr === filter) return response(tests);
    expect(expr).toStartWith("(" + filter + ") - ");
    if (!shard) return response(ordinary);
    expect(parts).toBe(4);
    return response(ordinary.filter((_, i) => (i % 4) + 1 === shard));
  };
  const tasks = split(list, "release", filter, selected, false, true);
  expect(tasks.map(({ row }) => [row.count, row.shard, row.parts])).toEqual([
    [800, 1, 4],
    [800, 2, 4],
    [800, 3, 4],
    [800, 4, 4],
    [1, 0, undefined],
  ]);
  const rows = tasks.map(({ row }) => row);
  expect(verifyMatrix(JSON.stringify(rows), "3201", ["release"])).toEqual(rows);
  expect(argsFor("release", tasks[1].filter, 2, 4)).toEqual([
    "--profile",
    "full",
    "-E",
    tasks[1].filter,
    "--partition",
    "hash:2/4",
  ]);
  expect(argsFor("release", tasks[4].filter, 0)).toEqual(["--profile", "full", "-E", tasks[4].filter]);
  for (const first of [ordinary.slice(0, 1), [solo], [ordinary[0], ordinary[0]]]) {
    const bad: List = (lane, expr, shard, parts) => (shard === 1 ? response(first) : list(lane, expr, shard, parts));
    expect(() => split(bad, "release", filter, selected, false, true)).toThrow();
  }
});

test("tiny buckets stay together and invalid inventories fail closed", () => {
  const selected = cases(1024);
  const tasks = split(
    (_l, _e, i) => response(!i ? selected : i === 1 ? [selected[0]] : selected.slice(1)),
    "default",
    "all()",
    new Set(),
    false,
    true,
  );
  expect(tasks.map(({ row }) => row.shard)).toEqual([0]);
  expect(() => split(() => response([selected[0], selected[0]]), "default", "all()", new Set())).toThrow(
    "Duplicate selected",
  );
});

test("tools distribute neighboring names but build Lean in only one ordinary job", () => {
  const lean = { binary: "talia::it", name: "cli::tool_lean::check" };
  const reader = { binary: "talia::it", name: "generated::reference_agrees" };
  const selected = [
    ...cases(260).map((t) => ({ ...t, name: t.name.replace("cli::", "cli::tool_tlc::") })),
    lean,
    reader,
  ];
  const filter = "test(cli) | test(generated)";
  const list =
    (tests: Match[]): List =>
    (_lane, expr, shard) => {
      if (!shard) return response(tests);
      const selectedNames = new Set([...expr.matchAll(/test\(=([\w:]+)\)/g)].map((m) => m[1]));
      return response(tests.filter((test) => selectedNames.has(test.name)));
    };
  const tasks = split(list(selected), "tools", filter, new Set(), false, true);
  expect(tasks.map(({ row }) => [row.count, row.lean, row.jvm])).toEqual([
    [131, true, true],
    [131, false, true],
  ]);
  expect(tasks.map((t) => t.filter)).toEqual(
    split(list(selected.toReversed()), "tools", filter, new Set(), false, true).map((t) => t.filter),
  );
  for (const { row, filter: expr } of tasks) {
    expect(expr).not.toContain(filter);
    expect(expr).toStartWith("(binary_id(=talia::it) & (test(=");
    expect(argsFor("tools", expr, row.shard, row.parts)).toEqual(["--profile", "full", "-E", expr]);
  }
  const allLean = cases(260).map((t) => ({ ...t, name: "tool::tool_lean::" + t.name }));
  expect(split(list(allLean), "tools", filter, new Set(), false, true)).toHaveLength(1);
  const wide = cases(260).map((t) => ({ ...t, name: "long".repeat(240) + t.name }));
  expect(split(list(wide), "tools", filter, new Set(), false, true)).toHaveLength(1);
  const unsupported = [...selected, { ...lean, name: "case with spaces" }];
  expect(split(list(unsupported), "tools", filter, new Set(), false, true)).toHaveLength(1);
  const majority = [...selected, ...allLean];
  expect(split(list(majority), "tools", filter, new Set(), false, true)).toHaveLength(1);
  const many = [...selected, ...allLean.slice(0, 200)];
  expect(split(list(many), "tools", filter, new Set(), false, true).map(({ row }) => row.count)).toEqual([231, 231]);
  const reversed: List = (_lane, _expr, i) =>
    response(!i ? selected : i === 1 ? selected.slice(0, 131) : selected.slice(131));
  expect(() => split(reversed, "tools", filter, new Set(), false, true)).toThrow("Lean reader");
});
