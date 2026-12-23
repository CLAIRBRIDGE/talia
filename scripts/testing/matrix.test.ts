import { expect, test } from "bun:test";
import {
  exclusiveFilter,
  key,
  listing,
  parallelism,
  rows,
  schedule,
  validateInventory,
  validateTask,
  verifyMatrix,
} from "./matrix.ts";

const testName = "cli::clock_note::a_stop_by_max_millis_has_the_note";
const sample = { binary: "talia::it", name: testName };
const caseOf = (status: string, ignored = false) => ({ ignored, "filter-match": { status } });
const data = (testcases: Record<string, unknown>) => ({
  "test-count": Object.keys(testcases).length,
  "rust-suites": { "talia::it": { "binary-id": "talia::it", status: "listed", testcases } },
});

test("exclusive overrides cover the sweep, clocks and two external checkers", () => {
  const filter = exclusiveFilter();
  expect([...filter.matchAll(/test\(=/g)]).toHaveLength(42);
  expect(filter).toContain("binary_id(talia::it)");
  expect(filter).toContain("binary_id(talia)");
  expect(filter).not.toContain("test(dag_)");
  for (const bad of [
    "",
    "[profile.default]\noverrides=[]",
    "[[profile.default.overrides]]\nthreads-required='num-test-threads'",
  ])
    expect(() => exclusiveFilter(bad)).toThrow();
});

test("wide disk sweeps, the hub and the fairness collection run in an exclusive hooks group", () => {
  const cases = [
    "native::seen_disk::default_ceiling::a_default_run_whose_sweep_needs_more_than_the_budget_still_moves",
    "native::seen_disk::default_ceiling::with_the_switch_off_the_ceiling_is_the_budget_and_a_stop_has_the_old_text",
    "native::seen_disk::oid_after_move::a_hub_at_a_real_memory_limit_stays_under_it",
    "native::value_gc_fairness::a_computed_fair_argument_survives_a_collection_at_every_level",
  ].map((name) => ({ binary: "talia::it", name }));
  const filter = exclusiveFilter();
  const alone = new Set(cases.filter(({ name }) => filter.includes(`test(=${name})`)).map(key));
  const jobs = schedule("hooks", "all()", [sample, ...cases], alone);
  expect(jobs.filter(({ row }) => row.single).map(({ row }) => [row.name, row.count])).toEqual([
    ["hooks exclusive", 4],
  ]);
  expect(jobs.filter(({ row }) => !row.single).map(({ row }) => row.count)).toEqual([1]);
  const ungrouped = schedule("hooks", "all()", [sample, ...cases], alone, 0, undefined, false);
  expect(ungrouped.filter(({ row }) => row.single).map(({ row }) => row.name)).toEqual(cases.map(key));
});

test("only runnable matches count; hook inventory retains filtered and ignored cases", () => {
  const cases = { [testName]: caseOf("matches"), skip: caseOf("mismatch", true), filtered: caseOf("mismatch") };
  const { inventory, matches } = listing(data(cases));
  expect(matches).toEqual([sample]);
  expect(Object.keys(inventory["rust-suites"]["talia::it"].testcases ?? {})).toEqual(Object.keys(cases));
  for (const value of [
    undefined,
    {},
    data({ case: {} }),
    data({ case: caseOf("matches", true) }),
    data({ case: caseOf("bad") }),
    { ...data(cases), "test-count": 1 },
  ])
    expect(() => listing(value)).toThrow();
});
test("one exact case per row with the same name in a different binary left alone", () => {
  const extra = { binary: "talia", name: testName };
  const apalache = { ...sample, name: "apalache::engines_coverage::tool_apalache::recursive" };
  const tasks = schedule("release", "all()", [sample, extra, apalache], new Set([key(sample), key(apalache)]));
  expect(tasks.map(({ row }) => [row.count, row.single, row.jvm])).toEqual([
    [1, false, false],
    [1, true, false],
    [1, true, true],
  ]);
  expect(tasks[1].filter).toBe("binary_id(=talia::it) & test(=" + testName + ")");
  expect(tasks[0].filter).toContain(tasks[1].filter);
  expect(tasks[0].filter).not.toContain("binary_id(=talia)");
  expect(schedule("hooks", "all()", [sample], new Set([key(sample)]))).toHaveLength(1);
  expect(schedule("release", "none()", [], new Set())).toEqual([]);
  const leanReader = { ...sample, name: "generated::reference_agrees" };
  expect(schedule("tools", "all()", [leanReader], new Set())[0].row.lean).toBe(true);
  const unsafe = { ...sample, name: "name) | all()" };
  expect(() => schedule("release", "all()", [unsafe], new Set([key(unsafe)]))).toThrow();
});
test("matrix bounds, totals and row identity fail closed", () => {
  const [{ row }] = schedule("tools", "all()", [sample], new Set([key(sample)]));
  expect(verifyMatrix(JSON.stringify([row]), "1", ["tools"])).toEqual([row]);
  for (const value of [
    null,
    {},
    [row, row],
    [{ ...row, count: 0 }],
    [{ ...row, jvm: "true" }],
    [{ ...row, lane: "default" }],
    [{ ...row, id: "../bad" }],
  ])
    expect(() => rows(JSON.stringify(value), ["tools"])).toThrow();
  expect(() => verifyMatrix(JSON.stringify([row]), "2", ["tools"])).toThrow();
  expect(parallelism("")).toBe(8);
  expect(parallelism("1")).toBe(1);
  expect(parallelism("16")).toBe(16);
  for (const cap of ["0", "17", "auto", "1.5", "01"]) expect(() => parallelism(cap)).toThrow();
});

test("an exclusive task must keep its exact binary and test, and an incomplete release inventory cannot add hook coverage", () => {
  const [task] = schedule("hooks", "all()", [sample], new Set([key(sample)]));
  validateTask(task);
  expect(() => validateTask({ ...task, filter: "all()" })).toThrow();
  expect(() => validateTask({ ...task, filter: task.filter.replace("talia::it", "talia") })).toThrow();
  const second = { binary: "talia::it", name: "cli::clock_note::other" };
  const [grouped] = schedule("hooks", "all()", [sample, second], new Set([key(sample), key(second)]));
  validateTask(grouped);
  expect(() => validateTask({ ...grouped, row: { ...grouped.row, count: 3 } })).toThrow();
  expect(() => validateTask({ ...grouped, filter: "(all()) | (all())" })).toThrow();
  const { inventory } = listing(data({ [testName]: caseOf("matches") }));
  expect(validateInventory({ inventory, count: 1 })).toEqual(inventory);
  for (const invalid of [
    { inventory, count: 2 },
    { inventory, count: 0 },
    { count: 1 },
    { inventory: { "rust-suites": { talia: {} } } },
  ])
    expect(() => validateInventory(invalid)).toThrow();
});

test("new ordinary partition rows must be complete and consistent within each lane", () => {
  for (const lane of ["release", "tools", "default"] as const) {
    const group = [1, 2].map((shard) => schedule(lane, "all()", [sample], new Set(), shard, 2)[0].row);
    const verify = (matrix: typeof group) => verifyMatrix(JSON.stringify(matrix), String(matrix.length), [lane]);
    expect(verify(group)).toEqual(group);
    if (lane === "release") {
      const quad = [1, 2, 3, 4].map((shard) => schedule(lane, "all()", [sample], new Set(), shard, 4)[0].row);
      expect(verify(quad)).toEqual(quad);
    }
    const [a, b] = group;
    for (const bad of [
      [a],
      [a, { ...b, shard: 1 }],
      [a, { ...b, shard: 0 }],
      [a, { ...b, parts: 3 }],
      [a, { ...b, parts: undefined }],
      [a, { ...b, parts: 2.5 }],
      [a, { ...b, single: true }],
      [a, { ...b, name: lane + " 2/3" }],
      [a, { ...b, shard: 0, parts: undefined }],
    ])
      expect(() => verify(bad)).toThrow();
  }
});
