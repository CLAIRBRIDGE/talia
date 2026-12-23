import { expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { key, type Match, schedule } from "./matrix.ts";
import {
  argsFor,
  ciFilters,
  ciRustTasks,
  gateFilter,
  gateRows,
  payloadDigest,
  replayId,
  split,
  workers,
} from "./suite.ts";

const normal = { binary: "talia", name: "serve::ordinary" };
const solo = { binary: "talia::it", name: "cli::clock_note::a_stop_by_max_millis_has_the_note" };
const all = [normal, solo],
  alone = new Set([key(solo)]);
const response = (matches: Match[]) => ({ matches, inventory: { "rust-suites": {} } });
test("qualification distributes one full release inventory, including Lean, JVM and exclusive cases", () => {
  const ordinary = Array.from({ length: 1600 }, (_, i) => ({ ...normal, name: "plain::case" + i }));
  ordinary[0].name = "example::tool_lean::proof";
  ordinary[1].name = "example::tool_tlc::trace";
  const tasks = gateRows(
    (mode, filter, shard, parts = 2) => {
      expect(mode).toBe("release");
      if (filter === "all()") return response([...ordinary, solo]);
      expect(filter).toStartWith("(all()) - ");
      return response(shard ? ordinary.filter((_, i) => i % parts === shard - 1) : ordinary);
    },
    "release",
    alone,
    undefined,
    { QUALIFY: "true", GATE_PLATFORM: "linux-arm64", ISOLATE: "true" },
  );
  expect(tasks.map(({ row: r }) => [r.count, r.single, r.lean, r.jvm])).toEqual([
    [400, false, true, false],
    [400, false, false, true],
    [400, false, false, false],
    [400, false, false, false],
    [1, true, false, false],
  ]);
  for (const { row, filter } of tasks)
    expect(argsFor("release", filter, row.shard, row.parts).slice(0, 2)).toEqual(["--profile", "full"]);
});

test("qualification tests the hooks delta and checks the hooked binary, with no diagnostic exclusions", () => {
  const inputs = { QUALIFY: "true", GATE_PLATFORM: "macos-arm64" };
  const hooks = "test(=example::tool_lean::hook)";
  const cases = [
    { ...normal, name: "example::tool_lean::hook" },
    { ...normal, name: "cli::build_identity::features" },
  ];
  const [task] = gateRows(() => response(cases), "hooks", alone, hooks, inputs);
  expect(task.filter).toBe("(" + hooks + ") | test(/^cli::build_identity::/)");
  expect(task.row.lean).toBe(true);
  expect(task.row.count).toBe(2);
  for (const empty of [undefined, "", "none()"])
    expect(() => gateRows(() => response(cases), "hooks", alone, empty, inputs)).toThrow("hook-only");
  for (const mode of ["release", "hooks"] as const) {
    const run = (patch: NodeJS.ProcessEnv) =>
      gateRows(() => response(cases), mode, alone, hooks, { ...inputs, ...patch });
    for (const invalid of [
      { FILTER: "all()" },
      { TALIA_GATE_FAILURES: "{}" },
      { GATE_PLATFORM: "linux-x64" },
      { GATE_PLATFORM: "" },
    ])
      expect(() => run(invalid)).toThrow("unfiltered ARM");
    expect(() => gateRows(() => response([]), mode, alone, hooks, inputs)).toThrow("Empty qualification");
    expect(run({ QUALIFY: "false" })[0].filter).toContain("not test(");
  }
});

test("hash partitions cover the original filtered inventory exactly", () => {
  const tasks = split(
    (_lane, _filter, shard) => response(shard ? [all[shard - 1]] : all),
    "default",
    "all()",
    alone,
    true,
  );
  expect(tasks.map(({ row }) => [row.shard, row.single, row.count])).toEqual([
    [1, false, 1],
    [2, true, 1],
  ]);
  for (const shard of [1, 2])
    expect(argsFor("default", "all()", shard)).toEqual([
      "--profile",
      "default",
      "-E",
      "all()",
      "--partition",
      "hash:" + shard + "/2",
    ]);
  for (const bad of [[normal], []])
    expect(() =>
      split((_lane, _filter, shard) => response(shard ? bad : all), "default", "all()", alone, true),
    ).toThrow();
});
test("ordinary and exclusive rows preserve the original expression and coverage", () => {
  const filter = "test(cli) | test(serve)";
  const [rest, exact] = split((_lane, expr) => response(expr === filter ? all : [normal]), "release", filter, alone);
  expect(rest.filter).toStartWith("(" + filter + ") - ");
  expect(rest.filter).toContain(exact.filter);
  expect(argsFor("release", exact.filter, 0)).toEqual(["--profile", "full", "-E", exact.filter]);
  for (const bad of [[], [solo], all])
    expect(() => split((_lane, expr) => response(expr === filter ? all : bad), "release", filter, alone)).toThrow();
  const [inline] = split(() => response(all), "default", filter, new Set());
  expect(inline.filter).toBe(filter);
  expect(inline.row.count).toBe(2);
});
test("tool readers have one owner; release and hooks keep their own profiles and user filter", () => {
  const filters = ciFilters(["all", "cli:tool_z3"]);
  expect(filters.get("default")).toEndWith(" - (" + filters.get("tools") + ")");
  expect(filters.get("tools")).toContain("cli::stops::leftovers");
  expect(gateFilter("")).toContain("tool_lean");
  expect(gateFilter("")).toContain("test(=generated::reference_agrees)");
  const filter = "test(a) | test(b)";
  expect(gateFilter(filter, "none()")).toBe(
    "(" + gateFilter(filter) + ") & ((none()) | test(/^cli::build_identity::/))",
  );
});
test("a single isolated test gets the entire machine; preserve ordinary workers and the CI JVM ceiling", () => {
  const [{ row }] = schedule("tools", "all()", [solo], alone);
  expect(workers(row, 32)).toBe(1);
  expect(workers({ ...row, single: false }, 32)).toBe(32);
  expect(workers({ ...row, single: false, jvm: true }, 32)).toBe(16);
  expect(workers({ ...row, single: false, jvm: true }, 4)).toBe(4);
  expect(workers({ ...row, lane: "release", single: false, jvm: true }, 32)).toBe(32);
});

test("ordinary rows reject reduced filters, altered partitions or a switched archive before replay", async () => {
  const dir = mkdtempSync(join(tmpdir(), "plan-"));
  try {
    writeFileSync(join(dir, "tests.tar.zst"), "fixture");
    writeFileSync(join(dir, "cargo-nextest"), "runner");
    const [task] = schedule("default", "all()", [...all, { ...normal, name: "cli::ordinary" }], new Set(), 1);
    const digest = await payloadDigest(dir, task.row.lane);
    const id = replayId(task, digest);
    task.row.id = id;
    expect(replayId(task, digest)).toBe(id);
    expect(replayId({ ...task, filter: "binary_id(=talia::it) & test(=cli::ordinary)" }, digest)).not.toBe(id);
    for (const patch of [{ shard: 2 }, { count: 1 }, { lane: "tools" as const }, { single: true }]) {
      expect(replayId({ ...task, row: { ...task.row, ...patch } }, digest)).not.toBe(id);
    }
    writeFileSync(join(dir, "tests.tar.zst"), "changed");
    expect(replayId(task, await payloadDigest(dir, task.row.lane))).not.toBe(id);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("automatic default shards are reserved for default-only work and disappear on one worker", () => {
  const defaults = Array.from({ length: 1024 }, (_, i) => ({ ...normal, name: "plain::case" + i }));
  const list = (lane: string, _filter: string, shard = 0) =>
    response(lane === "tools" ? [normal] : shard ? defaults.filter((_, i) => i % 2 === shard - 1) : defaults);
  const small = new Map([["default", "all()"]] as const);
  const mixed = new Map([
    ["default", "all()"],
    ["tools", "all()"],
  ] as const);
  const plan = (isolate = true, cap = 8) =>
    ciRustTasks(list, small, new Set(), false, isolate, cap).map((t) => t.row.shard);
  expect(plan()).toEqual([1, 2]);
  expect(plan(false)).toEqual([0]);
  expect(plan(true, 1)).toEqual([0]);
  expect(ciRustTasks(list, mixed, new Set(), false, true, 8).map((t) => [t.row.lane, t.row.shard])).toEqual([
    ["default", 0],
    ["tools", 0],
  ]);
});
