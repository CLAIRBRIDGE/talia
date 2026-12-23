import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { evaluate } from "../../scripts/ci/expressions.ts";
import { type Jobs, verifyGate } from "../../scripts/ci/result.ts";
import { gateMatrix } from "../../scripts/ci/runners.ts";
import { key, type Match } from "../../scripts/testing/matrix.ts";
import { gateRows } from "../../scripts/testing/suite.ts";

const ordinary = { binary: "talia", name: "storage::ordinary" };
const other = { binary: "talia::it", name: "storage::ordinary" };
const clock = { binary: "talia::it", name: "cli::clock" };
const arm = "linux-arm64",
  mac = "macos-arm64";
const exact = (platform: string, lane: string, value: Match) => ({ platform, lane, ...value });
const focus = JSON.stringify({
  version: 1,
  tests: [exact(arm, "release", ordinary), exact(arm, "release", clock), exact(mac, "hooks", other)],
});
const listing = (matches: Match[]) => ({ matches, inventory: { "rust-suites": {} } });
const fixture = (platform: string) => ({ TALIA_GATE_FAILURES: focus, GATE_PLATFORM: platform });
const isolated = new Set([key(clock)]);
const release = gateRows(
  (_lane, filter) => listing(filter.includes("cli::clock") ? [ordinary, clock] : [ordinary]),
  "release",
  isolated,
  undefined,
  fixture(arm),
);
const hooks = gateRows(() => listing([other]), "hooks", isolated, "test(=storage::ordinary)", fixture(mac));

test("the diagnostic is exact across two platform profiles and preserves isolated tests", () => {
  expect(gateMatrix("non-local", focus).include.map((x) => [x.platform, x.hooks])).toEqual([
    [arm, false],
    [mac, true],
  ]);
  for (const scope of ["all", arm, "linux-x64"]) expect(() => gateMatrix(scope, focus)).toThrow();
  expect(() => gateMatrix("non-local", focus, "all()")).toThrow();
  expect(() => gateMatrix("non-local", "", "none()")).toThrow("Missing diagnostic");
  expect(gateMatrix("non-local", focus, "none()")).toEqual(gateMatrix("non-local", focus));
  expect(() => gateRows(() => listing([]), "release", isolated, undefined, { FILTER: "none()" })).toThrow(
    "Missing diagnostic",
  );
  for (const invalid of [" ", "{}", "[]", "{", "invalid"]) expect(() => gateMatrix("non-local", invalid)).toThrow();
  expect(release.map((t) => [t.row.single, t.row.count])).toEqual([
    [false, 1],
    [true, 1],
  ]);
  expect(release[1].filter).toBe("binary_id(=talia::it) & test(=cli::clock)");
  expect(hooks[0].filter).toContain("binary_id(=talia::it) & test(=storage::ordinary)");
  expect(hooks[0].filter).not.toContain("test(/^cli::build_identity::/)");
  const noList = () => {
    throw Error("listed an empty lane");
  };
  expect(gateRows(noList, "hooks", isolated, "all()", fixture(arm))).toEqual([]);
  expect(gateRows(noList, "release", isolated, undefined, fixture(mac))).toEqual([]);
  for (const bad of [[], [clock], [other, clock], [clock, clock], [ordinary, other, clock]])
    expect(() => gateRows(() => listing(bad), "release", isolated, undefined, fixture(arm))).toThrow();
});

function build(tasks: typeof release, suite: string) {
  const rows = tasks.map((t) => t.row);
  return {
    result: "success",
    outputs: { matrix: JSON.stringify(rows), total: String(rows.reduce((n, row) => n + row.count, 0)), suite },
  };
}
test("a focused result rejects both skipped required work and an unexpected hooks build", () => {
  const skipped = { result: "skipped" };
  const passed = { result: "success" };
  const jobs: Jobs = { gate: build(release, "1"), release: passed, hooks: skipped, featured: skipped };
  expect(verifyGate(jobs, false, focus, arm)).toBe(2);
  expect(() => verifyGate(jobs, false)).toThrow();
  expect(() => verifyGate(jobs, false, focus, arm, false)).toThrow("isolation");
  for (const field of ["inventory", "z3_artifact"])
    expect(() =>
      verifyGate(
        { ...jobs, gate: { ...jobs.gate, outputs: { ...jobs.gate.outputs, [field]: "112" } } },
        false,
        focus,
        arm,
      ),
    ).toThrow("Spurious");
  for (const change of [
    { name: "talia wrong::case", single: true, selected: undefined },
    { lean: true },
    { selected: ["talia wrong::test"] },
    { selected: undefined },
    { label: "**markup**" },
    { selected: [key(clock)] },
  ]) {
    const first = { ...release[0], row: { ...release[0].row, ...change } };
    expect(() => verifyGate({ ...jobs, gate: build([first, release[1]], "1") }, false, focus, arm)).toThrow();
  }
  const both = gateRows(() => listing([ordinary, clock]), "release", new Set(), undefined, fixture(arm));
  expect(both).toHaveLength(1);
  expect(both[0].row.count).toBe(2);
  expect(verifyGate({ ...jobs, gate: build(both, "1") }, false, focus, arm, false)).toBe(1);
  const invalid: Jobs[] = [
    { gate: build(release.slice(1), "1") },
    { hooks: passed },
    { featured: passed },
    { release: skipped },
    { release: { result: "cancelled" } },
  ];
  for (const bad of invalid) expect(() => verifyGate({ ...jobs, ...bad }, false, focus, arm)).toThrow();
  const empty = build([], "");
  const onlyHooks: Jobs = {
    gate: { ...empty, outputs: { ...empty.outputs, inventory: "2" } },
    release: skipped,
    hooks: build(hooks, "3"),
    featured: passed,
  };
  expect(verifyGate(onlyHooks, false, focus, mac)).toBe(1);
  expect(() => verifyGate({ ...onlyHooks, gate: empty }, false, focus, mac)).toThrow("inventory");
  expect(() => verifyGate(onlyHooks, true, focus, mac)).toThrow();
});

type Job = {
  "runs-on": string;
  "timeout-minutes": string;
  if: string;
  with: Record<string, string>;
  steps: { id?: string; if?: string; env?: Record<string, string>; with?: Record<string, string> }[];
};
function workflow(name: string) {
  return Bun.YAML.parse(readFileSync(".github/workflows/" + name + ".yml", "utf8")) as {
    "run-name": string;
    jobs: Record<string, Job>;
  };
}
test("Release qualification keeps case names out of titles, passes input as data and omits unused hooks work", () => {
  const parent = workflow("gate"),
    { jobs } = workflow("gate-platform");
  const inputs = { focus, provider: "blacksmith", filter: "", platforms: "non-local" };
  const title = evaluate(parent["run-name"], { inputs });
  expect(title).toStartWith("Release qualification · Diagnostic tests on ");
  expect(title).not.toContain("ordinary");
  expect(parent.jobs.plan.steps.find((s) => s.id === "route")?.env?.TALIA_GATE_FAILURES).toBe(
    "$" + "{{ inputs.focus }}",
  );
  for (const job of [jobs.release, jobs.featured])
    for (const count of [1, 2]) {
      const route = {
        inputs: { mode: "blacksmith", burst: "large", single: "small", focus },
        github: { event: { repository: { name: "repo" } } },
        matrix: { single: false, count },
      };
      expect(evaluate(job["runs-on"], route)).toBe(count === 1 ? "small" : "large");
      expect(evaluate(job["timeout-minutes"], route)).toBe(count === 1 ? "30" : "360");
      expect(evaluate(job.steps.at(-1)?.with?.["z3-source"] ?? "", route)).toBe(String(count !== 1));
    }
  for (const matrix of gateMatrix("non-local", focus).include) {
    const caller = { inputs: { ...inputs, filter: "none()" }, matrix };
    const child = {
      inputs: {
        filter: evaluate(parent.jobs.gate.with.filter, caller),
        platform: matrix.platform,
        focus: evaluate(parent.jobs.gate.with.focus, caller),
        hooks: evaluate(parent.jobs.gate.with.hooks, caller) === "true",
      },
    };
    expect(evaluate(jobs.result.steps.find((step) => step.env?.GATE_PLATFORM)?.env?.FILTERED ?? "", child)).toBe(
      "false",
    );
    const enabled = String(matrix.platform === mac);
    expect(evaluate(jobs.hooks.if, child)).toBe(enabled);
    expect(evaluate(jobs.gate.steps.find((s) => s.id === "inventory")?.if ?? "", child)).toBe(enabled);
    for (const step of [
      jobs.gate.steps.find((s) => s.id === "schedule"),
      jobs.hooks.steps.find((s) => s.id === "schedule"),
      jobs.result.steps.find((step) => step.env?.GATE_PLATFORM),
    ]) {
      expect(evaluate(step?.env?.TALIA_GATE_FAILURES ?? "", child)).toBe(focus);
      expect(evaluate(step?.env?.GATE_PLATFORM ?? "", child)).toBe(matrix.platform);
    }
  }
});
