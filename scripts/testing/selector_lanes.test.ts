import { expect, test } from "bun:test";
import { join } from "node:path";
import { laneCommands, laneFor, ROOT, testCommands } from "./select_tests.ts";
import { argsFor, ciFilters } from "./suite.ts";
import { cli, fixture, includes } from "./support/helpers.ts";

test("Workbench runs all checks locally and only the CLI fixtures in the CI builder", () => {
  expect(testCommands(["serve_ui"]).map(([, cmd]) => cmd)).toEqual([["just", "test-serve-ui"]]);
  const tasks = testCommands(["serve_ui"], { ci: true });
  for (const lane of ["local", "extras"])
    expect(laneCommands(tasks, lane).map(([, cmd]) => cmd)).toEqual([["just", "test-serve-ui-fixtures"]]);
});

test("manual shards partition the same default suite", () => {
  const plan = testCommands(["all"]);
  expect(plan).toHaveLength(1);
  const cmd = plan[0][1],
    split = cmd.indexOf("--no-fail-fast");
  expect(cmd.slice(split)).toEqual(["--no-fail-fast", "-E", "all()"]);
  expect(ciFilters(["all"]).get("default")).toBe(cmd.at(-1) ?? "");
  for (const shard of [1, 2])
    expect(argsFor("default", "all()", shard)).toEqual([
      "--profile",
      "default",
      "-E",
      "all()",
      "--partition",
      "hash:" + shard + "/2",
    ]);
});

test("lanes partition commands after cross-tool reader selection", () => {
  const plan = testCommands(
    [
      "all",
      "cli:tool_z3",
      "emitter",
      "emitter_rules",
      "lean_talia",
      "python:test_jugs_graph",
      "report_models",
      "symbolic_seeds",
      "fuzz",
      "serve_ui",
    ],
    { ci: true },
  );
  expect(laneCommands(plan, null)).toBe(plan);
  const lanes = Object.fromEntries(
    ["default", "tools", "extras", "proofs", "seeds", "reports"].map((k) => [k, laneCommands(plan, k)]),
  );
  expect(
    Object.values(lanes)
      .flat()
      .map((row) => JSON.stringify(row))
      .sort(),
  ).toEqual(plan.map((row) => JSON.stringify(row)).sort());
  expect(laneCommands(plan, "local")).toEqual(plan.filter((pair) => !lanes.proofs.includes(pair)));
  expect(lanes.seeds.map(([name]) => name)).toEqual(["Symbolic seeds"]);
  expect(lanes.reports.map(([name]) => name)).toEqual(["Report models and mutations"]);
  expect(lanes.extras.map(([name]) => name)).toEqual([
    "Emitter Rust dependencies",
    "Emitter Rust tests",
    "Fuzz harness dependencies",
    "Fuzz harness tests",
    "Workbench fixtures",
    "Python (test_jugs_graph)",
  ]);
  expect(lanes.proofs).toEqual(testCommands(["emitter_rules", "lean_talia"]));
  includes(lanes.default[0][1].at(-1), " - test(");
  includes(lanes.tools[0][1].at(-1), "cli::stops::leftovers::a_stopped_talia_ends_its_z3_child_and_nothing_is_left");
});

test("archive replay preserves profiles and filters", () => {
  const plan = testCommands(["tutorial_models"], { ci: true }),
    archive = join(ROOT, "a folder", "suite.tar.zst");
  expect(plan.map(([label]) => laneFor(label))).toEqual(["default", "tools"]);
  for (const [label, cmd] of plan) {
    expect(laneCommands(plan, laneFor(label), archive)).toEqual([
      [
        label,
        [
          "cargo",
          "nextest",
          "run",
          "--archive-file",
          archive,
          "--workspace-remap",
          ROOT,
          "--extract-to",
          ROOT,
          "--extract-overwrite",
          ...cmd.slice(cmd.indexOf("--no-fail-fast")),
        ],
      ],
    ]);
  }
});

test("archive CLI selects only tools", () => {
  fixture({ cargo: '#!/bin/sh\nprintf "%s\\n" "$@"\n' }, (root) => {
    const args = ["--unit", "tutorial_models", "--lane", "tools", "--archive", "suite.tar.zst", "--ci", "--run"];
    const result = cli(args, { PATH: root + ":" + process.env.PATH });
    expect(result.exitCode).toBe(0);
    const lines = result.stdout.toString().split("\n");
    expect(lines.filter((line) => line === "nextest")).toHaveLength(1);
    expect(lines.slice(lines.indexOf("--archive-file") + 1, lines.indexOf("--archive-file") + 2)).toEqual([
      join(ROOT, "suite.tar.zst"),
    ]);
    includes(lines, "--no-fail-fast", "--profile", "full", "-E");
    includes(
      lines.find((line) => line.startsWith("test(")),
      "tool_lean",
    );
  });
});

test("archive CLI rejects empty and non-nextest lanes", () => {
  for (const args of [[], ["--lane", "extras"], ["--lane", "tools"]]) {
    const result = cli(["--unit", "all", "--archive", "suite", ...args]);
    expect(result.exitCode).toBe(2);
    includes(result.stderr.toString(), "archive");
  }
});
