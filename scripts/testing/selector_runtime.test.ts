import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";
import { ROOT, testCommands } from "./select_tests.ts";
import {
  cpuSet,
  leanPlan,
  type PhaseOptions,
  phaseEnv,
  proofSchedule,
  runLeanTalia,
  runPhase,
  runPlan,
  withAffinity,
} from "./selector_runtime.ts";
import { cli, fixture, includes, selected, toolFilter } from "./support/helpers.ts";

test("TALIA_CPUS intersects the allowed affinity", () => {
  expect(cpuSet("2-4,7")).toEqual(new Set([2, 3, 4, 7]));
  expect(() => cpuSet("2,broken")).toThrow();
  if (process.platform !== "linux") return;
  const first = readFileSync("/proc/self/status", "utf8").match(/^Cpus_allowed_list:\s*(\d+)/m)?.[1];
  if (!first) throw Error("Missing CPU list");
  const original = process.env.TALIA_CPUS;
  try {
    process.env.TALIA_CPUS = first + ",999999";
    expect(withAffinity(["true"])).toEqual(["taskset", "-c", first, "true"]);
    delete process.env.TALIA_CPUS;
    expect(withAffinity(["true"])).toEqual(["true"]);
  } finally {
    if (original != null) process.env.TALIA_CPUS = original;
    else delete process.env.TALIA_CPUS;
  }
});

test("graph-only changes run Python and propagate failure", async () => {
  const plan = testCommands(selected("tests/fixtures/graphs/jugs-reference.dot"));
  const cmd = ["python3", "-B", "-m", "unittest", "discover", "-s", "tests/python", "-p", "test_jugs_graph.py"];
  expect(plan).toEqual([["Python (test_jugs_graph)", cmd]]);
  const calls: string[][] = [];
  expect(
    await runPlan(plan, false, {
      run: (args) => {
        calls.push(args);
        return [7];
      },
    }),
  ).toBe(7);
  expect(calls).toEqual([cmd]);
});

test("Talia proofs select certificate checks, all proof groups and Lake", () => {
  expect([...proofSchedule().heavy]).toEqual(["ref"]);
  for (const path of ["proofs/Talia.lean", "proofs/Talia/X.lean", "proofs/Talia/Ref/X.lean"]) {
    const units = selected(path);
    includes(units, "certificate:tool_lean", "lean_talia");
    expect(toolFilter(units)).toBe("(test(/^(certificate)::/) & test(/::tool_lean(_[a-z_]+)?::/))");
    const cmds = testCommands(units).map(([, cmd]) => cmd);
    const shards = (group: string, total: number) =>
      Array.from({ length: total }, (_, i) => ["--group", group, "--shard", i + 1 + "/" + total]);
    expect(cmds.filter((cmd) => cmd[2] === "scripts/lean/check_lean_talia.py").map((cmd) => cmd.slice(5))).toEqual([
      ["--group", "base"],
      ...shards("ref", 4),
      ...shards("stage", 2),
      ...shards("flatten", 2),
      ...shards("library", 2),
      ["--group", "trace"],
    ]);
    const [fairness, view, lake, root] = cmds.filter((cmd) => cmd[0] !== "just").slice(-4);
    expect(fairness.slice(2, 4)).toEqual(["scripts/lean/check_lean_fairness.py", "--lean"]);
    expect(view.slice(2, 4)).toEqual(["scripts/lean/check_lean_view.py", "--lean"]);
    expect(basename(lake[0])).toBe("lake");
    expect(lake.slice(1)).toEqual(["-d", "proofs", "build"]);
    expect(root).toEqual([lake[0], "-d", "proofs", "env", "lean", "proofs/Talia.lean"]);
  }
  includes(selected("proofs/Talia/Ref/X.lean"), "generated");
});

test("missing Lean skips only when optional", async () => {
  const before = process.env.TALIA_REQUIRE_TOOLS;
  const calls: string[][] = [];
  try {
    for (const strict of [0, 1]) {
      process.env.TALIA_REQUIRE_TOOLS = String(strict);
      expect(
        await runLeanTalia(testCommands(["lean_talia"]), {
          which: () => null,
          run: (cmd) => {
            calls.push(cmd);
            return [0, ""];
          },
        }),
      ).toBe(strict);
    }
    expect(calls).toEqual([]);
  } finally {
    if (before == null) delete process.env.TALIA_REQUIRE_TOOLS;
    else process.env.TALIA_REQUIRE_TOOLS = before;
  }
});

test.each(["base", "trace"])("Lean failure in %s propagates without cancelling independent work", async (failing) => {
  const calls: string[][] = [],
    groups = testCommands(["lean_talia"]),
    lakes: string[][][] = [];
  const status = await runLeanTalia(groups, {
    which: () => true,
    log: () => {},
    run: (cmd) => {
      calls.push(cmd);
      return [cmd.includes(failing) ? 7 : 0, "ok"];
    },
    lake: (build, root) => {
      lakes.push([build, root]);
      return [0, "done"];
    },
  });
  expect(status).toBe(7);
  expect(lakes).toEqual([groups.slice(-2).map(([, cmd]) => cmd)]);
  expect(calls[0].slice(0, -1)).toEqual([...groups[0][1], "--save-build"]);
  const expected = groups.slice(-4, -2).map(([, cmd]) => cmd);
  const build = calls[0].at(-1);
  if (failing !== "base") {
    const gate = calls.find((cmd) => cmd.includes("--heavy-gate"))?.at(-1);
    if (!build || !gate) throw Error("Missing Lean build or heavy group directory");
    for (const [, cmd] of groups.slice(1, -4)) expected.push([...cmd, "--build", build, "--heavy-gate", gate]);
  }
  expect(
    calls
      .slice(1)
      .map((row) => JSON.stringify(row))
      .sort(),
  ).toEqual(expected.map((row) => JSON.stringify(row)).sort());
});

test("Lean plan is bounded by available CPU and memory", () => {
  for (const [memory, slots, jobs] of [
    [100, 4, 3],
    [45, 2, 3],
    [40, 1, 3],
    [23, 1, 2],
    [10, 1, 1],
  ]) {
    expect(leanPlan(4, 7, { TALIA_LEAN_MEMORY_GIB: String(memory) }, 14)).toEqual([slots, jobs]);
  }
  expect(leanPlan(0, 2, { TALIA_LEAN_MEMORY_GIB: "100" }, 14)).toEqual([1, 2]);
  expect(leanPlan(4, 7, { TALIA_LEAN_JOBS: "9", TALIA_LEAN_HEAVY_SLOTS: "2" }, 14)).toEqual([2, 7]);
});

test("CI emits failures before the next phase and reports Lean usage", async () => {
  const dir = mkdtempSync(join(tmpdir(), "talia-phase-")),
    summary = join(dir, "summary");
  const logs: string[] = [];
  try {
    const result = await runPlan(testCommands(["symbolic_seeds", "lean_talia"]), true, {
      run: () => [7],
      log: (line) => logs.push(line),
      summary,
      lean: (_, options) => {
        expect(options.ci).toBe(true);
        includes(logs, "::error::Symbolic seeds failed (exit 7)");
        return 1;
      },
    });
    expect(result).toBe(7);
    const rows = readFileSync(summary, "utf8").trim().split("\n");
    expect(rows).toHaveLength(2);
    includes(rows[0], "Symbolic seeds | exit 7");
    includes(rows[1], "Lean Talia library | exit 1");
    for (const row of rows) includes(row, "elapsed", "CPU", "RSS");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("no resource usage or CI summary", async () => {
  const logs: string[] = [],
    options: PhaseOptions = { run: () => [0], log: (line) => logs.push(line), summary: "" };
  expect(await runPhase("sample", ["sample"], false, options)).toBe(0);
  expect(logs).toEqual([]);
  expect(await runPhase("sample", ["sample"], true, options)).toBe(0);
  includes(logs[0], "child CPU and RSS unavailable");
});

test("CI phases export absolute TALIA_BIN and TALIA_FUZZ_BIN while local runs leave env unchanged", () => {
  const rel = { TALIA_BIN: "target/ci-release/talia" };
  expect(phaseEnv(rel, false)).toBe(rel);
  expect(phaseEnv({}, true)).toEqual({});
  expect(phaseEnv(rel, true)).toEqual({
    TALIA_BIN: resolve(ROOT, "target/ci-release/talia"),
    TALIA_FUZZ_BIN: resolve(ROOT, "target/ci-release/talia"),
  });
  expect(phaseEnv({ TALIA_BIN: "target/ci-release/talia", TALIA_FUZZ_BIN: "custom/talia" }, true)).toEqual({
    TALIA_BIN: resolve(ROOT, "target/ci-release/talia"),
    TALIA_FUZZ_BIN: resolve(ROOT, "custom/talia"),
  });
});

test("CI extras fetch locked crates before offline runs and reuse absolute TALIA_FUZZ_BIN without rebuilding release", () => {
  const cargoStub = `#!/bin/sh
set -eu
log="$STUB_DIR/cargo.log"
printf '%s|%s\\n' "\${TALIA_FUZZ_BIN:-}" "$*" >> "$log"
if [ "$1" = fetch ]; then
  case "$*" in
    *"--locked --manifest-path tools/talia-fuzz/Cargo.toml"*) touch "$STUB_DIR/fetched-fuzz"; exit 0 ;;
    *"--locked --manifest-path experiments/emitter/Cargo.toml"*) touch "$STUB_DIR/fetched-emitter"; exit 0 ;;
  esac
  exit 11
fi
if [ "$1" = build ]; then exit 12; fi
if [ "$1" = nextest ]; then
  test -f "$STUB_DIR/fetched-fuzz" || exit 13
  case "$*" in *"--target-dir target/talia-fuzz"*) ;; *) exit 14 ;; esac
  case "$*" in *"--release --locked --offline"*) ;; *) exit 15 ;; esac
  exit 0
fi
if [ "$1" = test ]; then
  test -f "$STUB_DIR/fetched-emitter" || exit 16
  case "$*" in *"--release --locked --offline --manifest-path experiments/emitter/Cargo.toml"*) ;; *) exit 17 ;; esac
  exit 0
fi
exit 18
`;
  fixture({ cargo: cargoStub }, (root) => {
    const absBin = resolve(ROOT, "target/ci-release/talia");
    for (const unit of ["fuzz", "emitter"]) {
      const result = cli(["--unit", unit, "--lane", "extras", "--ci", "--run"], {
        PATH: root + ":" + process.env.PATH,
        STUB_DIR: root,
        TALIA_BIN: "target/ci-release/talia",
      });
      expect(result.exitCode, result.stderr.toString() + result.stdout.toString()).toBe(0);
    }
    const lines = readFileSync(join(root, "cargo.log"), "utf8").trim().split("\n");
    expect(lines).toEqual([
      `${absBin}|fetch --locked --manifest-path tools/talia-fuzz/Cargo.toml`,
      `${absBin}|nextest run --release --locked --offline --manifest-path tools/talia-fuzz/Cargo.toml --target-dir target/talia-fuzz --no-fail-fast`,
      `${absBin}|fetch --locked --manifest-path experiments/emitter/Cargo.toml`,
      `${absBin}|test --release --locked --offline --manifest-path experiments/emitter/Cargo.toml`,
    ]);
  });
});
