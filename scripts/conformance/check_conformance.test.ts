import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { checkSupplement } from "../release/provenance.ts";
import {
  formatFailureTail,
  hostInfo,
  mergeSlices,
  ROOT,
  runStages,
  type Stage,
  SUPPLEMENT_SLICES,
  selectSlice,
  stageDependencies,
  steps,
} from "./check_conformance.ts";

test("profiles isolate rust tests and discover all python modules", () => {
  for (const profile of ["fast", "expanded", "release"] as const) {
    const commands = new Map(steps(profile, "out", "java", "lean", "jar", "python3"));
    expect(commands.get("ci-scripts")).toEqual(["bun", "scripts/ci/test_scripts.ts"]);
    expect(commands.get("rust")).toEqual([
      "cargo",
      "nextest",
      "run",
      "--release",
      "--locked",
      "--offline",
      "--profile",
      "full",
    ]);
    expect(commands.get("tooling")).toEqual(["python3", "-B", "-m", "unittest", "discover", "-s", "tests/python"]);
  }
  const supplement = new Map(steps("release-supplement", "out", "java", "lean", "jar", "python3"));
  expect(supplement.has("rust")).toBe(false);
  expect(supplement.get("symbolic-differential")).toContain("1500");
  const noBuild = new Map(steps("release-supplement", "out", "java", "lean", "jar", "python3", true));
  expect(noBuild.get("native-differential")).toContain("--no-build");
  expect(noBuild.get("symbolic-differential")).toContain("--no-build");
  expect(noBuild.get("build")).toContain("--no-build");
});

test("planned python options exist on each real CLI", () => {
  const dir = mkdtempSync(join(tmpdir(), "talia-conformance-opts-"));
  try {
    for (const [name, command] of steps("release", dir, "java", "lean")) {
      const pyIndex = command.findIndex((arg) => arg.endsWith(".py"));
      if (pyIndex < 1) continue;
      const options = command.slice(pyIndex + 1).filter((arg) => arg.startsWith("--"));
      if (!options.length) continue;
      const result = Bun.spawnSync([...command.slice(0, pyIndex + 1), "--help"], { cwd: ROOT });
      expect(result.exitCode, `${name}: ${result.stderr.toString()}`).toBe(0);
      const stdout = result.stdout.toString();
      for (const option of options) {
        expect(stdout, `${name}: unsupported planned option ${option}`).toContain(option);
      }
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("stage dependencies preserve build, rust, and data edges", () => {
  const names = steps("release-supplement", "out", "java", "lean").map(([name]) => name);
  const deps = stageDependencies(names);
  expect([...(deps.get("build") ?? [])]).toEqual([]);
  expect(deps.get("binary")?.has("build")).toBe(true);
  expect(deps.get("syntax")?.has("corpus")).toBe(true);
  expect(deps.get("observed-proof")?.has("semantics")).toBe(true);
  expect(deps.get("scalar-certification")?.has("pilot-tests")).toBe(true);
  expect(deps.get("scalar-graphs")?.has("scalar-certification")).toBe(true);
  expect(deps.get("backend-faults")?.has("build")).toBe(true);

  const releaseNames = steps("release", "out", "java", "lean").map(([name]) => name);
  const releaseDeps = stageDependencies(releaseNames);
  expect([...(releaseDeps.get("rust") ?? [])]).toEqual([]);
  expect(releaseDeps.get("build")?.has("rust")).toBe(true);
});

test("hostInfo matches provenance platform strings", () => {
  expect(hostInfo("linux", "x64")).toEqual({ system: "Linux", machine: "x86_64" });
  expect(hostInfo("linux", "arm64")).toEqual({ system: "Linux", machine: "aarch64" });
  expect(hostInfo("darwin", "arm64")).toEqual({ system: "Darwin", machine: "arm64" });
});

test("runStages runs independent stages in parallel, keeps canonical profile order, and dumps failure logs", async () => {
  const dir = mkdtempSync(join(tmpdir(), "talia-conformance-run-"));
  try {
    const outOk = join(dir, "nested/artifacts/ok");
    const selected: Stage[] = [
      ["corpus", ["true"]],
      ["syntax", ["true"]],
      ["semantics", ["true"]],
      ["observed-proof", ["true"]],
      ["build", ["true"]],
    ];
    let active = 0;
    let maxActive = 0;
    const finished: string[] = [];
    const ok = await runStages({
      profile: "release-supplement",
      selected,
      out: outOk,
      java: "java",
      jar: "jar",
      jobs: 4,
      hashSource: () => ({ a: "1" }),
      host: { system: "Linux", machine: "x86_64" },
      logOut: () => {},
      logErr: () => {},
      runner: async (name, _cmd, logPath) => {
        active++;
        maxActive = Math.max(maxActive, active);
        await Bun.sleep(name === "build" ? 5 : 25);
        writeFileSync(logPath, `${name} ok\n`);
        finished.push(name);
        active--;
        return { returncode: 0, reason: null, seconds: 0.02 };
      },
    });
    expect(ok.passed).toBe(true);
    expect(maxActive).toBeGreaterThanOrEqual(2);
    expect(finished.indexOf("build")).toBeLessThan(finished.indexOf("corpus"));
    expect(finished.indexOf("corpus")).toBeLessThan(finished.indexOf("syntax"));
    expect(finished.indexOf("semantics")).toBeLessThan(finished.indexOf("observed-proof"));
    const report = JSON.parse(readFileSync(ok.reportPath, "utf8"));
    expect(report.steps.map((s: { name: string }) => s.name)).toEqual([
      "corpus",
      "syntax",
      "semantics",
      "observed-proof",
      "build",
    ]);
    expect(report.unrun).toEqual([]);
    expect(report.inputs_unchanged).toBe(true);

    const outFail = join(dir, "fail");
    const errLines: string[] = [];
    const failed = await runStages({
      profile: "release-supplement",
      selected: [
        ["build", ["true"]],
        ["corpus", ["false"]],
        ["syntax", ["true"]],
      ],
      out: outFail,
      java: "java",
      jar: "jar",
      jobs: 2,
      hashSource: () => ({ a: "1" }),
      logOut: () => {},
      logErr: (line) => errLines.push(line),
      runner: async (name, _cmd, logPath) => {
        if (name === "corpus") {
          writeFileSync(logPath, "line 1\nFAIL: concrete root cause here\n");
          return { returncode: 1, reason: null, seconds: 0.1 };
        }
        writeFileSync(logPath, "ok\n");
        return { returncode: 0, reason: null, seconds: 0.05 };
      },
    });
    expect(failed.passed).toBe(false);
    expect(errLines.join("\n")).toContain("FAIL: concrete root cause here");
    expect(formatFailureTail("corpus", join(outFail, "corpus.log"), 1)).toContain("FAIL: concrete root cause here");
    const failReport = JSON.parse(readFileSync(failed.reportPath, "utf8"));
    expect(failReport.unrun).toEqual(["syntax"]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("supplement slices partition release-supplement cleanly and merge into a provenance-valid profile", async () => {
  const all = steps("release-supplement", "out", "java", "lean", "jar", "python3");
  const allNames = all.map(([name]) => name);
  const seen: string[] = [];
  for (const sliceName of Object.keys(SUPPLEMENT_SLICES)) {
    const sliced = selectSlice(all, sliceName);
    expect(sliced.length).toBeGreaterThan(0);
    seen.push(...sliced.map(([name]) => name));
  }
  expect(new Set(seen).size).toBe(allNames.length);
  expect([...seen].sort()).toEqual([...allNames].sort());

  const dir = mkdtempSync(join(tmpdir(), "talia-conformance-merge-"));
  try {
    const slicesRoot = join(dir, "slices");
    const sliceDirs: string[] = [];
    for (const sliceName of Object.keys(SUPPLEMENT_SLICES)) {
      const sliceOut = join(slicesRoot, sliceName);
      sliceDirs.push(sliceOut);
      const result = await runStages({
        profile: "release-supplement",
        selected: selectSlice(all, sliceName),
        out: sliceOut,
        java: "java",
        jar: "jar",
        jobs: 2,
        hashSource: () => ({ "src/lib.rs": "abc" }),
        host: { system: "Linux", machine: "aarch64" },
        logOut: () => {},
        logErr: () => {},
        runner: async (name, _cmd, logPath) => {
          writeFileSync(logPath, `${name} ok\n`);
          return { returncode: 0, reason: null, seconds: 0.1 };
        },
      });
      expect(result.passed).toBe(true);
    }

    const mergedOut = join(dir, "merged/conformance");
    const mergedReport = mergeSlices({
      profile: "release-supplement",
      sliceDirs,
      out: mergedOut,
      expectedStageNames: allNames,
    });
    expect(checkSupplement(mergedReport, "linux-arm64")).toMatch(/^[a-f0-9]{64}$/);
    expect(readFileSync(join(mergedOut, "backend-faults.log"), "utf8")).toContain("backend-faults ok");

    // Reject missing slice
    expect(() =>
      mergeSlices({
        profile: "release-supplement",
        sliceDirs: sliceDirs.slice(0, -1),
        out: join(dir, "missing-out"),
        expectedStageNames: allNames,
      }),
    ).toThrow("Merged stages mismatch");

    // Reject mismatched source hash
    const tampered = join(sliceDirs[0], "profile.json");
    const json = JSON.parse(readFileSync(tampered, "utf8"));
    json.input_sha256["src/lib.rs"] = "different";
    writeFileSync(tampered, JSON.stringify(json));
    expect(() =>
      mergeSlices({
        profile: "release-supplement",
        sliceDirs,
        out: join(dir, "tampered-out"),
        expectedStageNames: allNames,
      }),
    ).toThrow("source input hashes differ");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("mergeSlices selects the highest attempt per slice so rerun-failed merges cleanly", async () => {
  const all = steps("release-supplement", "out", "java", "lean", "jar", "python3");
  const allNames = all.map(([name]) => name);
  const dir = mkdtempSync(join(tmpdir(), "talia-conformance-rerun-"));
  try {
    const slicesRoot = join(dir, "slices");
    const dirs: string[] = [];
    for (const sliceName of Object.keys(SUPPLEMENT_SLICES)) {
      const attempt1 = join(slicesRoot, `conformance-slice-${sliceName}-linux-arm64-1`);
      dirs.push(attempt1);
      const isRetried = sliceName === "symbolic-differential";
      await runStages({
        profile: "release-supplement",
        selected: selectSlice(all, sliceName),
        out: attempt1,
        java: "java",
        jar: "jar",
        jobs: 1,
        hashSource: () => ({ "src/lib.rs": "abc" }),
        host: { system: "Linux", machine: "aarch64" },
        logOut: () => {},
        logErr: () => {},
        runner: async (name, _cmd, logPath) => {
          writeFileSync(logPath, isRetried ? `${name} timed out\n` : `${name} ok\n`);
          return { returncode: isRetried ? 1 : 0, reason: null, seconds: 0.1 };
        },
      });
      if (isRetried) {
        const attempt2 = join(slicesRoot, `conformance-slice-${sliceName}-linux-arm64-2`);
        dirs.push(attempt2);
        await runStages({
          profile: "release-supplement",
          selected: selectSlice(all, sliceName),
          out: attempt2,
          java: "java",
          jar: "jar",
          jobs: 1,
          hashSource: () => ({ "src/lib.rs": "abc" }),
          host: { system: "Linux", machine: "aarch64" },
          logOut: () => {},
          logErr: () => {},
          runner: async (name, _cmd, logPath) => {
            writeFileSync(logPath, `${name} passed on attempt 2\n`);
            return { returncode: 0, reason: null, seconds: 0.1 };
          },
        });
      }
    }
    const mergedOut = join(dir, "merged");
    const mergedReport = mergeSlices({
      profile: "release-supplement",
      sliceDirs: dirs,
      out: mergedOut,
      expectedStageNames: allNames,
    });
    expect(checkSupplement(mergedReport, "linux-arm64")).toMatch(/^[a-f0-9]{64}$/);
    expect(readFileSync(join(mergedOut, "symbolic-differential.log"), "utf8")).toContain("passed on attempt 2");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
