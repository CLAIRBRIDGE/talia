import { afterEach, beforeEach, expect, test } from "bun:test";
import { chmodSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const root = join(import.meta.dir, "../..");
const read = (path: string) => readFileSync(join(root, path), "utf8");

type CargoProfile = {
  inherits?: string;
  "opt-level"?: number | string;
  "codegen-units"?: number;
  incremental?: boolean;
  lto?: boolean | string;
  panic?: string;
  debug?: boolean | number | string;
  package?: Record<string, CargoProfile>;
};

type CargoManifest = {
  profile: Record<string, CargoProfile>;
};

type Step = {
  name?: string;
  id?: string;
  uses?: string;
  run?: string;
  shell?: string;
  env?: Record<string, string>;
};

type Job = {
  steps: Step[];
};

type Workflow = {
  jobs: Record<string, Job>;
};

function parseWorkflow(name: string) {
  return (Bun.YAML.parse(read(`.github/workflows/${name}.yml`)) as Workflow).jobs;
}

function recipeBody(name: string) {
  const lines = read("justfile").split("\n");
  const header = new RegExp(`^${name}(?:\\s.*)?\\s*:`);
  const start = lines.findIndex((line) => header.test(line));
  expect(start, `recipe ${name}`).toBeGreaterThanOrEqual(0);
  const body: string[] = [];
  for (let i = start + 1; i < lines.length; i++) {
    const line = lines[i];
    if (line === "" || line.startsWith("    ")) body.push(line.replace(/^ {4}/, ""));
    else break;
  }
  return body.join("\n").trim();
}

let dir: string;
beforeEach(() => {
  dir = realpathSync(mkdtempSync(join(tmpdir(), "talia-profiles-")));
});
afterEach(() => rmSync(dir, { recursive: true, force: true }));

test("Cargo.toml keeps single-unit shipped profiles and uses 16 codegen units for release and CI profiles", () => {
  const { profile } = Bun.TOML.parse(read("Cargo.toml")) as CargoManifest;

  expect(profile.release).toEqual({ "codegen-units": 16 });
  expect(profile["release-hooks"]).toEqual({ inherits: "release" });
  expect(profile.dist).toEqual({ inherits: "release", lto: "fat", "codegen-units": 1 });
  expect(profile["wasm-release"]).toEqual({
    inherits: "release",
    "opt-level": "z",
    lto: true,
    "codegen-units": 1,
    panic: "abort",
  });
  expect(profile["test-fast"]).toEqual({
    inherits: "release",
    "opt-level": 2,
    "codegen-units": 16,
    incremental: true,
  });
  expect(profile["ci-release"]).toEqual({
    inherits: "release",
    "codegen-units": 16,
  });
  for (const manifest of ["Cargo.toml", "experiments/emitter/Cargo.toml", "tools/talia-fuzz/Cargo.toml"]) {
    const parsed = Bun.TOML.parse(read(manifest)) as CargoManifest;
    expect(parsed.profile?.dev?.package?.["z3-sys"], manifest).toEqual({
      "opt-level": 3,
      debug: false,
    });
  }
});

test("release qualification, packaging, and glibc-floor never use ci-release", () => {
  for (const path of [
    ".github/workflows/release.yml",
    ".github/workflows/gate.yml",
    ".github/workflows/gate-platform.yml",
    ".github/workflows/z3-publish.yml",
    "scripts/release/build_release.ts",
    "scripts/release/glibc_floor.ts",
    "scripts/release/provenance.ts",
  ]) {
    expect(read(path), path).not.toContain("ci-release");
  }

  const release = parseWorkflow("release");
  const releaseWasm = release.wasm.steps.find((step) => step.run?.includes("just wasm-check"));
  expect(releaseWasm).toBeDefined();
  expect(recipeBody("provenance-join")).toContain("TALIA_BIN='' just wasm-check");
  expect(releaseWasm?.env?.TALIA_BIN).toBeUndefined();
  const releaseSite = release.wasm.steps.find((step) => step.run?.includes("just site-check"));
  expect(releaseSite?.env?.TALIA_BIN).toBe("target/release/talia");

  const ci = parseWorkflow("ci");
  expect(JSON.stringify(ci["glibc-floor"])).not.toContain("ci-release");

  for (const recipe of [
    "test-default",
    "test-hooks-only",
    "test-release",
    "test-storage",
    "check-release-hooks",
    "provenance-join",
    "qualify-release",
    "fuzz-replay",
  ]) {
    expect(recipeBody(recipe), recipe).not.toContain("ci-release");
  }
});

test("routine CI compilation jobs use ci-release consistently without rebuilding release", () => {
  const ci = parseWorkflow("ci");

  for (const jobName of ["fast", "linux-checked", "platforms"] as const) {
    const job = ci[jobName];
    const build = job.steps.find((step) => step.run?.includes("--bin talia"));
    expect(build?.run, `${jobName} build`).toContain("cargo build --profile ci-release --locked --bin talia");

    expect(build?.shell).toBe('bun scripts/ci/measure.ts ci-release-cli "{0}"');
    const hooks = job.steps.find((step) => step.run?.includes("check_test_hooks.ts --binary"));
    expect(hooks?.run, `${jobName} hook check`).toContain("target/ci-release/talia");

    const serialized = JSON.stringify(job.steps);
    expect(serialized, `${jobName} avoids --release`).not.toContain("--release");
    expect(serialized, `${jobName} avoids target/release/talia`).not.toContain("target/release/talia");
  }

  const clippy = ci.fast.steps.find((step) => step.run?.includes("cargo clippy"));
  expect(clippy?.run).toContain("cargo clippy --profile ci-release --all-targets --locked -- -D warnings");

  for (const jobName of ["fast", "linux-checked"] as const) {
    const wasm = ci[jobName].steps.find((step) => step.run?.includes("just wasm-check"));
    expect(wasm?.env?.TALIA_BIN, `${jobName} wasm-check`).toBe("target/ci-release/talia");
    const records = ci[jobName].steps.find((step) => step.run === "bun scripts/ci/checks.ts records");
    expect(records?.env?.TALIA_BIN, `${jobName} site records`).toBe("target/ci-release/talia");
  }

  const archive = ci.fast.steps.find((step) => step.id === "schedule");
  expect(archive?.run).toBe("bun scripts/testing/suite.ts ci");
  expect(archive?.env?.TALIA_BIN).toBeUndefined();

  const remaining = ci.fast.steps.find((step) => step.name === "Run remaining selected checks");
  expect(remaining?.env?.TALIA_BIN).toBe("target/ci-release/talia");

  const recursion = ci.fast.steps.find((step) => step.run?.includes("check_tla_recursion.py"));
  expect(recursion?.run).toContain("--talia target/ci-release/talia");

  const platformTests = ci.platforms.steps.find((step) => step.run?.includes("cargo nextest run"));
  expect(platformTests?.run).toContain("cargo nextest run --cargo-profile ci-release --locked --no-fail-fast");
  expect(platformTests?.run).not.toContain("test-hooks");
});

test("just wasm-check defaults to release and reuses an explicit TALIA_BIN without rebuilding release", () => {
  const script = recipeBody("wasm-check").replace(/^#!.*\n/, "");
  const bin = join(dir, "bin");
  mkdirSync(bin, { recursive: true });
  mkdirSync(join(dir, "target/ci-release"), { recursive: true });
  writeFileSync(join(dir, "target/ci-release/talia"), "");

  const log = join(dir, "commands.log");
  for (const tool of ["cargo", "bun", "node"]) {
    writeFileSync(
      join(bin, tool),
      `#!/bin/sh\nprintf '%s|%s|%s\\n' "${tool}" "\${TALIA_WASM_PARITY_CLI:-}" "$*" >> "${log}"\nif [ -n "$TALIA_WASM_PARITY_CLI" ]; then exit "\${PARITY_EXIT:-0}"; fi\n`,
    );
    chmodSync(join(bin, tool), 0o755);
  }

  const runWith = (taliaBin?: string, parityExit = 0) => {
    rmSync(log, { force: true });
    const env: NodeJS.ProcessEnv = { PATH: `${bin}:${process.env.PATH ?? ""}` };
    env.PARITY_EXIT = String(parityExit);
    if (taliaBin !== undefined) env.TALIA_BIN = taliaBin;
    const result = Bun.spawnSync(["bash", "-c", script], { cwd: dir, env });
    expect(result.exitCode, result.stderr.toString()).toBe(parityExit);
    return readFileSync(log, "utf8").trim().split("\n");
  };

  const defaultRun = runWith();
  expect(defaultRun).toContain("cargo||build --release --locked --bin talia");
  expect(defaultRun.at(-1)).toBe(`node|${dir}/target/release/talia|scripts/build/wasm_smoke.mjs`);

  expect(runWith(undefined, 21)).toEqual(defaultRun);

  const reusedRun = runWith("target/ci-release/talia");
  expect(runWith("target/ci-release/talia", 22)).toEqual(reusedRun);
  expect(reusedRun.some((line) => line.includes("build --release"))).toBe(false);
  expect(reusedRun.at(-1)).toBe(`node|${dir}/target/ci-release/talia|scripts/build/wasm_smoke.mjs`);
});
