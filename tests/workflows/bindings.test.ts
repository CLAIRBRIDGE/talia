import { expect, test } from "bun:test";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { YAML } from "bun";
import { evaluate } from "../../scripts/ci/expressions.ts";
import { localWorkflow } from "../../scripts/ci/local.ts";
import { plan } from "../../scripts/ci/plan.ts";
import { type Jobs, verify } from "../../scripts/ci/result.ts";

type Step = {
  id?: string;
  name?: string;
  run?: string;
  uses?: string;
  env?: Record<string, string>;
  if?: string;
  "working-directory"?: string;
  with?: {
    "z3-cache"?: string;
    "artifact-ids": string;
    "merge-multiple": boolean;
    path: string;
  };
};
type Job = {
  steps: Step[];
  outputs: Record<string, string>;
  "runs-on": string;
  needs: string[] | string;
  environment?: { name: string };
  if: string;
};
function required<T>(value: T | undefined, field: string): T {
  if (value === undefined) throw Error("Missing workflow field " + field);
  return value;
}
const read = (path: string) => readFileSync(join(import.meta.dir, "../../.github", path), "utf8");
const load = (path: string) => YAML.parse(read(path)) as { jobs: Record<string, Job> };
const { jobs } = load("workflows/ci.yml");
const publisher = load("workflows/z3-publish.yml").jobs.publish;
function action(name: string) {
  const action = YAML.parse(read(`actions/${name}/action.yml`)) as {
    runs: { steps: Step[] };
  };
  return action.runs.steps;
}

function environment(step: Step, context: Record<string, unknown>): Record<string, string> {
  return Object.fromEntries(
    Object.entries(required(step.env, "env")).map(([name, value]) => [name, evaluate(value, context)]),
  );
}

function shell(source: string, env: Record<string, string>, cwd = join(import.meta.dir, "../..")) {
  return spawnSync("bash", ["-eo", "pipefail", "-c", source], { env, cwd, encoding: "utf8" });
}

test("the uploaded suite ID reaches each download by job and step output", () => {
  const upload = jobs.fast.steps.find((s) => s.id === "archive" && s.uses?.startsWith("actions/upload-artifact@"));
  const uploadId = required(upload?.id, "suite upload id");
  expect(uploadId).toBeTruthy();
  const id = evaluate(jobs.fast.outputs.suite, { steps: { [uploadId]: { outputs: { "artifact-id": "9182" } } } });
  expect(id).toBe("9182");
  for (const job of [jobs.partition, jobs.selected]) {
    expect(job.needs).toContain("fast");
    const download = job.steps.find((s) => s.uses?.startsWith("actions/download-artifact@"));
    const inputs = required(download?.with, "download inputs");
    expect(evaluate(inputs["artifact-ids"], { needs: { fast: { outputs: { suite: id } } } })).toBe("9182");
    expect(inputs["merge-multiple"]).toBe(true);
    expect(evaluate(inputs.path.replace("/suite", ""), { runner: { temp: "/tmp" } })).toBe("/tmp");
    expect(inputs.path.endsWith("/suite")).toBe(true);
  }
});

test("fork PRs use GitHub for planning and the configured provider for builds, without R2", () => {
  const step = required(
    jobs.classify.steps.find((s) => s.id === "plan"),
    "plan",
  );
  const github = {
    event_name: "pull_request",
    repository: "org/talia",
    event: {
      repository: { private: false, default_branch: "main", fork: false },
      pull_request: {
        head: { repo: { full_name: "contributor/talia" } },
        base: { sha: "" },
      },
    },
  };
  for (const name of ["classify", "provenance", "site", "result"]) expect(jobs[name]["runs-on"]).toBe("ubuntu-24.04");
  for (const mode of ["blacksmith", "github"]) {
    const env = environment(step, { github, vars: { TALIA_CI_RUNNER: mode }, inputs: {} });
    const decision = plan({ ...env, GITHUB_EVENT_NAME: github.event_name });
    expect(decision).toMatchObject({ mode, isolate: true, lanes: ["default"] });
    const outputs = { mode: evaluate(jobs.classify.outputs.mode, { steps: { plan: { outputs: decision } } }) };
    const ctx = { github, needs: { classify: { outputs } }, matrix: { lane: "default" } };
    for (const name of ["fast", "proofs", "selected", "workbench"]) {
      const size = name === "workbench" ? 4 : 16;
      expect(evaluate(jobs[name]["runs-on"], ctx)).toBe(
        mode === "github" ? "ubuntu-24.04" : "blacksmith-" + size + "vcpu-ubuntu-2404",
      );
    }
    expect(jobs.fast.environment).toBeUndefined();
  }
});

test("all incoming PRs and main download Z3 anonymously, runs inside forks use source", () => {
  expect(read("workflows/ci.yml")).not.toMatch(/Z3_R2_|pr-z3|pull_request_target/);
  for (const name of ["fast", "linux-checked", "platforms"]) {
    const job = jobs[name];
    expect(job.environment).toBeUndefined();
    expect(job.steps.find((s) => s.uses === "./.github/actions/setup-talia")?.with?.["z3-cache"]).toBe("true");
    const restore = required(
      job.steps.find((s) => s.run === "python3 -B scripts/z3/z3_r2.py restore-public release"),
      name,
    );
    expect(restore.env).toBeUndefined();
    for (const fork of [false, true]) {
      for (const event_name of ["pull_request", "push", "workflow_dispatch"]) {
        for (const external of [false, true]) {
          const event = { repository: { fork }, pull_request: { head: { repo: { fork: external } } } };
          expect(
            evaluate(required(restore.if, name), {
              github: { event_name, event },
              needs: { classify: { outputs: { ui_only: "false" } } },
            }),
          ).toBe(String(!fork));
        }
      }
    }
  }
});

test("each selected lane runs on its intended provider and machine", () => {
  const sizes = { default: 16, reports: 16, tools: 32, seeds: 32 };
  for (const mode of ["github", "blacksmith"]) {
    const needs = { classify: { outputs: { mode, lanes: JSON.stringify(Object.keys(sizes)) } } };
    for (const [lane, size] of Object.entries(sizes)) {
      const runner = evaluate(jobs.selected["runs-on"], { needs, matrix: { lane } });
      expect(runner).toBe(mode === "github" ? "ubuntu-24.04" : "blacksmith-" + size + "vcpu-ubuntu-2404");
    }
  }
});

test("the Lean setup writes a usable executable to the next step", () => {
  for (const [os, arch, platform, sha] of [
    ["Linux", "X64", "linux", "8f2ce2aa6de5ede5847a3e9517a930ede3d6954444f44535155da3250ac7f2fc"],
    ["Linux", "ARM64", "linux_aarch64", "4560b34fdf73a422b1125766eb285cb10cc005af2500b171e70d6b67f7ecd52f"],
    ["macOS", "ARM64", "darwin_aarch64", "45145252e273df9dafe596ffd7093e9d1b05f7e6ee3c9b80d4a418742813c59a"],
  ]) {
    const dir = mkdtempSync(join(tmpdir(), "lean-env-"));
    try {
      const [timeout, step] = action("setup-lean");
      const context = { runner: { os, arch } };
      expect(evaluate(required(timeout.if, "timeout"), context)).toBe(String(os === "macOS"));
      const actual = environment(step, context);
      expect(actual).toEqual({ LEAN_PLATFORM: platform, LEAN_SHA256: sha });
      const env = { ...actual, RUNNER_TEMP: dir, GITHUB_ENV: join(dir, "env") };
      writeFileSync(join(dir, "lean"), '#!/bin/sh\n[ "$1" = "--version" ]\n', { mode: 0o755 });
      const stub = [
        "curl() { :; }",
        "shasum() { cat >/dev/null; }",
        'unzip() { mkdir -p "$RUNNER_TEMP/$bundle/bin"; ln -s "$RUNNER_TEMP/lean" "$RUNNER_TEMP/$bundle/bin/lean"; }',
      ].join("\n");
      const run = shell(stub + "\n" + required(step.run, "Lean setup"), env);
      expect(run.status, run.stderr).toBe(0);
      const lines = readFileSync(env.GITHUB_ENV, "utf8").trim().split("\n");
      const exported = Object.fromEntries(lines.map((line) => line.split("=")));
      const consumer = shell('test -x "$TALIA_LEAN" && "$TALIA_LEAN" --version', exported);
      expect(consumer.status, consumer.stderr).toBe(0);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});

test("publisher secrets stay on the selected protected runner and outside the build", () => {
  const github = { event_name: "workflow_dispatch", ref: "main", ref_protected: true, ref_type: "branch" };
  const common = {
    github,
    vars: { TALIA_Z3_TRUSTED_REF: "main", Z3_R2_ACCOUNT_ID: "a".repeat(32) },
    secrets: { Z3_R2_ACCESS_KEY_ID: "b".repeat(32), Z3_R2_SECRET_ACCESS_KEY: "c".repeat(64) },
    env: { Z3_STAGING_DIR: "/source" },
  };
  const first = publisher.steps[0];
  const find = (op: string) =>
    required(
      publisher.steps.find((s) => s.run?.includes("z3_r2.py " + op)),
      op,
    );
  const check = find("preflight");
  const send = find("publish");
  const build = required(
    publisher.steps.find((s) => s.run?.includes("cargo +")),
    "build",
  );
  expect(build.run).toContain("--locked --timings -p z3-sys");
  expect(publisher.steps.indexOf(check)).toBeLessThan(publisher.steps.indexOf(build));
  expect(publisher.steps.filter((s) => Object.values(s.env ?? {}).some((v) => /secrets[.[]/.test(v)))).toEqual([
    first,
    check,
    send,
  ]);
  const spec = YAML.parse(read("workflows/z3-publish.yml")) as {
    on: { workflow_dispatch: { inputs: { runner: { default: string; options: string[] } } } };
  };
  const { runner } = spec.on.workflow_dispatch.inputs;
  expect(runner.default).toBe("ubuntu-24.04");
  for (const label of runner.options) {
    const blacksmith = label.startsWith("blacksmith-");
    const inputs = { runner: label, profile: "release", rebuild: false };
    const context = {
      ...common,
      inputs,
      vars: { ...common.vars, TALIA_Z3_BLACKSMITH_ENABLED: "true", Z3_BLACKSMITH_R2_ACCOUNT_ID: "d".repeat(32) },
      secrets: {
        ...common.secrets,
        Z3_BLACKSMITH_R2_ACCESS_KEY_ID: "e".repeat(32),
        Z3_BLACKSMITH_R2_SECRET_ACCESS_KEY: "f".repeat(64),
      },
    };
    expect(evaluate(publisher.if, context)).toBe("true");
    expect(evaluate(publisher.if, { ...common, inputs })).toBe(String(!blacksmith));
    expect(evaluate(publisher.if, { ...context, inputs: { runner: "self-hosted" } })).toBe("false");
    for (const wrong of [{ event_name: "push" }, { ref_protected: false }, { ref: "dev" }, { ref_type: "tag" }]) {
      expect(evaluate(publisher.if, { ...context, github: { ...github, ...wrong } })).toBe("false");
    }
    expect(evaluate(required(publisher.environment?.name, "publisher environment"), context)).toBe(
      blacksmith ? "z3-publish-blacksmith" : "z3-publish",
    );
    expect(evaluate(publisher["runs-on"], context)).toBe(label);
    const creds = environment(first, context);
    expect(creds).toEqual({
      ACCOUNT: common.vars.Z3_R2_ACCOUNT_ID,
      ACCESS: (blacksmith ? "e" : "b").repeat(32),
      SECRET: (blacksmith ? "f" : "c").repeat(64),
    });
    const preflight = required(first.run, "preflight");
    const missingAccount = { ...context, vars: { ...context.vars, Z3_R2_ACCOUNT_ID: "" } };
    expect(shell(preflight, environment(first, missingAccount)).status).not.toBe(0);
    expect(shell(preflight, creds).status).toBe(0);
    if (blacksmith) expect(shell(preflight, environment(first, { ...common, inputs })).status).not.toBe(0);
    for (const step of [check, send]) {
      expect(environment(step, context)).toMatchObject({
        R2_ACCOUNT_ID: creds.ACCOUNT,
        R2_ACCESS_KEY_ID: creds.ACCESS,
        R2_SECRET_ACCESS_KEY: creds.SECRET,
        PROFILE: "release",
      });
      if (blacksmith) expect(environment(step, { ...common, inputs }).R2_SECRET_ACCESS_KEY).toBe("");
    }
    expect(environment(send, context).TALIA_PREBUILT_Z3_DIR).toBe("/source");
  }
  for (const publish of ["true", "false", undefined]) {
    expect(evaluate(required(send.if, "publish condition"), { steps: { stage: { outputs: { publish } } } })).toBe(
      String(publish === "true"),
    );
  }
});

test("qualification uses the same verified public Z3 download as CI, without credentials", () => {
  const path = "workflows/gate-platform.yml";
  expect(read(path)).not.toMatch(/Z3_R2_|z3-read|z3-local|secrets\./);
  const workflow = load(path).jobs;
  const readers = Object.keys(workflow).filter((name) =>
    workflow[name].steps.some((step) => step.with?.["z3-cache"] === "true"),
  );
  expect(readers.sort()).toEqual(["conformance-core", "conformance-standalone", "gate", "hooks"]);
  const command = required(jobs.fast.steps.find((step) => step.run?.includes("restore-public"))?.run, "CI download");
  for (const name of readers) {
    const job = workflow[name];
    expect(job.environment).toBeUndefined();
    const downloads = job.steps.filter((s) => s.run?.includes("z3_r2.py restore"));
    expect(downloads).toHaveLength(1);
    const step = downloads[0];
    expect(step.run).toBe(command);
    expect(step.env).toBeUndefined();
    for (const fork of [false, true])
      for (const mode of ["normal", "source"]) {
        const context = {
          github: { event: { repository: { fork } } },
          needs: { gate: { outputs: { z3_mode: mode } } },
        };
        expect(evaluate(required(step.if, name), context)).toBe(
          String(!fork && !(name === "hooks" && mode === "source")),
        );
      }
  }
});

test("CI checks strict types before running the Bun suites", () => {
  const { scripts } = JSON.parse(readFileSync("scripts/package.json", "utf8"));
  const { compilerOptions } = JSON.parse(readFileSync("scripts/tsconfig.json", "utf8"));
  expect(compilerOptions.strict).toBe(true);
  expect(compilerOptions.noEmit).toBe(true);
  expect(scripts.typecheck).toBe("tsc --noEmit");
  expect(scripts.check.split(" && ")).toEqual(["bun run typecheck", "bun run lint", "bun run test"]);
});

test("classifier publishes every decision and runs the script tests before a costly build", () => {
  const decision = plan({ GITHUB_EVENT_NAME: "workflow_dispatch" });
  const step = required(
    jobs.classify.steps.find((s) => s.run === "bun scripts/ci/plan.ts"),
    "plan step",
  );
  const stepId = required(step.id, "plan id");
  const check = required(
    jobs.classify.steps.find((s) => s.run?.includes("bun run check")),
    "check step",
  );
  expect(check["working-directory"]).toBe("scripts");
  expect(
    check.run
      ?.trim()
      .split("\n")
      .map((line) => line.trim()),
  ).toEqual(["bun install --frozen-lockfile --ignore-scripts", "bun run check"]);
  const { ci_scripts, readme_excerpt, ...outputs } = decision;
  expect(ci_scripts).toBe(true);
  expect(readme_excerpt).toBe(false);
  expect(Object.keys(jobs.classify.outputs).sort()).toEqual(Object.keys(outputs).sort());
  const sentinel = Object.fromEntries(Object.keys(outputs).map((key) => [key, "output-" + key]));
  for (const [key, value] of Object.entries(jobs.classify.outputs)) {
    expect(evaluate(value, { steps: { [stepId]: { outputs: sentinel } } })).toBe(sentinel[key]);
  }
  expect(jobs.classify.steps.indexOf(check)).toBeGreaterThan(jobs.classify.steps.indexOf(step));
  for (const flag of ["true", "false", undefined]) {
    expect(
      evaluate(required(check.if, "check condition"), { steps: { [stepId]: { outputs: { ci_scripts: flag } } } }),
    ).toBe(String(flag !== "false"));
  }
  const readmeCheck = required(
    jobs.classify.steps.find((s) => s.run?.includes("release/build_release.test.ts")),
    "readme excerpt step",
  );
  for (const flag of ["true", "false"]) {
    expect(
      evaluate(required(readmeCheck.if, "readme condition"), {
        steps: { [stepId]: { outputs: { readme_excerpt: flag } } },
      }),
    ).toBe(flag);
  }
  const fixtures = required(
    jobs.classify.steps.find((s) => s.run === "bun scripts/ci/checks.ts fixtures"),
    "fixtures",
  );
  for (const flag of ["true", "false"]) {
    const context = { steps: { [stepId]: { outputs: { static: flag, base: "test-base" } } } };
    expect(evaluate(required(fixtures.if, "fixture condition"), context)).toBe(flag);
    expect(environment(fixtures, context)).toEqual({ BASE: "test-base" });
  }
  const source = read("workflows/ci.yml");
  const local = localWorkflow(source, "/tmp/fixture").jobs.classify;
  expect(local.steps).toHaveLength(2);
  expect(local.steps[0].run).toEndWith(required(step.run, "plan command"));
  expect(local.steps[1].run).toEndWith("bun scripts/ci/checks.ts preview");
  expect(local.steps.every((s) => s.env.LOCAL_CHECKOUT && !s.env.GIT_DIR)).toBe(true);
});

test("job conditions and dependencies agree with the required result on each route", () => {
  const all = Object.keys(jobs).filter((name) => name !== "result");
  expect([jobs.result.needs].flat().toSorted()).toEqual(all.toSorted());
  expect(jobs.result.if).toBe("always()");
  for (const [kind, pages, proofs, lanes, parallel, lightweight = false] of [
    ["text", false, false, [], false],
    ["docs", true, false, [], false, true],
    ["workflow", true, false, [], false, true],
    ["workflow", false, false, [], false, true],
    ["docs", false, false, [], false],
    ["model", false, true, [], false],
    ["tooling", false, false, ["default", "tools"], false],
    ["workflow", false, true, ["default", "seeds", "tools"], false],
    ["engine", false, false, [], true],
  ] as const) {
    for (const valid of parallel ? [false] : [false, true]) {
      const needs: Jobs = {
        classify: {
          result: "success",
          outputs: {
            class: kind,
            serve_ui: String(!lightweight && (kind === "workflow" || kind === "model")),
            static: String(lightweight),
            mode: "github",
            base: "b".repeat(40),
            records: "false",
            wasm: "false",
            site: "false",
            tools: "false",
            lean: "false",
            emitter: "false",
            rust: "false",
            recursion: "false",
            ui_only: "false",
            isolate: String(!lightweight),
            pages: String(pages),
            proofs: String(proofs),
            lanes: JSON.stringify(lanes),
          },
        },
        provenance: { result: "success", outputs: { valid: String(valid) } },
      };
      for (const name of all) {
        if (Object.hasOwn(needs, name)) continue;
        const job = jobs[name];
        const parents = [job.needs].flat();
        const deps = Object.fromEntries(parents.map((p) => [p, needs[p]]));
        const active =
          parents.every((p) => deps[p].result === "success") &&
          evaluate(job.if, { needs: deps, inputs: { parallel } }) === "true";
        needs[name] = { result: active ? "success" : "skipped" };
        if (active && name === "fast" && needs.classify.outputs?.serve_ui === "true")
          needs.fast.outputs = { workbench: "125" };
      }

      if (needs.fast && (lanes.length || parallel)) {
        const rows = (parallel ? ["default", "default"] : lanes).map((lane, i) => ({
          lane,
          id: lane + i,
          name: lane + i,
          single: false,
          count: 1,
          shard: parallel ? i + 1 : 0,
          lean: false,
          jvm: false,
        }));
        needs.fast.outputs = {
          ...needs.fast.outputs,
          suite: "123",
          models: "124",
          matrix: JSON.stringify(rows),
          total: String(rows.length),
        };
      }
      if (lightweight) {
        expect(verify(needs, parallel)).toEqual(
          pages ? ["classify", "provenance", "site"] : ["classify", "provenance"],
        );
        for (const [key, value] of Object.entries({
          class: "engine",
          records: "true",
          site: "true",
          serve_ui: "true",
          proofs: "true",
          wasm: "true",
          tools: "true",
          lean: "true",
          emitter: "true",
          rust: "true",
          recursion: "true",
          ui_only: "true",
          lanes: '["tools"]',
          base: "",
          mode: "blacksmith",
        })) {
          const classify = { ...needs.classify, outputs: { ...needs.classify.outputs, [key]: value } };
          expect(() => verify({ ...needs, classify }, parallel)).toThrow();
        }
      }
      expect(verify(needs, parallel)).toContain("classify");
      for (const override of [
        { class: "typo" },
        { serve_ui: undefined },
        { pages: "" },
        { static: undefined },
        { proofs: undefined },
        { lanes: "{}" },
        { lanes: '["unknown"]' },
      ]) {
        const classify = { ...needs.classify, outputs: { ...needs.classify.outputs, ...override } };
        expect(() => verify({ ...needs, classify }, parallel)).toThrow();
      }
    }
  }
});

test("fast skips Format, Clippy, Just, wasm and TLA recursion when not selected", () => {
  const stepByName = (name: string) =>
    required(
      jobs.fast.steps.find((s) => s.name === name),
      name,
    );
  const nonRust = {
    needs: {
      classify: {
        outputs: {
          class: "tooling",
          base: "b".repeat(40),
          serve_ui: "false",
          wasm: "false",
          site: "false",
          rust: "false",
          recursion: "false",
          ui_only: "false",
        },
      },
    },
  };
  for (const name of [
    "Format",
    "Just 1.43.0",
    "Clippy",
    "The wasm build, smoke and parity",
    "Recursive forms in the emitted TLA+",
  ]) {
    expect(evaluate(required(stepByName(name).if, name), nonRust), name).toBe("false");
  }
  const engine = {
    needs: {
      classify: {
        outputs: {
          ...nonRust.needs.classify.outputs,
          class: "engine",
          rust: "true",
          recursion: "true",
          ui_only: "false",
        },
      },
    },
  };
  for (const name of [
    "Format",
    "Just 1.43.0",
    "Clippy",
    "The wasm build, smoke and parity",
    "Recursive forms in the emitted TLA+",
  ]) {
    expect(evaluate(required(stepByName(name).if, name), engine), name).toBe("true");
  }
  const uiOnly = {
    needs: {
      classify: {
        outputs: {
          ...nonRust.needs.classify.outputs,
          serve_ui: "true",
          ui_only: "true",
        },
      },
    },
    github: { event: { repository: { fork: false } } },
    inputs: { parallel: false },
  };
  for (const name of [
    "Check out pinned Z3 source",
    "Install TLC for workbench fixtures",
    "Check Java and TLC before building for workbench tests",
    "Download and verify Z3 from z3.talia.run",
    "Just 1.43.0",
    "Build CI release CLI",
    "Report Z3 installation and save for later builds",
    "No test hook in the CI release CLI",
    "The wasm build, smoke and parity",
    "Run remaining selected checks",
  ]) {
    expect(evaluate(required(stepByName(name).if, name), uiOnly), name).toBe("false");
  }
  expect(evaluate(required(stepByName("Build layout wasm for Workbench").if, "ui_only wasm"), uiOnly)).toBe("true");
});

test("Bun setup verifies each supported bundle before exporting its path", () => {
  const [setup] = action("setup-bun");
  const fake = [
    'curl() { echo "$*" >&2; }',
    'shasum() { read -r hash file; test "$hash" = "$EXPECTED" && test "$file" = "$dir/bun.zip"; }',
    'unzip() { mkdir "$dir/$bundle"; printf "#!/bin/sh\\necho %s\\n" "$VERSION" >"$dir/$bundle/bun"; chmod +x "$dir/$bundle/bun"; }',
  ].join("\n");
  for (const [os, arch, bundle, expected] of [
    ["Linux", "X64", "bun-linux-x64", "3e730528d89775f03f87f05c06787c4df4099d0a37f3f252e7b829cb23816e18"],
    ["Linux", "ARM64", "bun-linux-aarch64", "efa9813da5ed72423bf847f916e8d2c47c0d776add972354026a75e10da9aa21"],
    ["macOS", "ARM64", "bun-darwin-aarch64", "80afd4c069b46a6fa8f3ec520bebc750a7843e4a8d5b9583d29ad436c00a3403"],
  ]) {
    const dir = mkdtempSync(join(tmpdir(), "bun-setup-"));
    try {
      const path = join(dir, "path");
      const run = (overrides: NodeJS.ProcessEnv) =>
        shell(
          fake + "\n" + required(setup.run, "Bun setup"),
          {
            RUNNER_OS: os,
            RUNNER_ARCH: arch,
            RUNNER_TEMP: dir,
            GITHUB_PATH: path,
            EXPECTED: expected,
            VERSION: "1.4.3",
            ...overrides,
          },
          dir,
        );
      for (const wrong of [{ RUNNER_ARCH: "invalid" }, { EXPECTED: "wrong" }, { VERSION: "0" }]) {
        expect(run(wrong).status).not.toBe(0);
      }
      const install = run({});
      expect(install.status, install.stderr).toBe(0);
      expect(install.stderr).toContain("bun-v1.4.3/" + bundle + ".zip");
      const exported = readFileSync(path, "utf8").trim().split("\n");
      expect(exported).toHaveLength(1);
      expect(exported[0]).toEndWith("/" + bundle);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});

test("no-JVM platform smoke job excludes external tool tests while keeping linked Z3", () => {
  const step = required(
    jobs.platforms.steps.find((s) => s.run?.includes("cargo nextest run")),
    "platform-tests step",
  );
  expect(jobs.platforms.steps.some((s) => s.uses === "./.github/actions/setup-jvm")).toBe(false);
  expect(step.run).toContain("not test(/::tool_(tlc|apalache|lean)(_[a-z_]+)?::/)");
  expect(step.run).toContain("test(/^symbolic::.*::tool_z3::/)");
});

test("release packaging installs only Java and TLC 1.7.4 instead of full conformance tools", () => {
  const release = Bun.YAML.parse(read("workflows/release.yml")) as {
    jobs: Record<string, { steps: Array<{ uses?: string; with?: Record<string, string> }> }>;
  };
  const steps = release.jobs.qualify.steps;
  const setupTalia = required(
    steps.find((s) => s.uses === "./.github/actions/setup-talia"),
    "setup-talia step",
  );
  const setupJvm = required(
    steps.find((s) => s.uses === "./.github/actions/setup-jvm"),
    "setup-jvm step",
  );
  expect(setupTalia.with?.tools).toBeUndefined();
  expect(setupJvm.with?.["tlc-only"]).toBe("true");
});
