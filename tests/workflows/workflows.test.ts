import { afterEach, beforeEach, describe, expect, test } from "bun:test";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { payloadDigest, replayId } from "../../scripts/testing/suite.ts";

const github = join(import.meta.dir, "../../.github");
const read = (path: string) => readFileSync(path, "utf8");
type Step = {
  name?: string;
  id?: string;
  uses?: string;
  run?: string;
  env?: Record<string, string>;
  if?: string;
  "working-directory"?: string;
};
type Job = { steps: Step[]; uses?: string; outputs?: Record<string, string> };
type Document = { jobs?: Record<string, Job>; runs?: { steps: Step[] } };
function workflow(name: string) {
  const yaml = Bun.YAML.parse(read(join(github, "workflows", name + ".yml"))) as Document;
  if (!yaml.jobs) throw Error("No jobs in " + name);
  return yaml.jobs;
}
function command(job: Job, predicate: (step: Step) => boolean) {
  const step = job.steps.find(predicate);
  if (!step?.run || !step.env) throw Error("Expected a shell command with environment variables");
  return { run: step.run, env: step.env };
}
const ci = workflow("ci");
let dir: string;

beforeEach(() => {
  dir = realpathSync(mkdtempSync(join(tmpdir(), "talia-workflow-")));
});
afterEach(() => rmSync(dir, { recursive: true, force: true }));

function shell(script: string, env: NodeJS.ProcessEnv = {}) {
  const output = join(dir, "out");
  rmSync(output, { force: true });
  const result = Bun.spawnSync(["bash", "-ec", script], {
    cwd: dir,
    env: {
      PATH: process.env.PATH,
      HOME: dir,
      GIT_CONFIG_NOSYSTEM: "1",
      GITHUB_OUTPUT: output,
      GITHUB_STEP_SUMMARY: "/dev/null",
      GITHUB_WORKSPACE: dir,
      RUNNER_TEMP: dir,
      ...env,
    },
    timeout: 5000,
  });
  return {
    code: result.exitCode,
    out: result.stdout.toString(),
    err: result.stderr.toString(),
    output: existsSync(output) ? read(output) : null,
  };
}

function verifierFixture(tier: "join" | "release") {
  const verifier = join(dir, "scripts/release/provenance.ts");
  const signers = join(dir, ".github/allowed_signers");
  const args =
    tier === "join"
      ? ["--commit", "merged", "--signers-from", "base", "--join-base", "base"]
      : ["--require-platforms", "--commit", "tagged", "--allowed-signers", join(dir, "trusted/allowed_signers")];
  mkdirSync(join(dir, "scripts/release"), { recursive: true });
  mkdirSync(join(dir, ".github"));
  writeFileSync(signers, "trusted");
  writeFileSync(
    verifier,
    `
    import assert from "node:assert/strict";
    assert.equal(process.cwd(), process.env.RUNNER_TEMP + "/trusted");
    assert.equal(process.env.FROM_ENV_FILE, undefined);
    assert.deepEqual(Bun.argv.slice(2), ["--repo", process.env.GITHUB_WORKSPACE, "verify", "--min-tier", "${tier}", ...${JSON.stringify(args)}]);
    if ("${tier}" === "release") assert.equal(await Bun.file("allowed_signers").text(), "trusted");
  `,
  );
  const setup = shell(`
    git init -q -b main
    git config user.name Test
    git config user.email test@example.org
    git config commit.gpgsign false
    git commit -qm legacy --allow-empty
    git tag legacy
    git add scripts .github
    git commit -qm base
    git tag base
    git update-ref refs/remotes/origin/main HEAD
  `);
  expect(setup.code, setup.err).toBe(0);
  writeFileSync(verifier, 'throw Error("used the working tree verifier")\n');
  writeFileSync(signers, "untrusted");
  writeFileSync(join(dir, "bunfig.toml"), 'preload = ["./scripts/release/provenance.ts"]\n');
  mkdirSync(join(dir, "trusted"));
  writeFileSync(join(dir, "trusted/.env"), "FROM_ENV_FILE=1\n");
}

test("the verifiers use the pinned Linux Bun archive independently of checkout actions", () => {
  const pin = workflow("site-deploy").deploy.steps.find((step) => step.name === "Bun 1.4.3")?.run;
  expect(pin).toContain("3e730528d89775f03f87f05c06787c4df4099d0a37f3f252e7b829cb23816e18");
  for (const { steps } of [ci.provenance, workflow("release").provenance]) {
    expect(steps.some((step) => step.uses?.startsWith("./"))).toBe(false);
    expect(steps[steps.findIndex((step) => step.id === "verify") - 1].run).toBe(pin);
  }
});

function writeGatePolicy() {
  for (const item of ["ci/runners.ts", "testing/gate_failures.ts"]) {
    mkdirSync(join(dir, "scripts", item.split("/")[0]), { recursive: true });
    writeFileSync(join(dir, "scripts", item), read("scripts/" + item));
  }
}

test("Release qualification checks the runner policy before running it outside the checkout", () => {
  const { steps, outputs } = workflow("gate").plan;
  expect(outputs).toEqual({
    mode: "$" + "{{ steps.route.outputs.mode }}",
    matrix: "$" + "{{ steps.route.outputs.matrix }}",
  });
  const route = command(workflow("gate").plan, (s) => s.id === "route");
  expect(steps.some((s) => s.uses?.startsWith("./"))).toBe(false);
  expect(steps[steps.findIndex((s) => s.id === "route") - 1].run).toBe(
    ci.provenance.steps.find((s) => s.name === "Bun 1.4.3")?.run,
  );
  expect(route.env.PLATFORMS).toBe("$" + "{{ inputs.platforms }}");
  const script = "scripts/ci/runners.ts";
  mkdirSync(join(dir, "scripts/ci"), { recursive: true });
  writeFileSync(join(dir, "bunfig.toml"), 'preload = ["./scripts/ci/bad.ts"]\n');
  writeFileSync(join(dir, "scripts/ci/bad.ts"), 'throw Error("used the checkout preload")');
  writeGatePolicy();
  const result = shell(route.run, { PLATFORMS: "linux-arm64" });
  expect(result.code, result.err).toBe(0);
  expect(
    JSON.parse(result.output?.split("matrix=")[1] ?? "{}").include.map((row: { platform: string }) => row.platform),
  ).toEqual(["linux-arm64"]);
  for (const PLATFORMS of [undefined, "", "unknown", "all\nmode=vm"]) {
    const invalid = shell(route.run, { PLATFORMS });
    expect(invalid.code).not.toBe(0);
    expect(invalid.output).toBeNull();
  }
  writeFileSync(join(dir, "scripts/testing/gate_failures.ts"), "throw Error('tampered')");
  expect(shell(route.run, { PLATFORMS: "all" }).out).toContain("FAILED");
  writeGatePolicy();
  writeFileSync(join(dir, script), 'await Bun.write(process.env.GITHUB_OUTPUT!, "mode=vm\\n");');
  const tampered = shell(route.run, { PLATFORMS: "all" });
  expect(tampered.code).not.toBe(0);
  expect(tampered.output).toBeNull();
  expect(tampered.out).toContain("FAILED");
});

test("draft titles shorten a zero patch while retaining tags, patches and prerelease status", () => {
  const command = workflow("release").draft.steps.at(-1)?.run;
  if (!command) throw Error("No draft command");
  mkdirSync(join(dir, "assets"));
  writeFileSync(join(dir, "assets/SHA256SUMS"), "fixture");
  for (const [TAG, title, pre] of [
    ["v0.7.0", "Talia 0.7", false],
    ["v12.31.0", "Talia 12.31", false],
    ["v0.7.1", "Talia 0.7.1", false],
    ["v0.7.10", "Talia 0.7.10", false],
    ["v1.0.0-beta.1", "Talia 1.0.0-beta.1", true],
  ] as const) {
    const result = shell('gh() { printf "%s\\n" "$@"; }\n' + command, { TAG, REPO: "test/release" });
    expect(result.code, result.err).toBe(0);
    expect(result.out.trim().split("\n")).toEqual([
      "release",
      "create",
      TAG,
      "--repo",
      "test/release",
      "--draft",
      "--verify-tag",
      "--title",
      title,
      "--generate-notes",
      ...(pre ? ["--prerelease"] : []),
      "assets/SHA256SUMS",
    ]);
  }
});

test("the Release workflow installs archive libraries before the dry run", () => {
  const { steps } = workflow("release").qualify;
  const runtime = steps.findIndex((step) => step.uses === "./.github/actions/setup-bun");
  const install = steps.findIndex(
    (step) =>
      step["working-directory"] === "scripts" && step.run?.includes("bun install --frozen-lockfile --ignore-scripts"),
  );
  const dryRun = steps.findIndex((step) => step.run?.includes("bun scripts/release/release_dry_run.ts "));
  expect(runtime).toBeGreaterThanOrEqual(0);
  expect(install).toBeGreaterThan(runtime);
  expect(dryRun).toBeGreaterThan(install);
  expect(steps[install].if).toBeUndefined();
  const tools = steps.find((step) => step.run?.includes("scripts/release/zig-requirements.txt"));
  expect(tools?.if).toBe("runner.os == 'Linux'");
  expect(tools?.run).toContain("pip install --require-hashes");
});

test("the Linux compatibility job builds, checks symbols and runs the same binary on Ubuntu 20.04", () => {
  const { steps } = ci["glibc-floor"];
  const runtime = steps.findIndex((step) => step.uses === "./.github/actions/setup-bun");
  const tools = steps.findIndex((step) =>
    step.run?.includes("pip install --require-hashes -r scripts/release/zig-requirements.txt"),
  );
  const build = steps.findIndex((step) => step.run?.includes("bun scripts/release/glibc_floor.ts build --bin talia"));
  const check = steps.findIndex((step) => step.run?.includes("bun scripts/release/glibc_floor.ts check "));
  const smoke = steps.findIndex((step) => step.run?.includes("ubuntu:20.04@sha256:"));
  expect(runtime).toBeGreaterThanOrEqual(0);
  expect(tools).toBeGreaterThanOrEqual(0);
  expect(build).toBeGreaterThan(Math.max(runtime, tools));
  expect(check).toBeGreaterThan(build);
  expect(smoke).toBeGreaterThan(check);
  const binary = "target/$" + "{{ matrix.triple }}/release/talia";
  expect(steps[check].run).toContain(binary);
  expect(steps[smoke].env?.BINARY).toBe(binary);
  expect(steps[smoke].run).toContain("$BINARY:/usr/local/bin/talia:ro");
});

test("CI verifies the merged commit with the verifier and signers from the event base", () => {
  const verify = command(ci.provenance, (step) => step.id === "verify");
  expect(verify.env.BASE_SHA).toBe("$" + "{{ github.event.pull_request.base.sha }}");
  expect(verify.env.BEFORE_SHA).toBe("$" + "{{ github.event.before }}");
  expect(verify.env.SAME_REPOSITORY).toContain("github.event.pull_request.head.repo.full_name == github.repository");
  verifierFixture("join");

  for (const [event, same, base, before, expected] of [
    ["pull_request", "true", "base", "other", true],
    ["pull_request", "false", "base", "base", false],
    ["push", "false", "other", "base", true],
    ["push", "false", "base", "0".repeat(40), false],
    ["pull_request", "true", "missing", "base", false],
    ["pull_request", "true", "legacy", "base", false],
    ["workflow_dispatch", "true", "base", "base", false],
  ] as const) {
    const result = shell(verify.run, {
      EVENT: event,
      SAME_REPOSITORY: same,
      BASE_SHA: base,
      BEFORE_SHA: before,
      GITHUB_SHA: "merged",
      HEAD_SHA: "head",
    });
    expect(result.code, result.err).toBe(0);
    expect(result.output, event + " " + result.out + result.err).toBe(`valid=${expected}\n`);
  }
});

test("release requires trusted main and all platform attestations even with a legacy Linux override", () => {
  const { steps } = workflow("release").provenance;
  expect(steps[0].id).toBe("route");
  const verify = command(workflow("release").provenance, (step) => step.id === "verify");
  verifierFixture("release");
  writeFileSync(join(dir, "scripts/install.sh"), `version=\${TALIA_VERSION:-1.2.3}\n`);
  writeFileSync(join(dir, "CHANGELOG.md"), "## 1.2.3\n");
  const env = { DEFAULT_BRANCH: "main", GITHUB_REF: "refs/tags/v1.2.3", GITHUB_SHA: "tagged" };
  writeFileSync(join(dir, "Cargo.toml"), '[package]\nversion = "1.2.2"\n[other]\nversion = "1.2.3"\n');
  const mismatch = shell(verify.run, env);
  expect(mismatch.code).toBe(1);
  expect(mismatch.out).toContain("Cargo.toml version (1.2.2) does not match tag (1.2.3)");
  writeFileSync(join(dir, "Cargo.toml"), '[package]\nversion = "1.2.3"\n');
  expect(shell(verify.run, { ...env, DEFAULT_BRANCH: "other" }).code).not.toBe(0);
  for (const suite of ["true", "false"]) {
    const result = shell(verify.run, { ...env, LINUX_SUITE: suite });
    expect(result.code, result.err).toBe(0);
    expect(result.output).toBeNull();
    const rejected = shell(verify.run, { ...env, LINUX_SUITE: suite, GITHUB_SHA: "unverified" });
    expect(rejected.code).not.toBe(0);
    expect(rejected.output).toBeNull();
  }
});

test("each external workflow and composite action uses a full SHA with its release version", () => {
  const files = new Bun.Glob("{actions,workflows}/**/*.{yml,yaml}").scanSync({ cwd: github });
  let pins = 0;
  for (const path of files) {
    const source = read(join(github, path));
    const yaml = Bun.YAML.parse(source) as Document;
    const jobs = Object.values(yaml.jobs ?? {});
    const calls = [...jobs, ...jobs.flatMap((job) => job.steps ?? []), ...(yaml.runs?.steps ?? [])];
    const external = calls
      .map((step) => step.uses)
      .filter((ref): ref is string => ref !== undefined && !ref.startsWith("./"));
    const annotated = [];
    for (const [index, line] of source.split("\n").entries()) {
      const ref = line.match(/^\s*(?:-\s+)?uses:\s*(.*)/)?.[1];
      if (!ref || ref.startsWith("./")) continue;
      expect(ref, `${path}:${index + 1}`).toMatch(/^[\w./-]+@[0-9a-f]{40}\s+# v\d+\.\d+\.\d+$/);
      annotated.push(ref.split(/\s/)[0]);
    }
    expect(annotated.sort(), path).toEqual(external.sort());
    pins += annotated.length;
  }
  expect(pins).toBeGreaterThan(0);
});

for (const [name, job] of [
  ["gate", "plan"],
  ["release", "provenance"],
]) {
  describe((name === "gate" ? "Release qualification" : "Release") + " runner selection", () => {
    const step = command(workflow(name)[job], (step) => step.id === "route");

    function route(expected: "vm" | "github" | "blacksmith" | null, overrides: NodeJS.ProcessEnv = {}) {
      const env: NodeJS.ProcessEnv = {
        REQUEST: "auto",
        DEFAULT_MODE: "",
        PRIVATE: "true",
        PROTECTED: "true",
        DEFAULT_BRANCH: "main",
        VM_REPO: "org/project",
        VM_TAG: "",
        GITHUB_REPOSITORY: "org/project",
        GITHUB_EVENT_NAME: "workflow_dispatch",
        GITHUB_REF: "refs/heads/main",
        ...overrides,
      };
      env.GITHUB_WORKFLOW_REF = `${env.GITHUB_REPOSITORY}/.github/workflows/${name}.yml@${env.GITHUB_REF}`;
      if (name === "gate") {
        writeGatePolicy();
        env.PLATFORMS = "all";
      }
      const result = shell(step.run, env);
      expect(result.code, JSON.stringify(overrides) + result.err).toBe(expected === null ? 1 : 0);
      if (expected === null) expect(result.output).toBeNull();
      else if (name === "gate") expect(result.output).toStartWith(`mode=${expected}\nmatrix=`);
      else expect(result.output).toBe(`mode=${expected}\n`);
    }

    test("uses its own repository default, honors overrides and rejects invalid providers", () => {
      expect(step.env.DEFAULT_MODE).toBe("$" + "{{ vars.TALIA_" + name.toUpperCase() + "_RUNNER }}");
      route("github");
      route("vm", { DEFAULT_MODE: "vm" });
      route("vm", {
        REQUEST: "",
        DEFAULT_MODE: "vm",
        GITHUB_EVENT_NAME: "push",
        DEFAULT_BRANCH: "integration",
        GITHUB_REF: "refs/heads/integration",
      });
      route("blacksmith", { REQUEST: "blacksmith", DEFAULT_MODE: "vm" });
      route("github", { REQUEST: "github", DEFAULT_MODE: "vm" });
      route(null, { DEFAULT_MODE: "unknown" });
      route(null, { REQUEST: "unknown" });
    });

    test("public pushes and tags can select Blacksmith but cannot use the private VM", () => {
      const config = { PRIVATE: "false", DEFAULT_MODE: "blacksmith" };
      route("github", { PRIVATE: "false" });
      route("blacksmith", { PRIVATE: "false", REQUEST: "blacksmith" });
      route("blacksmith", { ...config, REQUEST: "", GITHUB_EVENT_NAME: "push" });
      route("blacksmith", { ...config, GITHUB_REF: "refs/tags/v1", PROTECTED: "false" });
      route("github", { ...config, REQUEST: "github" });
      route("github", { ...config, REQUEST: "vm" });
      route("github", { ...config, GITHUB_EVENT_NAME: "pull_request" });
      route("github", { ...config, GITHUB_EVENT_NAME: "pull_request_target" });
    });

    test("rejects pull requests and refs outside the private VM policy", () => {
      for (const mode of ["vm", "blacksmith"]) {
        route("github", { REQUEST: mode, GITHUB_EVENT_NAME: "pull_request" });
      }
      for (const options of [
        { PRIVATE: "false" },
        { PROTECTED: "false" },
        { VM_REPO: "" },
        { VM_REPO: "org/elsewhere" },
        { GITHUB_REF: "refs/heads/topic" },
      ])
        route("github", { REQUEST: "vm", ...options });
    });

    test("only Release can use the VM for the exact protected release tag", () => {
      const tag = { REQUEST: "vm", GITHUB_REF: "refs/tags/v1" };
      route(name === "release" ? "vm" : "github", { ...tag, VM_TAG: tag.GITHUB_REF });
      route("github", { ...tag, VM_TAG: "refs/tags/v2" });
      route("github", { ...tag, VM_TAG: tag.GITHUB_REF, PROTECTED: "false" });
      route("github", tag);
    });
  });
}

test("archive replay rejects a mismatched workspace or missing row before it runs a command", () => {
  const script = join(import.meta.dir, "../../scripts/testing/suite.ts");
  const suite = join(dir, "suite");
  mkdirSync(suite);
  const plan = join(suite, "plan.json");
  const replay = (row: string, workspace = realpathSync(join(import.meta.dir, "../.."))) => {
    const build = { mode: "ci", head: "current", os: process.platform, arch: process.arch, workspace };
    writeFileSync(plan, JSON.stringify({ build, tasks: [] }));
    return shell('bun "' + script + '" replay', { MODE: "ci", ROW: row, GITHUB_SHA: "current" });
  };
  const wrong = replay("default", "/other");
  expect(wrong.code).not.toBe(0);
  expect(wrong.err).toContain("workspace differs");
  const missing = replay("default");
  expect(missing.code).not.toBe(0);
  expect(missing.err).toContain("Missing planned test");
});

test("model children receive verified executables and cannot fall back to Cargo", async () => {
  const workspace = realpathSync(join(import.meta.dir, "../.."));
  const build = { mode: "ci", head: "current", os: process.platform, arch: process.arch, workspace };
  const suite = join(dir, "suite");
  const bins = join(suite, "seed");
  mkdirSync(bins, { recursive: true });
  const stub = (path: string, script: string) =>
    writeFileSync(path, "#!/bin/sh\nset -eu\n" + script + "\n", { mode: 0o755 });
  for (const name of ["talia", "replay"]) writeFileSync(join(bins, name), "fixture");
  stub(join(dir, "cargo"), 'touch "$RUNNER_TEMP/rebuilt"; exit 91');
  stub(
    join(dir, "python3"),
    [
      'test "$1" = -B && test "$2" = tests/symbolic-seeds/run.py || exit 92',
      'test "$TALIA_SEED_BIN_DIR" = "$RUNNER_TEMP/suite/seed"',
      'test -x "$TALIA_SEED_BIN_DIR/talia" && test -x "$TALIA_SEED_BIN_DIR/replay" || exit 93',
      'echo "seed payload received"',
    ].join("\n"),
  );
  // The real check_reports.sh wrapper reaches Bun only after the optional Cargo build.
  stub(
    join(dir, "bun"),
    [
      'test "$1" = scripts/testing/report_mutations.ts',
      'test "$STOPS_TALIA" = "$RUNNER_TEMP/suite/seed/talia"',
      'test -x "$STOPS_TALIA"',
      'echo "report payload received"',
    ].join("\n"),
  );
  for (const lane of ["seeds", "reports"] as const) {
    const row = { lane, id: "", name: lane, count: 1, single: false, jvm: false, lean: false, shard: 0 };
    const task = { row, filter: "" };
    row.id = replayId(task, await payloadDigest(suite, lane));
    writeFileSync(join(suite, "plan.json"), JSON.stringify({ build, tasks: [task] }));
    const result = shell('"$RUNTIME" "$SCRIPT" replay', {
      RUNTIME: process.execPath,
      SCRIPT: join(workspace, "scripts/testing/suite.ts"),
      PATH: dir + ":/usr/bin:/bin",
      MODE: "ci",
      ROW: row.id,
      GITHUB_SHA: "current",
    });
    expect(existsSync(join(dir, "rebuilt"))).toBe(false);
    expect(result.code, result.err).toBe(0);
    expect(result.out).toContain(lane === "seeds" ? "seed payload received" : "report payload received");
  }
});
