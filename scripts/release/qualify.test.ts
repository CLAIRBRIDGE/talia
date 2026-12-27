import { afterEach, beforeEach, describe, expect, test } from "bun:test";
import { execFileSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import type { Jobs } from "../ci/result.ts";
import {
  COMMANDS,
  checkSupplement,
  NAMESPACE,
  PLATFORMS,
  type Platform,
  report,
  SIGNERS,
  SUPPLEMENT,
  sign,
  source,
  subsystemFilter,
  treeHash,
} from "./provenance.ts";
import { hosted, hostedScoped, local, localScoped, platformOf } from "./qualify.ts";

const revision = { commit: "c".repeat(40), tree: "b".repeat(40) };
const url = "https://github.com/CLAIRBRIDGE/talia/actions/runs/1/attempts/2";
const env = {
  GITHUB_REPOSITORY: "CLAIRBRIDGE/talia",
  GITHUB_ACTIONS: "true",
  GITHUB_SHA: revision.commit,
  GITHUB_EVENT_NAME: "workflow_dispatch",
  GITHUB_RUN_ID: "1",
  GITHUB_RUN_ATTEMPT: "2",
};
const jobs = (): Jobs => {
  const build = (lane: string, suite: string) => {
    const row = { lane, id: lane, name: lane, single: false, jvm: true, lean: lane === "release", shard: 0, count: 2 };
    return { result: "success", outputs: { suite, matrix: JSON.stringify([row]), total: "2", qualification: "true" } };
  };
  const gate = build("release", "1");
  return {
    gate: { ...gate, outputs: { ...gate.outputs, inventory: "3" } },
    hooks: build("hooks", "2"),
    release: { result: "success" },
    featured: { result: "success" },
    conformance: { result: "success", outputs: { supplement: "4" } },
  };
};
test("native ARM evidence binds both complete test profiles and conformance to the current workflow attempt", () => {
  for (const name of ["linux-arm64", "macos-arm64"] as const) {
    const data = hosted(name, revision, url, jobs(), env);
    expect(data.platform).toBe(name);
    expect(data.evidence).toEqual({
      run: url,
      releaseArchive: "1",
      hooksArchive: "2",
      supplement: "4",
      releaseTests: "2",
      hooksTests: "2",
    });
    expect(() => platformOf(name, "linux-x64")).toThrow("Expected native");
  }
  const run = (needs: Jobs, params = env) => hosted("linux-arm64", revision, url, needs, params);
  for (const job of Object.keys(jobs())) {
    for (const result of ["skipped", "failure", "cancelled", undefined]) {
      const needs = jobs();
      if (result) needs[job].result = result;
      else delete needs[job];
      expect(() => run(needs)).toThrow();
    }
  }
  for (const [job, edits] of [
    ["hooks", { qualification: "false" }],
    ["gate", { total: "3" }],
    ["conformance", { supplement: "2" }],
  ] as const) {
    const needs = jobs();
    needs[job].outputs = { ...needs[job].outputs, ...edits };
    expect(() => run(needs)).toThrow();
  }
  for (const edit of [
    { GITHUB_SHA: "a".repeat(40) },
    { GITHUB_RUN_ATTEMPT: "3" },
    { GITHUB_EVENT_NAME: "pull_request" },
    { GITHUB_ACTIONS: "false" },
  ])
    expect(() => run(jobs(), { ...env, ...edit })).toThrow("current qualification");
});

test("a matching workflow attempt from another repository cannot qualify a release", () => {
  for (const repo of ["CLAIRBRIDGE/talia-fork", "example/talia"]) {
    const run = url.replace(env.GITHUB_REPOSITORY, repo);
    const foreign = { ...env, GITHUB_REPOSITORY: repo };
    expect(() => hosted("linux-arm64", revision, run, jobs(), foreign)).toThrow("qualification evidence");
  }
});

describe("local qualification", () => {
  let repo: string;
  let folder: string;
  let out: string;
  const storage = { RUNNERS: "runner", BUILD: "build", OUT: "storage" };
  const supplement = () => ({
    format: 1,
    host: { system: "Linux", machine: "x86_64" },
    profile: "release-supplement",
    unrun: [],
    passed: true,
    inputs_unchanged: true,
    steps: SUPPLEMENT.map((name) => ({ name, returncode: 0 })),
  });
  const git = (...args: string[]) =>
    execFileSync("git", args, { cwd: repo, env: { HOME: folder, PATH: process.env.PATH, GIT_CONFIG_NOSYSTEM: "1" } });
  beforeEach(() => {
    folder = mkdtempSync(join(tmpdir(), "talia-qualification-"));
    repo = join(folder, "repo");
    out = join(repo, "artifacts", "with spaces");
    mkdirSync(repo);
    git("init", "-q");
    writeFileSync(join(repo, ".gitignore"), "/artifacts/\n");
    git("add", ".gitignore");
    git(
      "-c",
      "user.name=Test",
      "-c",
      "user.email=test@example.org",
      "-c",
      "commit.gpgsign=false",
      "commit",
      "-q",
      "-m",
      "fixture",
    );
  });
  afterEach(() => rmSync(folder, { recursive: true, force: true }));

  const fake = (cmd: string[]) => {
    if (cmd.at(-1) === out) {
      mkdirSync(out, { recursive: true });
      writeFileSync(join(out, "profile.json"), JSON.stringify(supplement()));
    }
  };

  test("records only after all seven commands including storage and a fresh complete supplement", () => {
    const commands: string[] = [];
    const file = join(out, "linux-x64.json");
    local(
      repo,
      out,
      (_, cmd, variables) => {
        expect(existsSync(file)).toBe(false);
        expect(variables.TALIA_REQUIRE_TOOLS).toBe("1");
        expect(variables.RUST_MIN_STACK).toBe(commands.length ? undefined : "16777216");
        expect(variables.CARGO_NET_OFFLINE).toBe(commands.length ? undefined : "true");
        commands.push(cmd.map((arg) => (arg === out ? "OUT" : arg)).join(" "));
        fake(cmd);
      },
      storage,
    );
    expect(commands).toEqual([...COMMANDS.release]);
    const data = JSON.parse(readFileSync(file, "utf8"));
    expect(data.tree).toBe(source(repo).tree);
    expect(data.evidence.profileSha256).toBe(checkSupplement(join(out, "profile.json"), "linux-x64"));
    expect(() => local(repo, out, () => {}, storage)).toThrow("already exists");
  });

  test("rejects absent prerequisites, failed commands, dirty sources and unsafe paths", () => {
    expect(() => local(repo, out, () => {}, {})).toThrow("RUNNERS");
    expect(() => local(repo, join(repo, "publish"), () => {}, storage)).toThrow("ignored directory");
    for (const step of ["test-storage", "fuzz-replay"]) {
      expect(() =>
        local(
          repo,
          out,
          (_, cmd) => {
            fake(cmd);
            if (cmd.includes(step)) throw Error(step);
          },
          storage,
        ),
      ).toThrow(step);
      expect(existsSync(join(out, "linux-x64.json"))).toBe(false);
    }
    const mutate = () => writeFileSync(join(repo, "new"), "dirty");
    expect(() => local(repo, join(folder, "other"), mutate, storage)).toThrow("changes");
    expect(() =>
      local(
        repo,
        join(folder, "other"),
        () => {
          throw Error("started");
        },
        storage,
      ),
    ).toThrow("changes");
  });

  test("accepts only the complete supplement on the correct native platform", () => {
    const file = join(folder, "profile.json");
    const good = supplement();
    for (const edit of [
      { profile: "release" },
      { unrun: ["build"] },
      { passed: false },
      { inputs_unchanged: false },
      { steps: good.steps.slice(1) },
      { steps: good.steps.with(1, good.steps[0]) },
      { steps: good.steps.with(0, { name: SUPPLEMENT[0], returncode: 1 }) },
    ]) {
      writeFileSync(file, JSON.stringify({ ...good, ...edit }));
      expect(() => checkSupplement(file, "linux-x64")).toThrow();
    }
    writeFileSync(file, JSON.stringify(good));
    expect(() => checkSupplement(file, "linux-arm64")).toThrow();
    for (const [name, host] of [
      ["linux-arm64", { system: "Linux", machine: "aarch64" }],
      ["macos-arm64", { system: "Darwin", machine: "arm64" }],
    ] as const) {
      writeFileSync(file, JSON.stringify({ ...good, host }));
      expect(checkSupplement(file, name)).toHaveLength(64);
    }
  });

  test("localScoped runs only the scoped release tests and refuses core diffs", () => {
    const key = join(folder, "id_ed25519");
    execFileSync("ssh-keygen", ["-q", "-t", "ed25519", "-N", "", "-C", "", "-f", key]);
    const [kind, data] = readFileSync(`${key}.pub`, "utf8").split(/\s+/);
    mkdirSync(join(repo, ".github"), { recursive: true });
    writeFileSync(join(repo, SIGNERS), `owner@example.org namespaces="${NAMESPACE}" ${kind} ${data}\n`);
    git("add", "-A");
    git(
      "-c",
      "user.name=Test",
      "-c",
      "user.email=test@example.org",
      "-c",
      "commit.gpgsign=false",
      "commit",
      "-q",
      "-m",
      "base",
    );
    const baseCommit = execFileSync("git", ["rev-parse", "HEAD"], { cwd: repo, encoding: "utf8" }).trim();
    const baseRev = source(repo);
    const prof = join(folder, "profile.json");
    writeFileSync(prof, JSON.stringify(supplement()));
    const reports: Partial<Record<Platform, string>> = {};
    for (const [i, platform] of PLATFORMS.entries()) {
      const ev =
        platform === "linux-x64"
          ? { profileSha256: checkSupplement(prof, platform) }
          : {
              run: url,
              releaseArchive: `${i}1`,
              hooksArchive: `${i}2`,
              supplement: `${i}3`,
              releaseTests: "100",
              hooksTests: "4",
            };
      const file = join(folder, `base-${platform}.json`);
      writeFileSync(file, JSON.stringify(report(platform, baseRev, ev)));
      reports[platform] = file;
    }
    sign(repo, { tier: "release", key, reports });
    git("add", "-A");
    git(
      "-c",
      "user.name=Test",
      "-c",
      "user.email=test@example.org",
      "-c",
      "commit.gpgsign=false",
      "commit",
      "-q",
      "-m",
      "base receipt",
    );
    const receiptCommit = execFileSync("git", ["rev-parse", "HEAD"], { cwd: repo, encoding: "utf8" }).trim();

    mkdirSync(join(repo, "src/mcp"), { recursive: true });
    writeFileSync(join(repo, "src/mcp/tools.rs"), "// fix\n");
    git("add", "-A");
    git(
      "-c",
      "user.name=Test",
      "-c",
      "user.email=test@example.org",
      "-c",
      "commit.gpgsign=false",
      "commit",
      "-q",
      "-m",
      "mcp fix",
    );

    const ran: string[] = [];
    const scopedOut = join(folder, "scoped-out");
    const result = localScoped(
      repo,
      receiptCommit,
      scopedOut,
      (_, cmd) => {
        ran.push(cmd.join(" "));
      },
      process.env,
      () => "17",
    );
    expect(ran).toEqual([
      "cargo build --release --locked --bin talia",
      "bun scripts/ci/check_test_hooks.ts --binary target/release/talia",
      `cargo nextest run --release --locked --no-fail-fast -E ${subsystemFilter(["workbench"])}`,
    ]);
    expect(result.baseCommit).toBe(baseCommit);
    expect(result.baseTree).toBe(treeHash(repo, baseCommit));
    expect(result.subsystems).toEqual(["workbench"]);
    expect(result.evidence).toEqual({ releaseTests: "17" });
    expect(existsSync(join(scopedOut, "linux-x64.json"))).toBe(true);

    mkdirSync(join(repo, "src/explore"), { recursive: true });
    writeFileSync(join(repo, "src/explore/mod.rs"), "// core\n");
    git("add", "-A");
    git(
      "-c",
      "user.name=Test",
      "-c",
      "user.email=test@example.org",
      "-c",
      "commit.gpgsign=false",
      "commit",
      "-q",
      "-m",
      "core",
    );
    expect(() =>
      localScoped(
        repo,
        receiptCommit,
        join(folder, "core-out"),
        () => {},
        process.env,
        () => "1",
      ),
    ).toThrow("core paths changed");
  });
});

test("hostedScoped accepts scoped ARM release runs with hooks and conformance skipped", () => {
  const base = { commit: "d".repeat(40), tree: "e".repeat(40) };
  const filter = subsystemFilter(["cli", "workbench"]);
  const scopedJobs: Jobs = {
    gate: {
      result: "success",
      outputs: {
        suite: "41",
        matrix: JSON.stringify([
          {
            lane: "release",
            id: "release",
            name: "release",
            single: false,
            jvm: false,
            lean: false,
            shard: 0,
            count: 12,
          },
        ]),
        total: "12",
        qualification: "false",
      },
    },
    release: { result: "success" },
    hooks: { result: "skipped" },
    featured: { result: "skipped" },
    conformance: { result: "skipped" },
  };
  const data = hostedScoped("linux-arm64", revision, base, ["cli", "workbench"], filter, url, scopedJobs, env);
  expect(data.scope).toBe("scoped");
  expect(data.subsystems).toEqual(["cli", "workbench"]);
  expect(data.evidence).toEqual({ run: url, releaseArchive: "41", releaseTests: "12" });
  expect(() =>
    hostedScoped(
      "linux-arm64",
      revision,
      base,
      ["cli", "workbench"],
      filter,
      url,
      { ...scopedJobs, hooks: { result: "success" } },
      env,
    ),
  ).toThrow("Unexpected hooks work");
  expect(() =>
    hostedScoped("linux-arm64", revision, base, ["cli", "workbench"], "test(cli)", url, scopedJobs, env),
  ).toThrow("does not match");
});
