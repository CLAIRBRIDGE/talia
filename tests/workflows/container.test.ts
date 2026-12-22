import { afterEach, expect, test } from "bun:test";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { evaluate } from "../../scripts/ci/expressions.ts";
import { readRules, select } from "../../scripts/testing/select_tests.ts";

type Step = {
  run?: string;
  uses?: string;
  with?: Record<string, string | boolean | number>;
  env?: Record<string, string>;
};
type Job = {
  if: string;
  env: Record<string, string>;
  needs?: string;
  permissions?: Record<string, string>;
  steps: Step[];
  "runs-on": string;
  strategy: { matrix: { include: { platform: string; runner: string }[] } };
};
const workflowPath = ".github/workflows/container.yml";
const root = join(import.meta.dir, "../..");
const workflow = Bun.YAML.parse(readFileSync(join(root, workflowPath), "utf8")) as {
  on: unknown;
  permissions: Record<string, string>;
  jobs: Record<string, Job>;
};
const { images, publish } = workflow.jobs;
const platforms = images.strategy.matrix.include;
const release = { draft: false, prerelease: false, tag_name: "v0.7.0", id: 7, published_at: "2026-01-01T00:00:00Z" };
const repo = "CLAIRBRIDGE/talia";
const sha = "1".repeat(40);
const event = { action: "published", repository: { full_name: repo, private: false }, release };
const github = { repository: repo, ref: "refs/tags/v0.7.0", sha, event, run_attempt: 2 };
const command = (job: Job, match: string) => job.steps.find((s) => s.run?.includes(match))?.run ?? "";

test("only published stable releases of the public repository can attempt a build", () => {
  expect(workflow.on).toEqual({ release: { types: ["published"] } });
  expect(workflow.permissions).toEqual({ contents: "read" });
  expect(images.permissions).toBeUndefined();
  expect(publish.permissions).toEqual({ contents: "read", packages: "write" });
  expect(evaluate(images.if, { github })).toBe("true");
  for (const override of [
    { repository: `${repo}-fork` },
    { ref: "refs/heads/main" },
    { event: { ...event, repository: { ...event.repository, private: true } } },
    { event: { ...event, release: { ...release, draft: true } } },
    { event: { ...event, release: { ...release, prerelease: true } } },
  ])
    expect(evaluate(images.if, { github: { ...github, ...override } })).toBe("false");
  expect(publish.needs).toBe("images");
  for (const result of ["success", "failure", "cancelled", "skipped"]) {
    expect(evaluate(publish.if, { needs: { images: { result } } })).toBe(String(result === "success"));
  }
  for (const job of [images, publish]) {
    const checkout = job.steps[0];
    expect(checkout.uses).toStartWith("actions/checkout@");
    expect(evaluate(String(checkout.with?.ref), { github })).toBe(sha);
    expect(checkout.with?.["fetch-depth"]).toBe(0);
    expect(checkout.with?.["persist-credentials"]).toBe(false);
    expect(job.steps.filter((s) => s.env?.GH_TOKEN).map((s) => s.run)).toEqual([
      job === images ? "bun scripts/ci/oci.ts download" : "bun scripts/ci/oci.ts publish",
    ]);
    for (const item of [job, ...job.steps]) expect(item).not.toHaveProperty("continue-on-error");
  }
});

test("both native smoke jobs transfer only their own image from this attempt", () => {
  expect(platforms).toEqual([
    { platform: "linux-amd64", runner: "ubuntu-24.04" },
    { platform: "linux-arm64", runner: "ubuntu-24.04-arm" },
  ]);
  const upload = images.steps.at(-1);
  expect(upload?.uses).toStartWith("actions/upload-artifact@");
  expect(upload?.with?.["if-no-files-found"]).toBe("error");
  expect(images.steps.at(-2)?.run).toContain("scripts/release/container.ts build");
  const downloads = publish.steps.filter((s) => s.uses?.startsWith("actions/download-artifact@"));
  expect(downloads).toHaveLength(2);
  expect(publish.steps.at(-1)?.run).toBe("bun scripts/ci/oci.ts publish");
  for (const matrix of platforms) {
    const ctx = { github, matrix, runner: { temp: "/tmp" } };
    const expand = (s: unknown) => String(s).replace(/\$\{\{[^}]+\}\}/g, (binding) => evaluate(binding, ctx));
    expect(expand(images["runs-on"])).toBe(matrix.runner);
    expect(expand(images.env.PLATFORM)).toBe(matrix.platform);
    const build = command(images, "scripts/release/container.ts");
    const argumentsOnly = spawnSync("/bin/bash", ["-eu", "-c", build.replace(/^bun /, "printf '%s\\n' ")], {
      encoding: "utf8",
      env: {
        PATH: "",
        PLATFORM: expand(images.env.PLATFORM),
        GITHUB_REF_NAME: release.tag_name,
        GITHUB_SHA: sha,
        RUNNER_TEMP: "/tmp/runner temp",
      },
    });
    expect(argumentsOnly.status, argumentsOnly.stderr).toBe(0);
    expect(argumentsOnly.stdout.trim().split("\n")).toEqual([
      "scripts/release/container.ts",
      "build",
      "--platform",
      matrix.platform,
      "--tag",
      release.tag_name,
      "--sha",
      sha,
      "--assets",
      "/tmp/runner temp/assets",
      "--out",
      "/tmp/runner temp/image",
    ]);
    expect(expand(upload?.with?.path)).toBe(`/tmp/image/${matrix.platform}.tar`);
    const name = expand(upload?.with?.name);
    expect(name).toBe(`image-${matrix.platform}-2`);
    const download = downloads.find((s) => expand(s.with?.name) === name);
    expect(expand(download?.with?.path)).toBe("/tmp/image");
    expect(download?.with?.["digest-mismatch"]).toBe("error");
    expect(download?.with).not.toHaveProperty("run-id");
  }
  const rules = readRules();
  for (const path of [
    workflowPath,
    "Dockerfile",
    "scripts/ci/oci.ts",
    "scripts/release/container.ts",
    "scripts/release/container.test.ts",
    "tests/workflows/container.test.ts",
  ]) {
    expect(select([path], rules), path).toEqual(["ci_scripts"]);
  }
});

// The workflow runs the real Bun entry point with only disposable CLI fixtures on PATH.
const cleanup: string[] = [];
afterEach(() => {
  for (const dir of cleanup.splice(0)) rmSync(dir, { recursive: true, force: true });
});
function fixture() {
  const temp = mkdtempSync(join(tmpdir(), "talia-oci-"));
  cleanup.push(temp);
  const bin = join(temp, "bin");
  mkdirSync(bin);
  symlinkSync(process.execPath, join(bin, "bun"));
  writeFileSync(join(temp, "event"), JSON.stringify(event));
  writeFileSync(join(temp, "calls"), "");
  for (const tool of ["gh", "git", "skopeo", "podman"]) {
    const body = `#!${process.execPath}
import { appendFileSync, writeFileSync } from "node:fs";
const args=process.argv.slice(2);
const cmd=[${JSON.stringify(tool)},...args].join(" ");
const e=process.env;
appendFileSync(e.RUNNER_TEMP+"/calls",cmd+"\\n");
if ((cmd.startsWith("podman") || cmd.startsWith("skopeo")) && e.GH_TOKEN) throw Error("unexpected token");
if(cmd==="git rev-parse HEAD") console.log(e.HEAD ?? e.GITHUB_SHA);
else if(cmd==="git rev-parse refs/tags/v0.7.0^{commit}") console.log(e.TAG ?? e.GITHUB_SHA);
else if(cmd==="gh api repos/CLAIRBRIDGE/talia/releases/tags/v0.7.0") console.log(e.RELEASE);
else if(cmd.startsWith("gh release download ")) {}
else if(cmd.startsWith("podman image inspect ")) console.log((e.PLATFORM_OVERRIDE??args[2].split(":")[1])+" "+(e.REVISION??e.GITHUB_SHA)+" 0.7.0");
else if(cmd.startsWith("podman manifest inspect ")) console.log(JSON.stringify({manifests:(e.INCOMPLETE?["amd64"]:["amd64","arm64"]).map(architecture=>({platform:{os:"linux",architecture}}))}));
else if(cmd.startsWith("podman login ")) {
 if ((await Bun.stdin.text()).trim()!=="fixture") throw Error("missing token");
 writeFileSync(args[2],"fixture");
}
else if(cmd.startsWith("skopeo inspect ")) {
 if(e.REGISTRY==="exists") process.exit(0);
 console.error(e.REGISTRY??"manifest unknown");
 process.exit(1);
}
else if(cmd.startsWith("podman manifest push ")) writeFileSync(args[args.indexOf("--digestfile")+1],"sha256:"+"a".repeat(64));
else if(!/^podman (load|manifest (create|add)) /.test(cmd)) throw Error(cmd);
`;
    writeFileSync(join(bin, tool), body, { mode: 0o755 });
  }
  return (job: Job, override: Record<string, string> = {}) => {
    const env = {
      RUNNER_TEMP: temp,
      PATH: bin,
      GH_TOKEN: "fixture",
      GITHUB_ACTOR: "maintainer",
      GITHUB_REPOSITORY: repo,
      GITHUB_SHA: sha,
      GITHUB_REF: github.ref,
      GITHUB_REF_NAME: release.tag_name,
      GITHUB_STEP_SUMMARY: join(temp, "summary"),
      GITHUB_EVENT_NAME: "release",
      GITHUB_EVENT_PATH: join(temp, "event"),
      RELEASE: JSON.stringify(release),
      ...override,
    };
    const run = spawnSync("/bin/bash", ["-eo", "pipefail", "-c", command(job, "scripts/ci/oci.ts")], {
      cwd: root,
      env,
      encoding: "utf8",
    });
    const calls = readFileSync(join(temp, "calls"), "utf8");
    expect(readdirSync(temp).filter((d) => d.startsWith("registry-"))).toEqual([]);
    return { run, calls, temp };
  };
}

test("download the checksum file and the requested release pair only", () => {
  for (const { platform } of platforms) {
    const { run, calls, temp } = fixture()(images, { PLATFORM: platform });
    expect(run.status, run.stderr).toBe(0);
    const stem = `talia-0.7.0-${platform === "linux-amd64" ? "x86_64" : "aarch64"}-unknown-linux-gnu`;
    expect(calls.trim().split("\n").at(-1)).toBe(
      `gh release download v0.7.0 --repo ${repo} --dir ${temp}/assets --pattern SHA256SUMS --pattern ${stem}.manifest.json --pattern ${stem}.tar.gz`,
    );
  }
});

test.each(["manifest unknown", "NAME_UNKNOWN"])(
  "only a new version receives one complete OCI index (%s)",
  (REGISTRY) => {
    const { run, calls, temp } = fixture()(publish, { REGISTRY });
    expect(run.status, run.stderr).toBe(0);
    const lines = calls.trim().split("\n");
    for (const { platform } of platforms) {
      expect(lines).toContain(`podman load --input ${temp}/image/${platform}.tar`);
      expect(lines).toContain(
        `podman manifest add localhost/talia:publish containers-storage:localhost/talia:${platform}`,
      );
    }
    expect(lines.filter((s) => s.startsWith("podman manifest push "))).toHaveLength(1);
    expect(lines.at(-1)).toContain("podman manifest push --all --format oci");
    expect(lines.at(-1)).toEndWith("docker://ghcr.io/clairbridge/talia:0.7.0");
    expect(readFileSync(join(temp, "summary"), "utf8")).toContain(`sha256:${"a".repeat(64)}`);
  },
);

test("reject changed provenance, incomplete or replaced releases, wrong images and unsafe registry results", () => {
  const cases: Record<string, string>[] = [
    { GITHUB_EVENT_NAME: "pull_request" },
    { GITHUB_REPOSITORY: `${repo}-fork` },
    { GITHUB_REF: "refs/heads/main" },
    { GITHUB_REF_NAME: "v1.0.0-beta", GITHUB_REF: "refs/tags/v1.0.0-beta" },
    { HEAD: "bad" },
    { TAG: "bad" },
    ...[{ id: 9 }, { prerelease: true }, { draft: true }, { published_at: null }, { tag_name: "v0.7.1" }].map((m) => ({
      RELEASE: JSON.stringify({ ...release, ...m }),
    })),
    { INCOMPLETE: "1" },
    { REVISION: "bad" },
    { PLATFORM_OVERRIDE: "linux-amd64" },
    { REGISTRY: "exists" },
    { REGISTRY: "unauthorized" },
    { REGISTRY: "denied: name unknown" },
    { REGISTRY: "warning: manifest unknown\nfatal: bad credentials" },
    { REGISTRY: "transport error" },
  ];
  for (const row of cases) {
    const { run, calls } = fixture()(publish, row);
    expect(run.status, JSON.stringify(row)).not.toBe(0);
    expect(calls).not.toContain("podman manifest push");
  }
});
