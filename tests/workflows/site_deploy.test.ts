import { afterEach, beforeEach, describe, expect, test } from "bun:test";
import {
  copyFileSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  renameSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";

type Step = {
  name?: string;
  run?: string;
  uses?: string;
  if?: string;
  env?: Record<string, string>;
  with?: Record<string, unknown>;
};
type Workflow = { jobs: Record<string, { steps: Step[] }> };
const root = join(import.meta.dir, "../..");
const read = (file: string) => readFileSync(file, "utf8");
const workflow = (name: string) => Bun.YAML.parse(read(join(root, ".github/workflows", name))) as Workflow;
const release = workflow("release.yml").jobs;
const site = workflow("site-deploy.yml");
const steps = site.jobs.deploy.steps;

function command(steps: Step[], name: string) {
  const step = steps.find((step) => step.name === name);
  if (!step?.run) throw new Error(`Expected a shell command for ${name}`);
  return step.run;
}

const deploy = command(steps, "The checked site of the tag");
const pack = command(release.wasm.steps, "Package the checked site");
const verify = command(release.draft.steps, "Verify the archives and make one SHA256SUMS");
const start = verify.indexOf('gh run download "$GITHUB_RUN_ID" --repo "$REPO" --dir qualified/site');
if (start < 0) throw new Error("Missing the checked site download in the draft step");

test("checkout uses the full tag ref and pinned Bun is available before release selection", () => {
  const checkout = steps.find((step) => step.uses?.startsWith("actions/checkout@"));
  expect(steps.filter((step) => step.with?.ref)).toHaveLength(1);
  expect(checkout?.with?.ref).toBe("refs/tags/$" + "{{ env.TAG }}");
  expect(checkout?.with?.["persist-credentials"]).toBe(false);
  const setup = steps.findIndex((step) => step.name === "Bun 1.4.3");
  expect(setup).toBeGreaterThanOrEqual(0);
  expect(setup).toBeLessThan(steps.findIndex((step) => step.run === deploy));
  expect(steps[setup].if).toBeUndefined();
  expect(steps[setup].run).toContain("shasum -a 256 -c -");
  expect(steps[setup].run).toContain('"$GITHUB_PATH"');
  expect(deploy).toContain("bun scripts/release/newest_release.ts");
});

test("only the production deployment gets Cloudflare secrets and it fetches no tools", () => {
  const holders = steps.filter((step) => JSON.stringify(step).includes("secrets.CLOUDFLARE_API_TOKEN"));
  expect(holders).toHaveLength(1);
  const [holder] = holders;
  expect(holder.name).toBe("Deploy to Cloudflare");
  expect(holder.env?.CLOUDFLARE_ACCOUNT_ID).toBe("$" + "{{ secrets.CLOUDFLARE_ACCOUNT_ID }}");
  expect(JSON.stringify(site).match(/secrets\./g)).toHaveLength(2);
  expect(holder.if).toBe("steps.site.outputs.deploy == 'true'");
  expect(holder.run).toContain("bunx --no-install wrangler pages deploy out ");
  expect(holder.run).toContain("--branch main");
  for (const word of ["curl", "bun install", "bun add", "npm", "gh "])
    expect(JSON.stringify(holder)).not.toContain(word);
});

test("the final check distinguishes this build from a preview by its index and installer", () => {
  const check = command(steps, "talia.run serves this build, with the install script of the tag");
  expect(steps.at(-1)?.run).toBe(check);
  expect(check).toContain('https://talia.run/index.txt &&\n    cmp "$RUNNER_TEMP/served-index.txt" site/out/index.txt');
  expect(check).toContain('https://talia.run/install &&\n    cmp "$RUNNER_TEMP/served-install.sh" scripts/install.sh');
  expect(check).toContain("talia.run does not serve this build: the deploy may have become a preview");
  expect(deploy).toContain("test -f site/out/index.txt");
});

describe("deploy the site packaged and verified by Release", () => {
  let dir: string;
  const path = (name: string) => join(dir, name);
  const tag = "v1.0.0-beta.1";
  const archive = "talia-site-1.0.0-beta.1.tar.gz";
  const sums = "assets/SHA256SUMS";
  const stub = `
    set -euo pipefail
    git() { echo "$HEAD_SHA"; }
    gh() {
      case "$1 $2" in
        "run download") [[ "$*" == *"--name site-out-2" ]] || return 1
          cp talia-site-*.tar.gz qualified/site/ ;;
        "release view") echo "$DRAFT" ;;
        "release list") echo "$TAG"; echo "$OTHER_TAG" ;;
        "release download") cp "assets/$archive" assets/SHA256SUMS "$RUNNER_TEMP/" ;;
        *) return 1 ;;
      esac
    }
  `;

  function shell(body: string, overrides: NodeJS.ProcessEnv = {}, success = true) {
    const result = Bun.spawnSync(["bash", "-c", `${stub}\n${body}`], {
      cwd: dir,
      env: {
        PATH: `${dirname(process.execPath)}:${process.env.PATH}`,
        HOME: dir,
        TAG: tag,
        OTHER_TAG: "v1.0.0",
        GITHUB_REF_NAME: tag,
        GITHUB_REF: `refs/tags/${tag}`,
        GITHUB_SHA: "a".repeat(40),
        HEAD_SHA: "a".repeat(40),
        GITHUB_RUN_ATTEMPT: "2",
        GITHUB_RUN_ID: "42",
        REPO: "fixture",
        RUNNER_TEMP: path("tmp"),
        GITHUB_OUTPUT: path("output"),
        EVENT: "workflow_dispatch",
        DRAFT: "false",
        ...overrides,
      },
      timeout: 5000,
    });
    expect(result.success, result.stdout.toString() + result.stderr.toString()).toBe(success);
  }

  beforeEach(() => {
    dir = mkdtempSync(join(tmpdir(), "talia-site-deploy-"));
    for (const name of ["tmp", "site/out", "scripts/release", "assets", "qualified/site"])
      mkdirSync(path(name), { recursive: true });
    const script = "scripts/release/newest_release.ts";
    copyFileSync(join(root, script), path(script));
    writeFileSync(path("scripts/install.sh"), "installer");
    for (const name of ["index.html", "index.txt", ".hidden", "install"]) {
      writeFileSync(path(`site/out/${name}`), name === "install" ? "installer" : name);
    }
    shell(pack);
    rmSync(path("site/out"), { recursive: true });
    shell(verify.slice(start));
    rmSync(path("qualified"), { recursive: true });
    rmSync(path("tmp/site-source"));
    rmSync(path(archive));
  });
  afterEach(() => rmSync(dir, { recursive: true, force: true }));

  test("manual rollback recovers the site solely from the release", () => {
    shell(deploy);
    expect(read(path("output"))).toBe("deploy=true\n");
    expect(read(path("site/out/.hidden"))).toBe(".hidden");
    expect(existsSync(path("site/out/site-source"))).toBe(false);
  });

  test("automatic publication skips older releases and deploys the newest one", () => {
    shell(deploy, { EVENT: "release" });
    expect(read(path("output"))).toBe("deploy=false\n");
    expect(existsSync(path("site/out"))).toBe(false);
    rmSync(path("output"));
    shell(deploy, { EVENT: "release", OTHER_TAG: "v0.9.9" });
    expect(read(path("output"))).toBe("deploy=true\n");
  });

  test("ambiguous checksums and corrupt or missing archives prevent extraction", () => {
    const original = read(path(sums));
    const asset = path(`assets/${archive}`);
    writeFileSync(path(sums), original + original);
    shell(deploy, {}, false);
    writeFileSync(path(sums), original);
    writeFileSync(asset, "corrupt");
    shell(deploy, {}, false);
    rmSync(asset);
    shell(deploy, {}, false);
    expect(existsSync(path("site/out"))).toBe(false);
  });

  test("wrong revision, checkout, publication status or ref prevents extraction", () => {
    const other = "b".repeat(40);
    for (const overrides of [
      { GITHUB_SHA: other, HEAD_SHA: other },
      { HEAD_SHA: other },
      { DRAFT: "true" },
      { GITHUB_REF: "refs/heads/main" },
    ]) {
      shell(deploy, overrides, false);
    }
    expect(existsSync(path("site/out"))).toBe(false);
  });

  test("a correct checksum cannot hide the wrong embedded tag", () => {
    const renamed = "talia-site-1.0.0.tar.gz";
    renameSync(path(`assets/${archive}`), path(`assets/${renamed}`));
    writeFileSync(path(sums), read(path(sums)).replace(archive, renamed));
    shell(deploy, { TAG: "v1.0.0", GITHUB_REF: "refs/tags/v1.0.0" }, false);
    expect(existsSync(path("site/out"))).toBe(false);
  });
});
