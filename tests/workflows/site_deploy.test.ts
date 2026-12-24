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
import { evaluate } from "../../scripts/ci/expressions.ts";

type Step = {
  name?: string;
  run?: string;
  uses?: string;
  if?: string;
  env?: Record<string, string>;
  with?: Record<string, unknown>;
};
type Workflow = { jobs: Record<string, { if: string; steps: Step[] }> };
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

const published = (tag_name: string) => ({
  tag_name,
  draft: false,
  prerelease: false,
  published_at: "2026-01-01T00:00:00Z",
});
const installer = (tag: string) => "version=${TALIA_VERSION:-" + tag.slice(1) + "}\n";

test("prerelease events, manual RC tags, and unprotected or fork main dispatches skip production", () => {
  const enabled = (tag: string, event: string, release = published(tag)) =>
    evaluate(site.jobs.deploy.if, {
      github: {
        event_name: event,
        event: { release, repository: { fork: false } },
        ref_name: tag,
        ref: "refs/tags/" + tag,
        ref_protected: true,
      },
      inputs: { tag },
    });
  for (const event of ["release", "workflow_dispatch"]) {
    expect(enabled("v0.7.0", event)).toBe("true");
    expect(enabled("v0.8.0-rc.1", event)).toBe("false");
  }
  expect(enabled("v0.7.0", "release", { ...published("v0.7.0"), prerelease: true })).toBe("false");
  expect(enabled("v0.7.0", "release", { ...published("v0.7.0"), draft: true })).toBe("false");

  const mainEnabled = (overrides: {
    event?: string;
    ref?: string;
    protected?: boolean;
    fork?: boolean;
    tag?: string;
  }) =>
    evaluate(site.jobs.deploy.if, {
      github: {
        event_name: overrides.event ?? "workflow_dispatch",
        event: { release: {}, repository: { fork: overrides.fork ?? false } },
        ref_name: "main",
        ref: overrides.ref ?? "refs/heads/main",
        ref_protected: overrides.protected ?? true,
      },
      inputs: { tag: overrides.tag ?? "v0.7.0" },
    });
  expect(mainEnabled({})).toBe("true");
  expect(mainEnabled({ tag: "v0.8.0-rc.1" })).toBe("false");
  expect(mainEnabled({ protected: false })).toBe("false");
  expect(mainEnabled({ fork: true })).toBe("false");
  expect(mainEnabled({ ref: "refs/heads/other" })).toBe("false");
  expect(mainEnabled({ event: "release" })).toBe("false");
});

test("checkout pins tag ref on tag deploys and commit SHA on main docs deploys", () => {
  const checkout = steps.find((step) => step.uses?.startsWith("actions/checkout@"));
  expect(steps.filter((step) => step.with?.ref)).toHaveLength(1);
  expect(checkout?.with?.ref).toBe(
    "$" + "{{ startsWith(github.ref, 'refs/tags/v') && format('refs/tags/{0}', env.TAG) || github.sha }}",
  );
  expect(checkout?.with?.["persist-credentials"]).toBe(false);
  const setup = steps.findIndex((step) => step.name === "Bun 1.4.3");
  expect(setup).toBeGreaterThanOrEqual(0);
  expect(setup).toBeLessThan(steps.findIndex((step) => step.run === deploy));
  expect(steps[setup].if).toBeUndefined();
  expect(steps[setup].run).toContain("shasum -a 256 -c -");
  expect(steps[setup].run).toContain('"$GITHUB_PATH"');
  expect(deploy).toContain("bun scripts/release/newest_release.ts");
  const mainBuild = command(steps, "Build site from main with pinned release binaries");
  expect(mainBuild).toContain("bun scripts/release/newest_release.ts");
  expect(mainBuild).toContain("out/install");
  expect(mainBuild).toContain("out/talia/talia.wasm");
  expect(mainBuild).toContain("bun run talia:verify-wasm");
});

test("only the production deployment gets Cloudflare secrets and it fetches no tools", () => {
  const holders = steps.filter((step) => JSON.stringify(step).includes("secrets.CLOUDFLARE_API_TOKEN"));
  expect(holders).toHaveLength(1);
  const [holder] = holders;
  expect(holder.name).toBe("Deploy to Cloudflare");
  expect(holder.env?.CLOUDFLARE_ACCOUNT_ID).toBe("$" + "{{ secrets.CLOUDFLARE_ACCOUNT_ID }}");
  expect(JSON.stringify(site).match(/secrets\./g)).toHaveLength(2);
  expect(holder.if).toBe("steps.site.outputs.deploy == 'true' || steps.main_site.outputs.deploy == 'true'");
  expect(holder.run).toContain("bun x --no-install wrangler pages deploy out ");
  expect(holder.run).not.toContain("bunx ");
  expect(holder.run).toContain("--branch main");
  for (const word of ["curl", "bun install", "bun add", "npm", "gh "])
    expect(JSON.stringify(holder)).not.toContain(word);
});

test("the final check distinguishes this build from a preview by its index and pinned installer", () => {
  const check = command(steps, "talia.run serves this build, with the pinned install script");
  expect(steps.at(-1)?.run).toBe(check);
  expect(check).toContain('https://talia.run/index.txt &&\n    cmp "$RUNNER_TEMP/served-index.txt" site/out/index.txt');
  expect(check).toContain('https://talia.run/install &&\n    cmp "$RUNNER_TEMP/served-install.sh" site/out/install');
  expect(check).toContain("talia.run does not serve this build: the deploy may have become a preview");
  expect(deploy).toContain("test -f site/out/index.txt");
  expect(deploy).toContain("cmp scripts/install.sh site/out/install");
});

describe("deploy the site packaged and verified by Release", () => {
  let dir: string;
  const path = (name: string) => join(dir, name);
  const tag = "v0.7.0";
  const archive = "talia-site-0.7.0.tar.gz";
  const sums = "assets/SHA256SUMS";
  const stub = `
    set -euo pipefail
    git() { echo "$HEAD_SHA"; }
    curl() {
      [[ "$4" == -o && "$6" == https://talia.run/* ]] || return 1
      cp "$PRODUCTION/$(basename "$6")" "$5"
    }
    sleep() { return 1; }
    gh() {
      if [[ "$*" == "api --paginate --slurp repos/$REPO/releases?per_page=100" ]]; then
        echo "$RELEASES"
        return
      fi
      case "$1 $2" in
        "run download") [[ "$*" == *"--name site-out-2" ]] || return 1
          cp talia-site-*.tar.gz qualified/site/ ;;
        "release download") touch downloaded; cp "assets/$archive" assets/SHA256SUMS "$RUNNER_TEMP/" ;;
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
        RELEASES: JSON.stringify([[published(tag)]]),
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
        ...overrides,
      },
      timeout: 5000,
    });
    expect(result.success, result.stdout.toString() + result.stderr.toString()).toBe(success);
  }

  function prepare(version: string) {
    const env = { TAG: version, GITHUB_REF_NAME: version };
    for (const name of ["tmp", "site/out", "site/node_modules/.bin", "scripts/release", "assets", "qualified/site"])
      mkdirSync(path(name), { recursive: true });
    writeFileSync(
      path("site/node_modules/.bin/wrangler"),
      '#!/usr/bin/env bash\nset -euo pipefail\n[[ "$*" == *"pages deploy out"* ]] || exit 1\ncp out/index.txt out/install "$PRODUCTION/"\n',
      { mode: 0o755 },
    );
    const script = "scripts/release/newest_release.ts";
    copyFileSync(join(root, script), path(script));
    writeFileSync(path("scripts/install.sh"), installer(version));
    for (const name of ["index.html", "index.txt", ".hidden", "install"]) {
      writeFileSync(
        path(`site/out/${name}`),
        name === "install" ? installer(version) : name === "index.txt" ? "build-" + version : name,
      );
    }
    shell(pack, env);
    rmSync(path("site/out"), { recursive: true });
    shell(verify.slice(start), env);
    rmSync(path("qualified"), { recursive: true });
    rmSync(path("tmp/site-source"));
    rmSync(path("talia-site-" + version.slice(1) + ".tar.gz"));
  }
  beforeEach(() => {
    dir = mkdtempSync(join(tmpdir(), "talia-site-deploy-"));
    prepare(tag);
  });
  afterEach(() => rmSync(dir, { recursive: true, force: true }));

  test("manual rollback recovers the site solely from the release", () => {
    shell(deploy, {
      RELEASES: JSON.stringify([[published(tag)], [published("v1.0.0")]]),
    });
    expect(read(path("output"))).toBe("deploy=true\n");
    expect(read(path("site/out/.hidden"))).toBe(".hidden");
    expect(existsSync(path("site/out/site-source"))).toBe(false);
  });

  test("automatic publication skips older releases and deploys the newest one", () => {
    shell(deploy, {
      EVENT: "release",
      RELEASES: JSON.stringify([[published(tag)], [published("v1.0.0")]]),
    });
    expect(read(path("output"))).toBe("deploy=false\n");
    expect(existsSync(path("site/out"))).toBe(false);
    rmSync(path("output"));
    shell(deploy, {
      EVENT: "release",
      RELEASES: JSON.stringify([[published(tag)]]),
    });
    expect(read(path("output"))).toBe("deploy=true\n");
  });

  test("automatic selection ignores newer RC tags, drafts and releases flagged as prereleases", () => {
    const releases = [
      [published("v1.0.0-rc.1"), { ...published("v1.1.0"), prerelease: true }, { ...published("v2.0.0"), draft: true }],
      [published(tag)],
    ];
    shell(deploy, { EVENT: "release", RELEASES: JSON.stringify(releases) });
    expect(read(path("output"))).toBe("deploy=true\n");
  });

  test("manual and automatic deploy both reject nonstable targets before downloading", () => {
    for (const EVENT of ["workflow_dispatch", "release"]) {
      for (const record of [
        { ...published(tag), prerelease: true },
        { ...published(tag), draft: true },
        { ...published(tag), published_at: null },
        { ...published(tag), published_at: true },
        { ...published(tag), published_at: "invalid" },
        { ...published(tag), published_at: "2026-02-31T00:00:00Z" },
        { ...published(tag), prerelease: undefined },
        published("v0.8.0-rc.1"),
        published("v01.0.0"),
        published("v1.0"),
        published("v1.0.0+build"),
      ]) {
        writeFileSync(path("scripts/install.sh"), installer(record.tag_name));
        shell(
          deploy,
          {
            EVENT,
            TAG: record.tag_name,
            GITHUB_REF: "refs/tags/" + record.tag_name,
            RELEASES: JSON.stringify([[record]]),
          },
          false,
        );
        expect(existsSync(path("downloaded"))).toBe(false);
      }
    }
    expect(existsSync(path("output"))).toBe(false);
  });

  test("a stable release cannot ship an RC installer", () => {
    writeFileSync(path("scripts/install.sh"), installer("v0.8.0-rc.1"));
    shell(deploy, {}, false);
    expect(existsSync(path("downloaded"))).toBe(false);
  });

  test("automatic stable upgrades and manual rollback move the served index and installer together", () => {
    const publish = command(steps, "Deploy to Cloudflare");
    const check = command(steps, "talia.run serves this build, with the pinned install script");
    const next = "v0.7.1";
    const production = path("production");
    mkdirSync(production);
    const simulate = (version: string, EVENT: string, tags: string[]) => {
      const env = {
        TAG: version,
        GITHUB_REF: "refs/tags/" + version,
        EVENT,
        RELEASES: JSON.stringify([tags.map(published)]),
        PROJECT: "fixture",
        PRODUCTION: production,
      };
      shell(deploy, env);
      expect(read(path("output"))).toBe("deploy=true\n");
      shell("cd site\n" + publish, env);
      shell(check, env);
      expect(read(join(production, "index.txt"))).toBe("build-" + version);
      expect(read(join(production, "install"))).toBe(installer(version));
      rmSync(path("site/out"), { recursive: true });
      rmSync(path("output"));
    };
    simulate(tag, "release", [tag]);
    const previous = dir;
    try {
      dir = path("next");
      prepare(next);
      simulate(next, "release", [tag, next]);
    } finally {
      dir = previous;
    }
    simulate(tag, "workflow_dispatch", [tag, next]);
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
      { RELEASES: JSON.stringify([[published("v1.0.0")]]) },
      { GITHUB_REF: "refs/heads/main" },
    ]) {
      shell(deploy, overrides, false);
    }
    expect(existsSync(path("site/out"))).toBe(false);
  });

  test("a correct checksum cannot hide the wrong embedded tag", () => {
    writeFileSync(path("scripts/install.sh"), installer("v1.0.0"));
    const renamed = "talia-site-1.0.0.tar.gz";
    renameSync(path(`assets/${archive}`), path(`assets/${renamed}`));
    writeFileSync(path(sums), read(path(sums)).replace(archive, renamed));
    shell(
      deploy,
      {
        TAG: "v1.0.0",
        GITHUB_REF: "refs/tags/v1.0.0",
        RELEASES: JSON.stringify([[published("v1.0.0")]]),
      },
      false,
    );
    expect(existsSync(path("site/out"))).toBe(false);
  });

  test("pinned docs mode validates published stable tags on main and ignores main installer version", () => {
    writeFileSync(path("scripts/install.sh"), installer("v0.8.0-rc.1"));
    shell('test "$(printf "%s" "$RELEASES" | MODE=pin bun scripts/release/newest_release.ts)" = "v0.7.0"', {
      GITHUB_REF: "refs/heads/main",
      EVENT: "workflow_dispatch",
      TAG: "v0.7.0",
    });
    for (const bad of [
      { TAG: "v0.8.0-rc.1" },
      {
        TAG: "v0.7.0",
        RELEASES: JSON.stringify([[{ ...published("v0.7.0"), draft: true }]]),
      },
      { TAG: "v0.7.0", GITHUB_REF: "refs/heads/other" },
      { TAG: "v0.7.0", EVENT: "release" },
    ]) {
      shell(
        'printf "%s" "$RELEASES" | MODE=pin bun scripts/release/newest_release.ts',
        {
          GITHUB_REF: "refs/heads/main",
          EVENT: "workflow_dispatch",
          ...bad,
        },
        false,
      );
    }
  });
});
