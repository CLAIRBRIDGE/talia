import { expect, test } from "bun:test";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { readRules, select } from "../testing/select_tests.ts";
import { comparison, isolateTests, type Provider } from "./classify.ts";
import { checks, contracts, plan, skillContracts } from "./plan.ts";

const rules = readRules();
const selected = (...paths: string[]) => checks(paths, "base", "github", select(paths, rules));

test("contracts retain embedded examples, indented code, fence lengths and MDX components while ignoring tables and HTML layout", () => {
  for (const fragment of ["~~~tal\nmodel\n~~~", "~~~\n~~~", "    model", "\tblock"]) {
    expect(contracts(fragment)).not.toEqual([]);
  }
  for (const layout of [
    "| model |",
    "> [!NOTE]\n> example",
    "---",
    '<div align="center">\n    <p>Logo</p>\n</div>',
    '<picture>\n    <img src="a.png" />\n</picture>',
  ]) {
    expect(contracts(layout), layout).toEqual([]);
  }
  for (const jsx of ["<Demo />", '<LiveModel file="a.tal" />', "value {x}"]) {
    expect(contracts(jsx, false, true), jsx).not.toEqual([]);
    expect(contracts(jsx, false, false), jsx).toEqual([]);
  }
  expect(
    contracts('<WorkbenchShot\n  name="decision-flow"\n  alt="Decision flow"\n  caption="Caption"\n/>\n', false, true),
  ).toEqual([]);
  expect(contracts("<WorkbenchShot name={dynamic} />\n", false, true)).not.toEqual([]);
  expect(contracts("```sh\nversion=$tag\n```", true)).toEqual([]);
  for (const fence of ["talia", "json", "text", "report", "talia fragment"]) {
    const nested = "    ```" + fence + "\nmodel\n    ```";
    expect(contracts(nested, true)).not.toEqual(contracts(nested.replace("model", "other"), true));
  }
  expect(contracts("Plain prose")).toEqual(contracts("Other prose"));
  expect(contracts("~~~~tal\n~~~\nstill code\n~~~~\nprose")).toHaveLength(4);
});

test("page-only changes do not select native checks", () => {
  expect(selected("site/components/x.tsx", "site/app/example.css")).toMatchObject({
    pages: true,
    site: false,
    records: false,
  });
  for (const path of ["site/scripts/example.ts", "site/lib/example.ts", "docs/learn/example.mdx"]) {
    expect(selected("site/app/example.tsx", path)).toMatchObject({ pages: false, site: true });
  }
  for (const path of ["src/explore/new.rs", "src/cli/new.rs", "src/check.rs", "src/symbolic/new.rs"]) {
    expect(selected(path).records).toBe(true);
  }
  expect(selected("src/cli/upgrade.rs").records).toBe(false);
  expect(selected("src/serve/ui.html").records).toBe(false);
  expect(selected("serve-ui/e2e/workbench.pw.ts")).toMatchObject({ serve_ui: true, ui_only: true, records: false });
  expect(selected("serve-ui/fixtures/runs.recorded.json")).toMatchObject({ serve_ui: true, ui_only: false });
  expect(selected("serve-ui/src/sequence.ts")).toMatchObject({ serve_ui: true, ui_only: false, site: true });
  expect(selected("tests/tla-rules/example.tal")).toMatchObject({ emitter: true, proofs: true });
  expect(selected("src/view/new.rs").wasm).toBe(true);
  expect(selected("src/wasm.rs").lanes).toEqual([]);
});

test("only a workbench page check needs the browser, including when other lanes split", () => {
  for (const file of ["serve-ui/e2e/workbench.pw.ts", "serve-ui/playwright.config.ts", "serve-ui/src/grid.test.ts"])
    expect(selected(file).serve_ui).toBe(true);
  expect(selected("src/serve/http.rs", "Cargo.toml").serve_ui).toBe(true);
  expect(selected("src/cli/new.rs").serve_ui).toBe(false);
  expect(checks(["Cargo.toml"], "base", "blacksmith", ["all", "native:tool_tlc"]).serve_ui).toBe(false);
  expect(plan({ GITHUB_EVENT_NAME: "workflow_dispatch" }).serve_ui).toBe(false);
});

test("split broad selections on hosted providers and keep private VM work together", () => {
  const units = ["all", "native:tool_tlc", "lean_talia", "report_models", "symbolic_seeds"];
  for (const mode of ["github", "blacksmith", "vm"] satisfies Provider[]) {
    const result = checks(["src/check.rs"], "base", mode, units);
    expect(result.proofs).toBe(true);
    expect(result.lanes).toEqual(mode === "vm" ? [] : ["default", "reports", "seeds", "tools"]);
  }
});

test("the CLI compares actual Git trees for PRs, rewinds, renames and deletions", () => {
  const root = mkdtempSync(join(tmpdir(), "plan-"));
  const git = (...args: string[]) =>
    execFileSync(
      "git",
      ["-c", "user.name=Test", "-c", "user.email=test@example.org", "-c", "commit.gpgsign=false", ...args],
      { cwd: root, encoding: "utf8", env: { PATH: process.env.PATH, HOME: root, GIT_CONFIG_NOSYSTEM: "1" } },
    ).trim();
  try {
    git("init", "-q");
    mkdirSync(join(root, "src"));
    writeFileSync(join(root, "src", "check.rs"), "a");
    git("add", ".");
    git("commit", "-qm", "base");
    const base = git("rev-parse", "HEAD");
    git("mv", "src/check.rs", "SECURITY.md");
    git("commit", "-qm", "rename");
    const head = git("rev-parse", "HEAD");
    const manual = { GITHUB_EVENT_NAME: "workflow_dispatch", MANUAL_BASE: base };
    const cli = (env: Record<string, string>) => {
      const out = join(root, "out");
      writeFileSync(out, "");
      const run = spawnSync(process.execPath, [resolve("scripts/ci/plan.ts")], {
        cwd: root,
        encoding: "utf8",
        env: { PATH: process.env.PATH, GIT_DIR: join(root, ".git"), GIT_WORK_TREE: root, GITHUB_OUTPUT: out, ...env },
      });
      expect(run.status, run.stderr).toBe(0);
      const result = JSON.parse(run.stdout);
      expect(readFileSync(out, "utf8")).toContain("base=" + result.base + "\n");
      return result;
    };
    expect(cli(manual)).toMatchObject({ class: "engine", records: true, base });
    const pr = {
      GITHUB_EVENT_NAME: "pull_request",
      PR_BASE: base,
      DEFAULT_MODE: "blacksmith",
    };
    expect(cli(pr)).toMatchObject({ class: "engine", base, mode: "blacksmith", isolate: true });
    expect(cli({ ...pr, DEFAULT_MODE: "github" })).toMatchObject({ mode: "github", isolate: true });
    for (const MANUAL_BASE of ["HEAD~1", "0".repeat(40), head, base + "\nclass=text"]) {
      expect(() => comparison({ ...manual, MANUAL_BASE }, "github", root)).toThrow("ancestor");
    }
    expect(() => comparison({ ...manual, PARALLEL: "true" }, "github", root)).toThrow("Parallel");
    expect(() => comparison({ ...manual, MANUAL_BASE: "", PARALLEL: "true" }, "vm", root)).toThrow("Parallel");
    git("checkout", "-q", "--detach", base);
    expect(cli({ GITHUB_EVENT_NAME: "push", PUSH_BEFORE: head })).toMatchObject({ class: "engine", base: head });
    expect(() => comparison({ ...manual, MANUAL_BASE: head }, "github", root)).toThrow("ancestor");
    expect(plan({ GITHUB_EVENT_NAME: "push", PUSH_BEFORE: "0".repeat(40) })).toMatchObject({
      class: "engine",
      base: "",
      lanes: ["default"],
      site: true,
    });

    const workflow = ".github/workflows/ci.yml",
      release = "docs/reference/release-procedure.md",
      installer = "tests/python/test_install.py";
    const save = (path: string, content: string) => {
      mkdirSync(join(root, dirname(path)), { recursive: true });
      writeFileSync(join(root, path), content);
      git("add", path);
    };
    for (const path of [workflow, release, installer, "README.md", "docs/reference/cli.md"]) save(path, "before\n");
    const snapshot = () => {
      git("commit", "-qm", "fixture");
      return git("rev-parse", "HEAD");
    };
    const start = snapshot();
    const push = { GITHUB_EVENT_NAME: "push", PUSH_BEFORE: start, DEFAULT_MODE: "blacksmith" };
    save(workflow, "CI\n");
    save(installer, "installer\n");
    snapshot();
    const scripts = {
      class: "workflow",
      static: true,
      ci_scripts: true,
      readme_excerpt: false,
      pages: false,
      mode: "github",
      records: false,
      rust: false,
      recursion: false,
      lanes: [],
    };
    expect(cli(push)).toMatchObject(scripts);
    const readmeBase = git("rev-parse", "HEAD");
    save(
      "README.md",
      '<div align="center">\n    <p>Talia</p>\n</div>\n\n| A | B |\n| --- | --- |\n\n> [!NOTE]\n> Hi\n',
    );
    snapshot();
    expect(cli({ GITHUB_EVENT_NAME: "pull_request", PR_BASE: readmeBase, DEFAULT_MODE: "blacksmith" })).toMatchObject({
      class: "tooling",
      static: true,
      pages: false,
      ci_scripts: false,
      readme_excerpt: true,
      mode: "github",
      rust: false,
      recursion: false,
      wasm: false,
    });
    const metaBase = git("rev-parse", "HEAD");
    save("CHANGELOG.md", "## Unreleased\n");
    save("Dockerfile", "FROM scratch\n");
    save(".github/actionlint.yaml", "self-hosted-runner:\n  labels: []\n");
    save("scripts/biome.json", "{}\n");
    snapshot();
    expect(cli({ GITHUB_EVENT_NAME: "pull_request", PR_BASE: metaBase, DEFAULT_MODE: "blacksmith" })).toMatchObject({
      class: "tooling",
      static: true,
      pages: false,
      ci_scripts: true,
      readme_excerpt: false,
      mode: "github",
      rust: false,
      recursion: false,
      wasm: false,
    });
    save(release, "    Roll back\n```sh\ndocker pull image\n```\n");
    snapshot();
    for (const event of [push, { GITHUB_EVENT_NAME: "pull_request", PR_BASE: start }]) {
      expect(cli(event)).toMatchObject({ ...scripts, pages: true });
    }
    const python = join(root, "python3");
    writeFileSync(
      python,
      "#!" + process.execPath + "\nconsole.log(process.argv.at(-1));process.exit(Number(process.env.CODE));",
      { mode: 0o755 },
    );
    const run = (BASE: string, CODE: string) =>
      spawnSync(process.execPath, [resolve("scripts/ci/checks.ts"), "fixtures"], {
        cwd: root,
        encoding: "utf8",
        env: { BASE, CODE, PATH: root + ":" + process.env.PATH, GIT_DIR: join(root, ".git"), GIT_WORK_TREE: root },
      });
    const ok = run(start, "0");
    expect(ok.status, ok.stderr).toBe(0);
    expect(
      ok.stdout
        .trim()
        .split("\n")
        .filter((line) => line.startsWith("test_")),
    ).toEqual(["test_install.py", "test_z3_cmake.py"]);
    expect(run(start, "7").status).toBe(7);
    expect(run("", "0").status).not.toBe(0);
    for (const [path, text] of [
      [release, "```talia\nstate x: Int\n```"],
      ["docs/reference/cli.md", "talia check --bogus"],
      ["README.md", "```json\n{}\n```"],
      [".github/unregistered", "other"],
      ["tests/python/test_backend_faults.py", "other"],
      ["src/check.rs", "changed"],
    ]) {
      const prior = git("rev-parse", "HEAD");
      save(path, text);
      snapshot();
      expect(cli(push).static, path).toBe(false);
      if (path.endsWith(".py")) expect(run(start, "0").status).not.toBe(0);
      git("checkout", "-q", "--detach", prior);
    }
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("changing a workflow, composite action or CI helper selects its own checks", () => {
  const rules = readRules();
  for (const glob of [
    ".github/workflows/*.yml",
    ".github/actions/*/action.yml",
    "scripts/{ci,testing}/**/*.ts",
    "scripts/{package.json,bun.lock,biome.json,tsconfig.json}",
    "tests/workflows/*.ts",
    "scripts/z3/z3_{cmake,r2}.py",
  ]) {
    const paths = [...new Bun.Glob(glob).scanSync({ dot: true })];
    expect(paths.length, glob).toBeGreaterThan(0);
    for (const path of paths) {
      const units = select([path], rules);
      expect(units.includes("ci_scripts") || units.includes("all"), path).toBe(true);
    }
  }
});

test("new tooling modules and tests select the Bun suite outside the CI directory", () => {
  for (const path of ["scripts/release/archive.ts", "scripts/build/nested/flags.test.ts"]) {
    expect(select([path], rules)).toContain("ci_scripts");
  }
});

test("hosted CI isolates only areas that can select exclusive tests", () => {
  for (const mode of ["github", "blacksmith"] as const) {
    for (const GITHUB_EVENT_NAME of ["pull_request", "workflow_dispatch", "push"])
      expect(isolateTests({ GITHUB_EVENT_NAME }, mode)).toBe(true);
    expect(isolateTests({ GITHUB_EVENT_NAME: "pull_request_target" }, mode)).toBe(false);
    for (const path of ["src/serve/new.rs", "src/cli/new.rs", "src/explore/new.rs", "Cargo.toml"]) {
      const units = select([path], rules);
      expect(checks([path], "base", mode, units, true).lanes).toContain("default");
      expect(checks([path], "base", mode, units, false).lanes).toEqual([]);
    }
    for (const path of ["src/wasm.rs", "src/lsp/new.rs", "scripts/testing/matrix.ts", "site/components/widget.tsx"])
      expect(checks([path], "base", mode, select([path], rules), true).lanes).toEqual([]);
  }
  expect(isolateTests({ GITHUB_EVENT_NAME: "push" }, "vm")).toBe(false);
  expect(plan({ GITHUB_EVENT_NAME: "workflow_dispatch" }).lanes).toEqual(["default"]);
  expect(plan({ GITHUB_EVENT_NAME: "workflow_dispatch", PARALLEL: "true" }).lanes).toEqual([]);
});

test("library READMEs and mirrored skill docs avoid engine records and storage fan-out while preserving real triggers", () => {
  for (const path of [
    "libraries/tla/README.md",
    "libraries/LICENSE.CommunityModules",
    "libraries/tla/standard/LICENSE",
    "grammar/README.md",
    "src/backend/README.md",
    "src/serve/PROTOCOL.md",
  ]) {
    expect(checks([path], "base", "blacksmith", select([path], rules), true)).toMatchObject({
      records: false,
      site: false,
      lanes: [],
    });
  }

  for (const path of [
    "libraries/bags.tal",
    "libraries/tla/community/BagsExt.tla",
    "libraries/tla/reference-5a47802/SHA256SUMS",
    "grammar/talia.pest",
  ]) {
    expect(checks([path], "base", "blacksmith", select([path], rules), true).records, path).toBe(true);
  }

  const mirrorRelease = "skills/talia/references/docs/reference/release-procedure.md";
  expect(checks([mirrorRelease], "base", "blacksmith", select([mirrorRelease], rules), true)).toMatchObject({
    pages: false,
    records: false,
    site: false,
    lanes: [],
  });

  const paired = ["docs/reference/release-procedure.md", mirrorRelease];
  expect(checks(paired, "base", "blacksmith", select(paired, rules), true)).toMatchObject({
    pages: false,
    records: true,
    site: true,
    lanes: [],
  });

  for (const path of ["skills/talia/SKILL.md", "skills/talia/references/patterns.md", "skills/talia-audit/SKILL.md"]) {
    expect(checks([path], "base", "blacksmith", select([path], rules), true).lanes, path).toEqual([]);
  }
});

test("fast provisions JVM and Apalache for fuzz even when lanes are split, without over-installing on unrelated splits", () => {
  expect(
    checks(["tools/talia-fuzz/Cargo.lock"], "base", "blacksmith", select(["tools/talia-fuzz/Cargo.lock"], rules), true),
  ).toMatchObject({
    lanes: [],
    tools: true,
  });

  const splitWithFuzz = ["Cargo.lock", "tools/talia-fuzz/Cargo.lock", "experiments/emitter/Cargo.lock"];
  for (const mode of ["github", "blacksmith"] satisfies Provider[]) {
    const plan = checks(splitWithFuzz, "base", mode, select(splitWithFuzz, rules), true);
    expect(plan.lanes.length).toBeGreaterThan(0);
    expect(plan.tools).toBe(true);
  }

  const splitWithoutFuzz = ["Cargo.lock", "tests/fixtures/symbolic/records-tuples-holds.tal"];
  const offloaded = checks(splitWithoutFuzz, "base", "blacksmith", select(splitWithoutFuzz, rules), true);
  expect(offloaded.lanes).toEqual(["default", "seeds", "tools"]);
  expect(offloaded.tools).toBe(false);

  const vmSplit = checks(splitWithoutFuzz, "base", "vm", select(splitWithoutFuzz, rules), false);
  expect(vmSplit.lanes).toEqual([]);
  expect(vmSplit.tools).toBe(true);

  expect(
    checks(["docs/learn/tutorial.md"], "base", "blacksmith", select(["docs/learn/tutorial.md"], rules), true),
  ).toMatchObject({
    lanes: [],
    tools: true,
  });
  expect(
    checks(
      ["experiments/emitter/Cargo.lock"],
      "base",
      "blacksmith",
      select(["experiments/emitter/Cargo.lock"], rules),
      true,
    ),
  ).toMatchObject({
    lanes: [],
    tools: false,
  });
  expect(
    checks(["site/components/x.tsx"], "base", "blacksmith", select(["site/components/x.tsx"], rules), true),
  ).toMatchObject({
    pages: true,
    tools: false,
  });
});

test("skillContracts preserves tables, headings, fences, citations, and fairness phrases while ignoring prose", () => {
  const baseDoc = [
    "## 11. Show a trace",
    "",
    "| Need | Doc |",
    "| --- | --- |",
    "| Install | [install](references/docs/reference/install.md) |",
    "",
    "Run `talia serve MODEL.tal` to open the page.",
    "",
    "| Tool | Arguments | What it does |",
    "| --- | --- | --- |",
    "| `open` | `path` | Opens a model. |",
    "",
    "`models/network.tal`:",
    "",
    "```talia",
    "state x: Bool",
    "```",
    "",
    "The check holds only because of fair ship and reserve.py:15.",
  ].join("\n");
  const proseEdit = baseDoc
    .replace("to open the page.", "to open the browser workbench and POST /mcp.")
    .replace("| Install |", "| Install, `talia upgrade` |");
  expect(skillContracts(proseEdit)).toEqual(skillContracts(baseDoc));

  for (const broken of [
    baseDoc.replace("| `open` | `path` | Opens a model. |", "| `open` | `file` | Opens a model. |"),
    baseDoc.replace("## 11. Show a trace", "## 12. Show a trace"),
    baseDoc.replace("`models/network.tal`:", "`models/other.tal`:"),
    baseDoc.replace("state x: Bool", "state y: Bool"),
    baseDoc.replace("reserve.py:15", "reserve.py:16"),
    baseDoc.replace("holds only because of fair ship", "holds unconditionally"),
  ]) {
    expect(skillContracts(broken)).not.toEqual(skillContracts(baseDoc));
  }
});

test("prose-only skill markdown edits stay static while contract edits still run cli tests", () => {
  const root = mkdtempSync(join(tmpdir(), "plan-skill-"));
  const git = (...args: string[]) =>
    execFileSync(
      "git",
      ["-c", "user.name=Test", "-c", "user.email=test@example.org", "-c", "commit.gpgsign=false", ...args],
      { cwd: root, encoding: "utf8", env: { PATH: process.env.PATH, HOME: root, GIT_CONFIG_NOSYSTEM: "1" } },
    ).trim();
  const out = join(tmpdir(), `plan-skill-out-${process.pid}-${Date.now()}`);
  const runPlan = (base: string) => {
    writeFileSync(out, "");
    const run = spawnSync(process.execPath, [resolve("scripts/ci/plan.ts")], {
      cwd: root,
      encoding: "utf8",
      env: {
        PATH: process.env.PATH,
        GIT_DIR: join(root, ".git"),
        GIT_WORK_TREE: root,
        GITHUB_OUTPUT: out,
        GITHUB_EVENT_NAME: "pull_request",
        PR_BASE: base,
        DEFAULT_MODE: "blacksmith",
      },
    });
    expect(run.status, run.stderr).toBe(0);
    return JSON.parse(run.stdout);
  };
  try {
    git("init", "-q");
    mkdirSync(join(root, "skills", "talia", "references"), { recursive: true });
    mkdirSync(join(root, "site", "public", "workbench"), { recursive: true });
    mkdirSync(join(root, "tests"), { recursive: true });
    writeFileSync(join(root, "tests", "test-units.conf"), readFileSync(resolve("tests/test-units.conf")));
    const skillPath = join(root, "skills", "talia", "SKILL.md");
    const refPath = join(root, "skills", "talia", "references", "cli-and-limits.md");
    const shotPath = join(root, "site", "public", "workbench", "overview-dark.png");
    const skillText = "## 11. Workbench\n\nOpen the page.\n\n| `open` | `path` | Opens a model. |\n";
    const refText = "## Workbench\n\nStart `talia serve`.\n";
    writeFileSync(skillPath, skillText);
    writeFileSync(refPath, refText);
    writeFileSync(shotPath, "png-a");
    git("add", ".");
    git("commit", "-qm", "base");
    const base = git("rev-parse", "HEAD");

    writeFileSync(skillPath, skillText.replace("Open the page.", "Open the Workbench page or POST /mcp."));
    writeFileSync(refPath, refText.replace("Start `talia serve`.", "Start `talia serve --report FILE`."));
    git("add", ".");
    git("commit", "-qm", "skill prose");
    expect(runPlan(base)).toMatchObject({
      mode: "github",
      static: true,
      pages: false,
      records: false,
      site: false,
      rust: false,
    });

    writeFileSync(shotPath, "png-b");
    git("add", ".");
    git("commit", "-qm", "skill prose plus screenshot");
    expect(runPlan(base)).toMatchObject({
      mode: "github",
      static: true,
      pages: true,
      records: false,
      site: false,
      rust: false,
    });

    writeFileSync(
      skillPath,
      skillText.replace("| `open` | `path` | Opens a model. |", "| `open` | `file` | Opens a model. |"),
    );
    git("add", ".");
    git("commit", "-qm", "skill table contract");
    expect(runPlan(base)).toMatchObject({
      mode: "blacksmith",
      static: false,
      pages: false,
    });
  } finally {
    rmSync(out, { force: true });
    rmSync(root, { recursive: true, force: true });
  }
});
