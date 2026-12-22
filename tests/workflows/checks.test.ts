import { expect, test } from "bun:test";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { evaluate } from "../../scripts/ci/expressions.ts";

type Step = { run?: string; uses?: string; with?: Record<string, string>; env?: Record<string, string>; if?: string };
const workflow = Bun.YAML.parse(readFileSync(".github/workflows/ci.yml", "utf8")) as {
  jobs: Record<string, { steps: Step[] }>;
};
function step(job: string, task: string) {
  const item = workflow.jobs[job].steps.find((s) => s.run === "bun scripts/ci/checks.ts " + task);
  if (!item?.run || !item.env) throw Error("Missing " + job + " " + task);
  return { run: item.run, env: item.env, if: item.if };
}

test("both native paths use the built CLI, and a failed report check stops the step", () => {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "talia-checks-")));
  try {
    mkdirSync(join(dir, "scripts/ci"), { recursive: true });
    mkdirSync(join(dir, "site"));
    copyFileSync("scripts/ci/checks.ts", join(dir, "scripts/ci/checks.ts"));
    for (const name of ["rustup", "just", "bun"]) {
      writeFileSync(
        join(dir, name),
        `#!/bin/sh
if [ "$1" = scripts/ci/checks.ts ]; then exec "$REAL_BUN" "$@"; fi
echo "$PWD $TALIA_BIN ${name} $*"
test "$*" != "$FAIL" || exit 19
`,
        { mode: 0o755 },
      );
    }
    for (const job of ["fast", "linux-checked"]) {
      const item = step(job, "records");
      const binary = item.env.TALIA_BIN;
      expect(binary).toEndWith("/talia");
      expect(item.env.TALIA_REQUIRE_TOOLS).toBe("1");
      const invoke = (site: boolean, FAIL = "") =>
        Bun.spawnSync(["bash", "-ec", item.run], {
          cwd: dir,
          env: {
            PATH: dir + ":" + process.env.PATH,
            REAL_BUN: process.execPath,
            TALIA_BIN: binary,
            FAIL,
            CHECK_SITE: evaluate(item.env.CHECK_SITE, { needs: { classify: { outputs: { site: String(site) } } } }),
          },
        });
      expect(item.if).toBe("needs.classify.outputs.records == 'true'");
      const normal = invoke(false);
      expect(normal.exitCode, normal.stderr.toString()).toBe(0);
      expect(normal.stdout.toString().trim().split("\n")).toEqual(
        ["install --frozen-lockfile", "run talia:verify", "run check-doc-reports"].map(
          (cmd) => `${dir}/site ${dir}/${binary} bun ${cmd}`,
        ),
      );
      const full = invoke(true);
      expect(full.exitCode, full.stderr.toString()).toBe(0);
      expect(full.stdout.toString()).toContain(`${dir} ${binary} just site-check`);
      const failed = invoke(false, "run talia:verify");
      expect(failed.exitCode).toBe(19);
      expect(failed.stdout.toString()).not.toContain("check-doc-reports");
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("the selected base reaches the preview and the correct remaining lane", () => {
  const preview = step("classify", "preview");
  const remaining = step("fast", "remaining");
  const base = "a".repeat(40);
  expect(evaluate(preview.env.BASE, { steps: { plan: { outputs: { base } } } })).toBe(base);
  for (const lanes of ["[]", '["default","tools"]']) {
    const needs = { classify: { outputs: { base, lanes } } };
    expect(evaluate(remaining.env.BASE, { needs })).toBe(base);
    expect(evaluate(remaining.env.LANE, { needs })).toBe(lanes === "[]" ? "local" : "extras");
  }
  const setup = workflow.jobs.fast.steps.find((s) => s.uses === "./.github/actions/setup-talia");
  if (!setup?.with?.tools) throw Error("Missing setup-talia tools input in fast");
  for (const lanes of ["[]", '["default","reports","seeds","tools"]']) {
    for (const tools of ["true", "false"]) {
      expect(evaluate(setup.with.tools, { needs: { classify: { outputs: { lanes, tools } } } })).toBe(tools);
    }
  }
});

test("remaining checks pass absolute TALIA_BIN and TALIA_FUZZ_BIN from fast into select_tests", () => {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "talia-remaining-")));
  try {
    mkdirSync(join(dir, "scripts/ci"), { recursive: true });
    copyFileSync("scripts/ci/checks.ts", join(dir, "scripts/ci/checks.ts"));
    for (const name of ["rustup", "bun"]) {
      writeFileSync(
        join(dir, name),
        `#!/bin/sh
if [ "$1" = scripts/ci/checks.ts ]; then exec "$REAL_BUN" "$@"; fi
echo "$TALIA_BIN|$TALIA_FUZZ_BIN|${name} $*"
`,
        { mode: 0o755 },
      );
    }
    const item = step("fast", "remaining");
    const base = "c".repeat(40);
    const result = Bun.spawnSync(["bash", "-ec", item.run], {
      cwd: dir,
      env: {
        PATH: dir + ":" + process.env.PATH,
        REAL_BUN: process.execPath,
        BASE: base,
        LANE: "extras",
        TALIA_BIN: item.env.TALIA_BIN,
        TALIA_REQUIRE_TOOLS: item.env.TALIA_REQUIRE_TOOLS,
      },
    });
    expect(result.exitCode, result.stderr.toString()).toBe(0);
    const absBin = `${dir}/${item.env.TALIA_BIN}`;
    expect(result.stdout.toString().trim().split("\n")).toEqual([
      `${item.env.TALIA_BIN}||rustup target add wasm32-unknown-unknown`,
      `${absBin}|${absBin}|bun scripts/testing/select_tests.ts --changed ${base}..HEAD --ci --lane extras --run`,
    ]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
