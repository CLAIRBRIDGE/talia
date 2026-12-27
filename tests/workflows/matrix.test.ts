import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { evaluate } from "../../scripts/ci/expressions.ts";
import { checks as planChecks } from "../../scripts/ci/plan.ts";
import { type Jobs, verifyGate } from "../../scripts/ci/result.ts";
import { readRules, select } from "../../scripts/testing/select_tests.ts";

type Step = {
  name?: string;
  id?: string;
  uses?: string;
  run?: string;
  "working-directory"?: string;
  shell?: string;
  env?: Record<string, string>;
  with?: Record<string, string>;
  if?: string;
};
type Job = {
  name?: string;
  needs: string | string[];
  steps: Step[];
  strategy: {
    "fail-fast": boolean;
    "max-parallel": string;
    matrix: { include: string };
  };
  if: string;
  "runs-on": string;
  uses?: string;
  secrets?: unknown;
  environment?: unknown;
  outputs?: Record<string, string>;
};
const read = (file: string) => readFileSync(".github/" + file, "utf8");
const jobs = (name: string) =>
  (
    Bun.YAML.parse(read("workflows/" + name + ".yml")) as {
      jobs: Record<string, Job>;
    }
  ).jobs;
const ci = jobs("ci"),
  gate = jobs("gate-platform");

test("the builder installs workbench TLC once, including when test lanes split", () => {
  const setup = ci.fast.steps.find((s) => s.uses === "./.github/actions/setup-talia");
  const steps = ci.fast.steps.filter((s) => s.uses === "./.github/actions/setup-jvm");
  expect(steps).toHaveLength(1);
  const [tlc] = steps;
  expect(tlc.with?.["tlc-only"]).toBe("true");
  const verify = ci.fast.steps.find((s) => s.run === "bun scripts/ci/checks.ts ui-tlc");
  if (!setup?.with?.tools || !tlc.if || !verify?.if) throw Error("Missing conditional workbench setup");
  expect(ci.fast.steps.indexOf(verify)).toBeGreaterThan(ci.fast.steps.indexOf(tlc));
  expect(ci.fast.steps.indexOf(verify)).toBeLessThan(ci.fast.steps.findIndex((s) => s.name === "Build CI release CLI"));
  const paths = ["serve-ui/fixtures/runs.recorded.json"];
  const ui = select(paths, readRules());
  expect(ui).toContain("serve_ui");
  const cases: [string[], boolean, boolean][] = [
    [ui, false, true],
    [[...ui, "native", "native:tool_tlc"], false, true],
    [[...ui, "fuzz"], true, false],
    [["fuzz"], true, false],
    [["ci_scripts"], false, false],
  ];
  for (const [units, wantFull, wantTlc] of cases) {
    const plan = planChecks(paths, "base", "blacksmith", units, true);
    if (units.includes("native")) expect(plan.lanes).toEqual(["default", "tools"]);
    const outputs = { serve_ui: String(plan.serve_ui), tools: String(plan.tools), ui_only: String(plan.ui_only) };
    const context = { needs: { classify: { outputs } } };
    expect(evaluate(setup.with.tools, context)).toBe(String(wantFull));
    expect(evaluate(tlc.if, context)).toBe(String(wantTlc));
    expect(evaluate(verify.if, context)).toBe(String(units.includes("serve_ui")));
  }
  const uiOnlyPlan = planChecks(["serve-ui/e2e/workbench.pw.ts"], "base", "blacksmith", ui, true);
  expect(uiOnlyPlan.ui_only).toBe(true);
  const uiOnlyCtx = {
    needs: {
      classify: {
        outputs: { serve_ui: "true", tools: "false", ui_only: "true" },
      },
    },
  };
  expect(evaluate(tlc.if, uiOnlyCtx)).toBe("false");
  expect(evaluate(verify.if, uiOnlyCtx)).toBe("false");
});

test("Workbench checks reuse the builder's WASM without blocking the selected Rust jobs", () => {
  const { fast, workbench, selected } = ci;
  expect(workbench.needs).toEqual(["classify", "fast"]);
  expect(selected.needs).toEqual(["classify", "fast"]);
  expect(workbench.environment).toBeUndefined();
  expect(JSON.stringify(workbench)).not.toMatch(/secrets\.|setup-talia|cargo |just /);
  const upload = fast.steps.find((s) => s.id === "workbench");
  const download = workbench.steps.find((s) => s.uses?.startsWith("actions/download-artifact@"));
  const wasm = fast.steps.find((s) => s.run?.includes("just wasm-check"));
  if (!upload?.if || !download?.if || !wasm?.if) throw Error("Missing Workbench handoff");
  expect(fast.steps.indexOf(upload)).toBeGreaterThan(fast.steps.indexOf(wasm));
  expect(upload.with?.path).toBe("target/wasm32-unknown-unknown/wasm-release/talia.wasm");
  expect(upload.with?.["if-no-files-found"]).toBe("error");
  expect(fast.outputs?.workbench).toBe("$" + "{{ steps.workbench.outputs.artifact-id }}");
  expect(Object.keys(download.with ?? {}).sort()).toEqual(["artifact-ids", "merge-multiple", "path"]);
  const check = workbench.steps.find((s) => s.id === "checks");
  expect(check?.env?.TALIA_WASM).toBe(download.with?.path + "/talia.wasm");
  expect(check?.run).toBe("bun run check");
  expect(check?.["working-directory"]).toBe("serve-ui");
  for (const serve_ui of ["true", "false"])
    for (const id of ["", "121"]) {
      const needs = {
        classify: { outputs: { serve_ui, ui_only: "false", class: "model", wasm: "false", lanes: '["default"]' } },
        fast: { outputs: { workbench: id } },
      };
      expect(evaluate(upload.if, { needs })).toBe(serve_ui);
      expect(evaluate(wasm.if, { needs })).toBe(serve_ui);
      expect(evaluate(workbench.if, { needs })).toBe(String(serve_ui === "true" && Boolean(id)));
      expect(evaluate(download.if, { needs })).toBe(String(Boolean(id)));
      expect(evaluate(download.with?.["artifact-ids"] ?? "", { needs })).toBe(id);
      expect(evaluate(selected.if, { needs })).toBe("true");
    }
  for (const [mode, label] of [
    ["blacksmith", "blacksmith-4vcpu-ubuntu-2404"],
    ["github", "ubuntu-24.04"],
    ["vm", "test-kvm-x64"],
  ])
    expect(
      evaluate(workbench["runs-on"], {
        needs: { classify: { outputs: { mode } } },
        github: { event: { repository: { name: "test" } } },
      }),
    ).toBe(label);
});

test("Workbench traces stay private and upload only after a failed test produced files", () => {
  const collect = ci.workbench.steps.find((s) => s.id === "diagnostics");
  const upload = ci.workbench.steps.find((s) => s.uses?.startsWith("actions/upload-artifact@"));
  const failed = "failure() && ";
  if (!collect?.if?.startsWith(failed) || !upload?.if?.startsWith(failed)) throw Error("Missing failure guards");
  for (const [isPrivate, event_name, head, outcome, allowed] of [
    [true, "workflow_dispatch", "", "failure", true],
    [true, "pull_request", "owner/repo", "failure", true],
    [true, "pull_request", "other/repo", "failure", false],
    [false, "push", "", "failure", false],
    [true, "push", "", "skipped", false],
  ] as const) {
    const github = {
      event_name,
      repository: "owner/repo",
      event: { repository: { private: isPrivate }, pull_request: { head: { repo: { full_name: head } } } },
    };
    expect(evaluate(collect.if.slice(failed.length), { github, steps: { checks: { outcome } } })).toBe(String(allowed));
  }
  for (const directory of ["", "/tmp/runner/errors"]) {
    const steps = { diagnostics: { outputs: { directory } } };
    expect(evaluate(upload.if.slice(failed.length), { steps })).toBe(String(Boolean(directory)));
    expect(evaluate(upload.with?.path ?? "", { steps })).toBe(directory);
  }
  expect(Number(upload.with?.["retention-days"])).toBe(1);
});

test("Workbench browser job installs the pinned shell and runs all local units and Playwright pages", () => {
  const browser = (job: Job) => job.steps.filter((step) => step.run?.includes("install-browser"));
  expect(browser(ci.fast)).toHaveLength(0);
  expect(browser(ci.workbench)).toHaveLength(1);
  const [install] = browser(ci.workbench);
  expect(install["working-directory"]).toBe("serve-ui");
  expect(install.run?.trim().split("\n")).toEqual([
    "node --version",
    "bun install --frozen-lockfile",
    "bun run --bun install-browser --with-deps",
  ]);
  expect(install.if).toBeUndefined();
  expect(browser(ci.partition)).toHaveLength(0);
  expect(browser(ci.selected)).toHaveLength(0);

  const pkg = JSON.parse(readFileSync("serve-ui/package.json", "utf8"));
  expect(pkg.devDependencies.playwright).toMatch(/^\d+\.\d+\.\d+$/);
  expect(pkg.devDependencies["@playwright/test"]).toBe(pkg.devDependencies.playwright);
  expect(pkg.scripts.test).toBe("bun test");
  expect(pkg.scripts.check).toBe("bun run typecheck && bun run test && bun run test:pages");
  expect(pkg.scripts["test:pages"]).toContain("playwright");
  expect(pkg.scripts["install-browser"]).toBe("playwright install --only-shell chromium");
});

test("each native platform dispatches independently, retaining protected secrets only in build jobs", () => {
  const parent = jobs("gate").gate;
  expect(parent.uses).toBe("./.github/workflows/gate-platform.yml");
  expect(parent.secrets).toBeUndefined();
  const classify = { outputs: { mode: "blacksmith" } };
  for (const [single, expected] of [
    [true, 4],
    [false, 32],
  ] as const) {
    expect(
      evaluate(ci.selected["runs-on"], {
        needs: { classify },
        matrix: { lane: "tools", single },
      }),
    ).toBe("blacksmith-" + expected + "vcpu-ubuntu-2404");
  }
  for (const [lane, parts, jvm, cores] of [
    ["tools", 2, true, 16],
    ["tools", 2, false, 32],
    ["tools", undefined, true, 32],
    ["default", 2, false, 16],
    ["seeds", undefined, false, 32],
  ] as const) {
    const matrix = { lane, parts, jvm, single: false };
    expect(evaluate(ci.selected["runs-on"], { needs: { classify }, matrix })).toBe(
      "blacksmith-" + cores + "vcpu-ubuntu-2404",
    );
  }
  expect(gate.release.needs).toBe("gate");
  expect(gate.hooks.needs).toBe("gate");
  expect(gate.featured.needs).toBe("hooks");
  expect(gate.result.needs).toEqual([
    "gate",
    "release",
    "hooks",
    "featured",
    "conformance-differential",
    "conformance-core",
    "conformance-standalone",
    "conformance",
  ]);
  expect(gate.result.if).toBe("always()");
  expect(gate.result.steps.map((step) => step.run)).toContain("bun scripts/ci/result.ts gate");
  expect(gate.gate.steps.some((s) => s.run?.startsWith("cargo build --release --locked"))).toBe(true);
  expect(gate.gate.steps.some((s) => s.run?.includes("check_test_hooks.ts --binary target/release/talia"))).toBe(true);
  for (const step of ["release", "hooks"]) {
    const builder = step === "release" ? gate.gate : gate.hooks;
    expect(builder.steps.some((s) => s.uses === "./.github/actions/reuse-z3")).toBe(true);
    const build = builder.steps.find((s) => s.id === "schedule");
    expect(build?.run).toBe("bun scripts/testing/suite.ts " + step);
    expect(build?.shell).toContain("measure.ts build-" + step);
    expect(build?.env?.FILTER).toBe(
      step === "release"
        ? "$" + "{{ inputs.base-commit != '' && steps.scope.outputs.filter || inputs.filter }}"
        : "$" + "{{ inputs.filter }}",
    );
    for (const platform of ["linux-x64", "linux-arm64", "macos-arm64"]) {
      const context = {
        inputs: { platform, hosted: "native", burst: "burst", single: "small" },
        github: { event: { repository: { name: "repo" } } },
      };
      for (const [mode, expected] of [
        ["github", "native"],
        ["blacksmith", "burst"],
        ["vm", platform === "linux-x64" ? "repo-kvm-x64" : "native"],
      ]) {
        const active = { ...context, inputs: { ...context.inputs, mode } };
        expect(evaluate(builder["runs-on"], active)).toBe(expected);
        expect(evaluate(build?.env?.ISOLATE ?? "", active)).toBe(String(expected !== "repo-kvm-x64"));
        const replay = step === "release" ? gate.release : gate.featured;
        for (const single of [true, false]) {
          expect(evaluate(replay["runs-on"], { ...active, matrix: { single } })).toBe(
            mode === "blacksmith" && single ? "small" : expected,
          );
        }
      }
    }
  }
});

test("each test job consumes exactly its producer's native archive, matrix, and concurrency bound", () => {
  for (const [job, builder, name] of [
    [ci.selected, ci.fast, "fast"],
    [ci.partition, ci.fast, "fast"],
    [gate.release, gate.gate, "gate"],
    [gate.featured, gate.hooks, "hooks"],
  ] as const) {
    expect(job.environment).toBeUndefined();
    expect(job.strategy["fail-fast"]).toBe(false);
    expect(job.strategy["max-parallel"]).toBe("$" + "{{ fromJSON(needs." + name + ".outputs.parallelism) }}");
    expect(job.strategy.matrix.include).toBe("$" + "{{ fromJSON(needs." + name + ".outputs.matrix) }}");
    expect(builder.outputs?.matrix).toBe("$" + "{{ steps.schedule.outputs.matrix }}");
    const upload = builder.steps.find((s) => s.id === "archive");
    expect(upload?.with?.["if-no-files-found"]).toBe("error");
    expect(upload?.with?.path).toBe("$" + "{{ runner.temp }}/suite/");
    const get = job.steps.find((s) => s.uses?.startsWith("actions/download-artifact@"));
    expect(get?.with?.["artifact-ids"]).toBe("$" + "{{ needs." + name + ".outputs.suite }}");
    expect(get?.if).toEndWith("needs." + name + ".outputs.suite != ''");
    expect(job.steps.at(-1)?.uses).toBe("./.github/actions/replay-nextest");
    expect(job.steps.at(-1)?.with?.row).toBe("$" + "{{ matrix.id }}");
    expect(job.steps.at(-1)?.with?.group).toBe("$" + "{{ matrix.group }}");
    expect(JSON.stringify(job.steps)).not.toContain("secrets.");
    expect(JSON.stringify(job.steps)).not.toContain("cargo build");
  }
  const source = read("actions/replay-nextest/action.yml");
  expect(source).toContain("shell: bun scripts/ci/measure.ts replay");
  expect(source).toContain("run: bun scripts/testing/suite.ts replay");
  expect(source).toContain("if: inputs.jvm == 'true'");
  expect(source).toContain("if: inputs.lean == 'true'");
  expect(source).not.toContain("setup-talia");
});

test("filtered release qualification accepts one nonempty profile, rejects missing or failed work, and rejects no matches", () => {
  const row = {
    lane: "release",
    id: "release",
    name: "release",
    count: 5,
    single: false,
    shard: 0,
    jvm: true,
    lean: false,
  };
  const needs: Jobs = {
    gate: {
      result: "success",
      outputs: {
        matrix: JSON.stringify([row]),
        total: "5",
        suite: "423",
        inventory: "421",
      },
    },
    release: { result: "success" },
    hooks: { result: "success", outputs: { matrix: "[]", total: "0" } },
    featured: { result: "skipped" },
  };
  const verifyFiltered = (jobs: Jobs) => verifyGate(jobs, true);
  expect(() => verifyGate(needs, false)).toThrow("no hooks");
  expect(verifyFiltered(needs)).toBe(1);
  for (const name of ["gate", "release", "hooks"]) {
    for (const result of ["skipped", "failure", "cancelled"])
      expect(() => verifyFiltered({ ...needs, [name]: { ...needs[name], result } })).toThrow();
    const missing = { ...needs };
    delete missing[name];
    expect(() => verifyFiltered(missing)).toThrow();
  }
  expect(() => verifyFiltered({ ...needs, featured: { result: "success" } })).toThrow();
  for (const bad of [
    { inventory: "" },
    { inventory: "423" },
    { matrix: "[]" },
    { total: "4" },
    { suite: "" },
    { matrix: "bad" },
    { matrix: undefined },
  ]) {
    expect(() =>
      verifyFiltered({
        ...needs,
        gate: { result: "success", outputs: { ...needs.gate.outputs, ...bad } },
      }),
    ).toThrow();
  }
  expect(() =>
    verifyFiltered({
      ...needs,
      gate: needs.hooks,
      release: { result: "skipped" },
    }),
  ).toThrow("no tests");
  const both = {
    ...needs,
    hooks: {
      result: "success",
      outputs: {
        matrix: JSON.stringify([{ ...row, lane: "hooks", id: "hooks" }]),
        total: "5",
        suite: "424",
      },
    },
  };
  expect(() => verifyFiltered(both)).toThrow();
  expect(verifyFiltered({ ...both, featured: { result: "success" } })).toBe(2);
});

test("only model lanes use the model artifact and an absent ID never selects a fallback download", () => {
  const model = ci.fast.steps.find((s) => s.id === "models");
  expect(model?.with?.path).toBe("$" + "{{ runner.temp }}/models/");
  expect(ci.fast.outputs?.models).toBe("$" + "{{ steps.models.outputs.artifact-id }}");
  const downloads = ci.selected.steps.filter((s) => s.uses?.startsWith("actions/download-artifact@"));
  expect(downloads).toHaveLength(2);
  for (const lane of ["seeds", "reports", "default", "tools"]) {
    const model = lane === "seeds" || lane === "reports";
    for (const outputs of [
      { suite: "45", models: "46" },
      { suite: "", models: "" },
    ]) {
      const context = { needs: { fast: { outputs } }, matrix: { lane } };
      const ids = downloads
        .filter((s) => evaluate(s.if ?? "", context) === "true")
        .map((s) => evaluate(s.with?.["artifact-ids"] ?? "", context));
      expect(ids).toEqual(outputs.suite ? [model ? "46" : "45"] : []);
    }
  }
});

test("a skipped matrix has a readable fallback and a scheduled test retains its compact name", () => {
  for (const [job, title] of [
    [gate.release, "Release tests"],
    [gate.featured, "Hooks tests"],
    [ci.selected, "Selected tests"],
    [ci.partition, "Default partitions"],
  ] as const) {
    const expression = job.name ?? "";
    expect(evaluate(expression, { matrix: {} })).toBe(title);
    expect(evaluate(expression, { matrix: { label: "" } })).toBe(title);
    expect(evaluate(expression, { matrix: { label: "Release · Z3 · Native replay" } })).toBe(
      "Release · Z3 · Native replay",
    );
  }
});
