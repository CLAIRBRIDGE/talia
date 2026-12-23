import { expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join } from "node:path";
import { evaluate } from "../../scripts/ci/expressions.ts";

type Step = {
  shell?: string;
  run?: string;
  uses?: string;
  if?: string;
  env?: Record<string, string>;
  "working-directory"?: string;
  "continue-on-error"?: boolean;
};
type Workflow = {
  name: string;
  "run-name": string;
  jobs: Record<string, { name?: string; steps?: Step[] }>;
};
const root = join(import.meta.dir, "../..");
function workflow(name: string) {
  return Bun.YAML.parse(readFileSync(join(root, ".github/workflows", `${name}.yml`), "utf8")) as Workflow;
}

test("release qualification stays distinct from packaging in the Actions sidebar and job list", () => {
  const qualification = workflow("gate");
  const platform = workflow("gate-platform");
  expect(qualification.name).toBe("Release qualification");
  expect(workflow("release").name).toBe("Release");
  expect(platform.name).toBe("Release qualification by platform");
  expect(qualification.jobs.plan.name).toBe("Plan release qualification");
  const result = platform.jobs.result.name ?? "";
  expect(evaluate(result, { inputs: {} })).toBe("Release qualification result");
  expect(evaluate(result, { inputs: { filter: "private-filter" } })).toBe("Filtered result");
  expect(evaluate(result, { inputs: { focus: "private-case" } })).toBe("Diagnostic result");
});

test("release qualification names the platforms and scope without publishing the filter", () => {
  const title = workflow("gate")["run-name"];
  expect(evaluate(title, { inputs: { platforms: "non-local", qualify: true } })).toContain(
    "Full qualification on Linux ARM64 and macOS ARM64, including Lean and conformance",
  );
  for (const [platforms, label] of [
    ["all", "Linux x64, Linux ARM64 and macOS ARM64"],
    ["non-local", "Linux ARM64 and macOS ARM64"],
    ["linux-x64", "Linux x64"],
    ["linux-arm64", "Linux ARM64"],
    ["macos-arm64", "macOS ARM64"],
  ]) {
    expect(evaluate(title, { inputs: { platforms, provider: "blacksmith", filter: "" } })).toBe(
      `Release qualification · Release and hook tests on ${label}, excluding Lean (Blacksmith requested)`,
    );
    expect(evaluate(title, { inputs: { platforms, provider: "auto", filter: "private-filter" } })).toBe(
      `Release qualification · Filtered tests on ${label}, excluding Lean (default runner)`,
    );
  }
});

test("manual CI names the selected scope and keeps the title for a push or pull request", () => {
  const title = workflow("ci")["run-name"];
  const name = (inputs: Record<string, unknown>, event: Record<string, unknown> = {}) =>
    evaluate(title, { inputs, github: { ref_name: "main", event } });
  expect(name({ provider: "github" })).toBe("Default tests on main (GitHub requested)");
  expect(name({ provider: "vm", base: "commit" })).toBe("Tests for changed files on main (VM requested)");
  expect(name({ provider: "auto", parallel: true })).toBe("Partitioned default tests on main (default runner)");
  expect(name({}, { pull_request: { title: "Test changes" } })).toBe("Test changes");
  expect(name({}, { head_commit: { message: "Change" } })).toBe("Change");
});

const measured = (step: Step) => step.shell?.includes("scripts/ci/measure.ts");
const reporting = (step: Step) => step.run === "bun scripts/ci/measure.ts report";

test("the resource report follows the build steps and runs even when they fail", () => {
  for (const [name, jobs] of [
    ["ci", ["fast", "proofs", "site", "linux-checked", "platforms", "glibc-floor"]],
    ["release", ["wasm", "qualify"]],
    ["z3-publish", ["publish"]],
    ["gate-platform", ["gate", "hooks", "conformance-differential", "conformance-core", "conformance-standalone"]],
  ] as const) {
    for (const id of jobs) {
      const steps = workflow(name).jobs[id].steps ?? [];
      const setup = steps.findIndex((s) => s.uses === "./.github/actions/setup-bun");
      const first = steps.findIndex(measured);
      const report = steps.findIndex(reporting);
      expect(setup, id).toBeGreaterThanOrEqual(0);
      expect(first, id).toBeGreaterThan(setup);
      expect(report, id).toBeGreaterThan(steps.findLastIndex(measured));
      expect(steps[report]).toMatchObject({
        if: "always()",
        "continue-on-error": true,
        env: { TALIA_STEP_BUDGETS: "$" + "{{ vars.TALIA_STEP_BUDGETS }}" },
      });
      for (const step of steps.filter(measured)) {
        expect(JSON.stringify(step)).not.toMatch(/\bsecrets[.[]/);
        expect(step["continue-on-error"]).not.toBe(true);
        const path = step.shell?.split(" ")[1];
        expect(join(root, step["working-directory"] ?? "", path ?? "")).toBe(join(root, "scripts/ci/measure.ts"));
      }
    }
  }
});

test("the actual shell and report preserve a failed step and warn on a budget miss", () => {
  const steps = workflow("ci").jobs.fast.steps ?? [];
  const shell = steps.find(measured)?.shell;
  const report = steps.find(reporting)?.run;
  if (!shell || !report) throw Error("Missing measurements in the CI build");
  const dir = mkdtempSync(join(tmpdir(), "talia-step-"));
  try {
    const file = join(dir, "step file.sh");
    writeFileSync(file, "exit 19");
    const label = shell.split(" ")[2];
    const key = ["fast", process.platform, process.arch, availableParallelism(), label].join(".");
    const run = (command: string) =>
      Bun.spawnSync(["bash", "-ec", command], {
        cwd: root,
        timeout: 5000,
        env: {
          PATH: process.env.PATH,
          SCRIPT_PATH: file,
          RUNNER_TEMP: dir,
          GITHUB_JOB: "fast",
          GITHUB_STEP_SUMMARY: join(dir, "summary"),
          TALIA_STEP_BUDGETS: JSON.stringify({ [key]: { maxSeconds: 0.0000001 } }),
        },
      });
    const result = run(shell.replace("{0}", "$SCRIPT_PATH"));
    expect(result.exitCode, result.stderr.toString()).toBe(19);
    const summary = run(report);
    expect(summary.exitCode).toBe(0);
    expect(summary.stderr.toString()).toContain("::warning::");
    expect(readFileSync(join(dir, "summary"), "utf8")).toContain(`${label} | 19 |`);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
