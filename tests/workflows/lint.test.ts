import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { readRules, select } from "../../scripts/testing/select_tests.ts";

type Step = { uses?: string; run?: string; id?: string; if?: string; "continue-on-error"?: boolean };
const read = (path: string) => readFileSync(path, "utf8");

test("workflow lint is mandatory before CI planning and in the local preflight", () => {
  const workflow = Bun.YAML.parse(read(".github/workflows/ci.yml")) as {
    jobs: { classify: { steps: Step[]; "runs-on": string } };
  };
  const { steps } = workflow.jobs.classify;
  const command = "bun scripts/ci/lint_workflows.ts";
  const runtime = steps.findIndex((s) => s.uses === "./.github/actions/setup-bun");
  const lint = steps.findIndex((s) => s.run === command + " --install");
  const plan = steps.findIndex((s) => s.id === "plan");
  expect(workflow.jobs.classify["runs-on"]).toBe("ubuntu-24.04");
  expect(runtime).toBeGreaterThanOrEqual(0);
  expect(lint).toBeGreaterThan(runtime);
  expect(lint).toBeLessThan(plan);
  expect(steps[lint].if).toBeUndefined();
  expect(steps[lint]["continue-on-error"]).toBeUndefined();
  expect(select([".github/actionlint.yaml"], readRules())).toContain("ci_scripts");
  const recipes = read("justfile");
  expect(recipes).toContain("lint-workflows:\n    " + command + "\n");
  expect(recipes).toContain("test-ci: lint-workflows test-ci-scripts");
  expect(recipes).toContain('ci-local BASE="": lint-workflows test-ci-scripts');
});
