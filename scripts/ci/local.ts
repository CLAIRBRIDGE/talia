import { readFileSync } from "node:fs";

type Step = { id?: string; name?: string; run: string; env: Record<string, string> };
type Workflow = { on: { workflow_dispatch: unknown }; jobs: { classify: { steps: Step[] } } };

export function localWorkflow(source: string, checkout: string) {
  const {
    on,
    jobs: { classify },
  } = Bun.YAML.parse(source) as Workflow;
  const steps = classify.steps.filter((step) => step.id === "plan" || step.name === "Preview manual selection");
  if (steps.length !== 2 || !steps.every((step) => step.run)) throw Error("Expected classifier and manual preview");
  for (const step of steps) {
    step.env = { ...step.env, LOCAL_CHECKOUT: checkout };
    step.run = 'cd "$LOCAL_CHECKOUT" || exit 1\n' + step.run;
  }
  return {
    name: "Local CI",
    on: { workflow_dispatch: on.workflow_dispatch },
    jobs: { classify: { ...classify, steps } },
  };
}

if (import.meta.main) {
  const checkout = process.cwd();
  const source = readFileSync(".github/workflows/ci.yml", "utf8");
  console.log(JSON.stringify(localWorkflow(source, checkout)));
}
