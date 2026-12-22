import { expect, test } from "bun:test";
import { join } from "node:path";
import { checkVersion, extraShellSteps, pins, unpack } from "./lint_workflows.ts";

test("only the pinned linter releases may run", () => {
  checkVersion("actionlint", "1.7.12\ninstalled from source\n");
  checkVersion("shellcheck", "ShellCheck\nversion: 0.11.0\n");
  for (const output of ["", "1.7.120", "unavailable\n1.7.12", "0.11.0", "version: 0.11.1"]) {
    expect(() => checkVersion("actionlint", output)).toThrow("1.7.12");
    expect(() => checkVersion("shellcheck", output)).toThrow("0.11.0");
  }
  for (const tool of ["actionlint", "shellcheck"] as const) {
    expect(pins[tool].url).toContain("/v" + pins[tool].version + "/");
    expect(() => unpack(tool, join(import.meta.dir, "lint_workflows.ts"), "/unused")).toThrow("checksum mismatch");
  }
});

test("parse composite and measured shell bodies, including folded run blocks and reusable jobs", () => {
  const workflow = `
jobs:
  plan:
    steps:
      - run: echo "checked by actionlint"
      - name: Wrapped
        shell: bun ../scripts/ci/measure.ts records "{0}"
        run: >-
          echo
          $unquoted
  platform:
    uses: ./.github/workflows/gate-platform.yml
`;
  expect(extraShellSteps(workflow)).toEqual([{ label: "plan / Wrapped", shell: "bash", run: "echo $unquoted" }]);
  const action = `
runs:
  using: composite
  steps:
    - uses: ./.github/actions/setup-bun
    - shell: bash
      run: |
        echo $unquoted
`;
  expect(extraShellSteps(action)).toEqual([{ label: "composite / 2", shell: "bash", run: "echo $unquoted\n" }]);
  expect(() => extraShellSteps(action.replace("shell: bash", "shell: unknown"))).toThrow("Unsupported");
  expect(() => extraShellSteps("jobs: [")).toThrow();
});
