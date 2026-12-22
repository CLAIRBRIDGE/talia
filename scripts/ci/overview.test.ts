import { expect, test } from "bun:test";
import { withLabels } from "../testing/labels.ts";
import { ciOverview, resultOverview } from "./overview.ts";
import { plan } from "./plan.ts";
import { gateMatrix, gateOverview } from "./runners.ts";

test("diagnostics present only verified selection counts and supported platform names", () => {
  const args = { platform: "linux-arm64", lane: "release", binary: "talia", name: "test::private_name" };
  const json = JSON.stringify({ version: 1, tests: [args] });
  const matrix = gateMatrix(args.platform, json, "none()");
  const text = gateOverview("blacksmith", matrix, json);
  expect(text).toStartWith("## Planned · Release qualification · Diagnostic tests");
  expect(text).toContain("1 selected test");
  expect(text).toContain("Linux ARM64 | Blacksmith | 1 | Skipped");
  expect(text).toContain("Partial coverage");
  expect(text).not.toContain(args.name);
  expect(gateOverview("vm", gateMatrix("non-local"), "", "test(private)")).not.toContain("private");
  expect(gateOverview("vm", gateMatrix("non-local"))).toContain("GitHub");
  const row = {
    lane: "release" as const,
    name: "release",
    id: "receipt",
    count: 1,
    single: false,
    jvm: false,
    lean: false,
    shard: 0,
  };
  const [named] = withLabels(
    [row],
    "talia explore::liveness::tool_z3::cost_replay::cost_symbolic_counterexamples_replay_on_native",
  );
  expect(named.label).toBe("Release · Z3 · Native replay");
  expect(named).toMatchObject(row);
});

test("failure and cancellation summaries never imply a passed diagnostic or publish arbitrary input", () => {
  const env = { TALIA_GATE_FAILURES: "<img>", GATE_PROVIDER: "<script>", GATE_PLATFORM: "<embed>" };
  for (const result of ["failure", "cancelled", "skipped"]) {
    const message = resultOverview({ release: { result } }, true, false, env);
    expect(message).toContain("Release qualification · Diagnostic tests");
    expect(message).not.toContain("passed");
    expect(message).not.toContain("<");
  }
  const good = resultOverview({ gate: { result: "success", outputs: { total: "2" } } }, true, true, env);
  expect(good).toContain("2 tests passed");
  expect(good).toContain("Hooks skipped");
  const ci = ciOverview(plan({ GITHUB_EVENT_NAME: "workflow_dispatch", REQUEST: "github" }), false);
  expect(ci).toContain("Planned · CI");
  expect(ci).toContain("Default");
  expect(ci).toContain("Workbench checks are excluded");
  expect(resultOverview({ workbench: { result: "failure" } }, false, false, {})).toContain("**Failed** · Workbench");
  expect(ci).not.toContain("ci_scripts");
});
