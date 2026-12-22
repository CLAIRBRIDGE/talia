import { verifyMatrix } from "../testing/matrix.ts";
import type { Plan } from "./plan.ts";
import type { Jobs } from "./result.ts";
import { type Environment, platformName, qualificationTitle, runnerName } from "./runners.ts";

export function ciOverview(plan: Plan, parallel: boolean) {
  const lanes = { default: "Default", tools: "Tools", seeds: "Symbolic seeds", reports: "Report checks" };
  const selection = parallel ? ["Default in two partitions"] : plan.lanes.map((l) => lanes[l]);
  const scope = plan.pages ? "Site checks" : plan.base ? "Checks for changed files" : "Default checks";
  const lines = ["## Planned · CI", "", scope + " · " + runnerName(plan.mode), ""];
  if (!plan.base) lines.push("No base revision. Workbench checks are excluded.", "");
  if (selection.length) lines.push("**Selected suites** · " + selection.join(" · "), "");
  const extra = Object.entries({
    Lean: plan.proofs,
    WebAssembly: plan.wasm,
    "Browser tests": plan.serve_ui,
    "Site records": plan.records,
  })
    .filter(([, active]) => active)
    .map(([name]) => name);
  if (extra.length) lines.push("**Additional checks** · " + extra.join(" · "), "");
  if (selection.length) lines.push("The build reports the exact test groups and download sizes.", "");
  return lines.join("\n");
}

const gates = [
  ["gate", "Release build"],
  ["release", "Release tests"],
  ["hooks", "Hooks build"],
  ["featured", "Hooks tests"],
  ["conformance", "Supplemental conformance"],
] as const;
const ci = [
  ["classify", "Plan"],
  ["provenance", "Provenance"],
  ["fast", "Build"],
  ["workbench", "Workbench"],
  ["proofs", "Lean"],
  ["selected", "Selected tests"],
  ["partition", "Default tests"],
  ["site", "Site"],
  ["linux-checked", "Linux checks"],
  ["platforms", "Platform smoke tests"],
  ["glibc-floor", "Linux compatibility"],
] as const;

export function resultOverview(jobs: Jobs, gate: boolean, passed: boolean, env: Environment) {
  const focus = !!env.TALIA_GATE_FAILURES,
    filtered = env.FILTERED === "true";
  const statuses = gate ? gates : ci;
  const failed = statuses.filter(([id]) => jobs[id]?.result === "failure");
  const cancelled = statuses.filter(([id]) => jobs[id]?.result === "cancelled");
  const status = passed ? "Passed" : cancelled.length && !failed.length ? "Interrupted" : "Failed";
  const scope = gate ? qualificationTitle(focus, filtered) : "CI";
  const provider = gate ? runnerName(env.GATE_PROVIDER, env.GATE_PLATFORM) : runnerName(jobs.classify?.outputs?.mode);
  const lines = ["## " + status + " · " + scope + (gate ? " · " + platformName(env.GATE_PLATFORM ?? "") : ""), ""];
  if (!passed) {
    for (const [label, rows] of [
      ["Failed", failed],
      ["Cancelled", cancelled],
    ] as const) {
      if (rows.length) lines.push("**" + label + "** · " + rows.map(([, name]) => name).join(" · "), "");
    }
    lines.push(
      provider +
        " · " +
        (failed.length
          ? "Open the failed job for the first error."
          : cancelled.length
            ? "Interrupted checks remain unverified."
            : "Check the result log for missing work or an invalid plan."),
      "",
    );
  } else if (gate) {
    const total = (id: string) => Number(jobs[id]?.outputs?.total ?? 0);
    const count = total("gate") + total("hooks");
    const part = (name: string, n: number) => name + " " + (n ? n.toLocaleString("en-US") : "skipped");
    lines.push(
      "**" + count.toLocaleString("en-US") + (count === 1 ? " test passed" : " tests passed") + "** · " + provider,
      "",
      part("Release", total("gate")) +
        " · " +
        part("Hooks", total("hooks")) +
        (env.QUALIFY === "true" ? " · Supplemental conformance passed" : ""),
      "",
    );
  } else {
    const matrix = jobs.fast?.outputs;
    if (matrix?.matrix && (jobs.selected?.result === "success" || jobs.partition?.result === "success")) {
      const rows = verifyMatrix(matrix.matrix, matrix.total, ["default", "tools", "seeds", "reports"]);
      const count = rows.filter((r) => r.lane === "default" || r.lane === "tools").reduce((n, r) => n + r.count, 0);
      const summary = [
        count && count.toLocaleString("en-US") + (count === 1 ? " Rust test" : " Rust tests"),
        rows.some((r) => r.lane === "seeds") && "Symbolic seeds",
        rows.some((r) => r.lane === "reports") && "Report checks",
        jobs.proofs?.result === "success" && "Lean",
      ];
      lines.push("**" + summary.filter(Boolean).join(" · ") + "**", "");
    }
    if (jobs.workbench?.result === "success") lines.push("Workbench units and browser tests passed.", "");
    lines.push(provider + " · All required checks passed.", "");
  }
  if (gate && filtered && !focus) lines.push("Only cases matching the filter were requested.", "");
  return lines.join("\n");
}
