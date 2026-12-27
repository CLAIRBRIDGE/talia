import { appendFileSync } from "node:fs";
import { failures } from "../testing/gate_failures.ts";
import { key, verifyMatrix } from "../testing/matrix.ts";
import { priorities } from "./classify.ts";
import { resultOverview } from "./overview.ts";
import { type Plan, lanes as supportedLanes } from "./plan.ts";

export type Jobs = Record<string, { result: string; outputs?: Record<string, string | undefined> }>;
const booleanOutput = (value: unknown) => value === "true" || value === "false";

function requireBuild(jobs: Jobs, name: string, allowed: readonly string[]) {
  const build = jobs[name];
  const label = name === "gate" ? "Release build" : name;
  if (build?.result !== "success") throw Error(label + " did not pass");
  const outputs = build.outputs;
  const matrix = verifyMatrix(outputs?.matrix, outputs?.total, allowed);
  if (matrix.length && !/^[1-9][0-9]*$/.test(outputs?.suite ?? "")) throw Error("Missing " + label + " archive");
  return matrix;
}
export function verifyGateScoped(jobs: Jobs, platform: string, filter: string, isolate = true) {
  if (!["linux-arm64", "macos-arm64"].includes(platform))
    throw Error("Scoped ARM qualification requires linux-arm64 or macos-arm64");
  if (!filter.trim()) throw Error("Scoped qualification requires a computed subsystem filter");
  if (!isolate) throw Error("Scoped ARM qualification requires isolated test scheduling");
  for (const skipped of ["hooks", "featured", "conformance"] as const) {
    if (jobs[skipped] && jobs[skipped].result !== "skipped")
      throw Error(`Unexpected ${skipped} work in scoped qualification`);
  }
  const matrix = requireBuild(jobs, "gate", ["release"]);
  if (matrix.some((row) => row.lean)) throw Error("Unexpected Lean work in scoped qualification");
  if (!matrix.length) throw Error("Scoped qualification filter matched no release tests");
  if (jobs.release?.result !== "success") throw Error("release expected success");
  const outputs = jobs.gate.outputs;
  if (outputs?.inventory || outputs?.z3_artifact || jobs.hooks?.outputs?.suite)
    throw Error("Spurious hooks artifacts in scoped qualification");
  return matrix.length;
}

export function verifyGate(jobs: Jobs, filtered: boolean, focus = "", platform = "", isolate = true, qualify = false) {
  if (qualify) {
    if (focus || filtered || !isolate || !["linux-arm64", "macos-arm64"].includes(platform))
      throw Error("Expected both unfiltered native ARM test profiles");
    if (jobs.conformance?.result !== "success" || !/^[1-9][0-9]*$/.test(jobs.conformance.outputs?.supplement ?? ""))
      throw Error("Missing supplemental conformance evidence");
  }
  if (focus && filtered) throw Error("Cannot combine an exact diagnostic with a filter");
  const hasHooks = !focus || failures(platform, "hooks", focus).length > 0;
  let count = 0;
  for (const [builder, lane, job] of [
    ["gate", "release", "release"],
    ["hooks", "hooks", "featured"],
  ] as const) {
    if (lane === "hooks" && !hasHooks) {
      if (jobs.hooks?.result !== "skipped" || jobs.featured?.result !== "skipped")
        throw Error("Unexpected hooks work in this diagnostic");
      continue;
    }
    const matrix = requireBuild(jobs, builder, [lane]);
    if (
      qualify &&
      (jobs[builder].outputs?.qualification !== "true" || (lane === "release" && !matrix.some((row) => row.lean)))
    )
      throw Error("Missing full qualification coverage for " + lane);
    if (matrix.some((row) => (!qualify && row.lean) || (!isolate && (row.single || row.shard))))
      throw Error("Unexpected tool or isolation plan for release qualification");
    if (focus) {
      const pending = new Set(failures(platform, lane, focus).map(key));
      for (const row of matrix) {
        if (row.shard || (row.single ? row.selected !== undefined : row.name !== lane))
          throw Error("Unexpected diagnostic partition");
        const names = row.single ? [row.name] : row.selected;
        if (!Array.isArray(names) || names.length !== row.count || names.some((name) => !pending.delete(name)))
          throw Error("Invalid diagnostic identities for " + lane);
      }
      if (pending.size) throw Error("Missing diagnostic cases for " + lane);
    }
    if (!focus && !filtered && !matrix.length) throw Error("Full release qualification has no " + lane + " tests");
    const expected = matrix.length ? "success" : "skipped";
    if (jobs[job]?.result !== expected) throw Error(job + " expected " + expected);
    count += matrix.length;
  }
  if (!count) throw Error("Release qualification filter matched no tests");
  const outputs = jobs.gate.outputs;
  if (!hasHooks && (outputs?.inventory || outputs?.z3_artifact || jobs.hooks.outputs?.suite))
    throw Error("Spurious hooks artifacts");
  if (hasHooks && !/^[1-9][0-9]*$/.test(outputs?.inventory ?? "")) throw Error("Missing release inventory");
  const artifacts = [
    outputs?.inventory,
    outputs?.suite,
    jobs.hooks.outputs?.suite,
    qualify ? jobs.conformance.outputs?.supplement : undefined,
  ].filter(Boolean);
  if (new Set(artifacts).size !== artifacts.length) throw Error("Release qualification requires separate artifacts");
  return count;
}

export function requiredJobs(jobs: Jobs, parallel: boolean) {
  const required = new Set(["classify", "provenance"]);
  for (const name of required) {
    if (jobs[name]?.result !== "success")
      throw Error(name + " expected success, got " + (jobs[name]?.result ?? "missing"));
  }
  const plan: Partial<Record<keyof Plan, string>> | undefined = jobs.classify?.outputs;
  const receipt: { valid?: string } = jobs.provenance?.outputs ?? {};
  const valid = receipt.valid;
  if (
    !plan?.class ||
    !priorities.some((kind) => kind === plan.class) ||
    !plan.lanes ||
    !booleanOutput(plan.proofs) ||
    !booleanOutput(plan.pages) ||
    !booleanOutput(plan.static) ||
    !booleanOutput(plan.serve_ui) ||
    !booleanOutput(valid)
  ) {
    throw new Error("Missing CI plan or provenance");
  }
  const lanes: unknown = JSON.parse(plan.lanes);
  if (
    !Array.isArray(lanes) ||
    (parallel && lanes.length > 0) ||
    new Set(lanes).size !== lanes.length ||
    lanes.some((lane) => !supportedLanes.includes(lane))
  )
    throw Error("Invalid CI lanes");
  if (plan.static === "true") {
    if (
      parallel ||
      lanes.length ||
      plan.mode !== "github" ||
      !/^[a-f0-9]{40}$/.test(plan.base ?? "") ||
      !["docs", "tooling", "workflow"].includes(plan.class) ||
      (plan.class === "docs" && plan.pages !== "true") ||
      [
        plan.serve_ui,
        plan.proofs,
        plan.records,
        plan.wasm,
        plan.site,
        plan.tools,
        plan.lean,
        plan.emitter,
        plan.isolate,
        plan.rust,
        plan.recursion,
        plan.ui_only,
      ].some((value) => value !== "false")
    )
      throw Error("Invalid static CI plan");
    if (plan.pages === "true") required.add("site");
  } else if (plan.pages === "true") throw Error("Unexpected static pages");
  else if (plan.class !== "text") {
    if (valid === "true") {
      required.add("linux-checked");
      if (["engine", "workflow"].includes(plan.class)) {
        required.add("platforms");
        required.add("glibc-floor");
      }
    } else {
      required.add("fast");
      if (plan.serve_ui === "true") {
        const outputs = jobs.fast?.outputs;
        const id = outputs?.workbench;
        if (!id || !/^[1-9][0-9]*$/.test(id) || id === outputs?.suite || id === outputs?.models)
          throw Error("Missing or reused Workbench layout artifact");
        required.add("workbench");
      }
      if (plan.proofs === "true") required.add("proofs");
      if (lanes.length || parallel) {
        const expected = parallel ? ["default"] : lanes;
        const matrix = requireBuild(jobs, "fast", expected);
        if (expected.some((lane: string) => !matrix.some((row) => row.lane === lane)))
          throw Error("Missing selected lane");
        if (lanes.some((name) => name === "seeds" || name === "reports")) {
          const outputs = jobs.fast.outputs;
          if (!/^[1-9][0-9]*$/.test(outputs?.models ?? "") || outputs?.models === outputs?.suite)
            throw Error("Missing or reused model archive");
        }
        if (parallel && [1, 2].some((n) => !matrix.some((row) => row.shard === n)))
          throw Error("Missing default shard");
        if (parallel && matrix.some((row) => row.parts !== undefined || !row.shard))
          throw Error("Invalid default shard");
        if (!parallel && matrix.some((row) => row.shard && (plan.isolate !== "true" || !row.parts)))
          throw Error("Unexpected shard");
        if (!booleanOutput(plan.isolate) || (plan.isolate === "false" && matrix.some((row) => row.single)))
          throw Error("Invalid isolation plan");
      }
      if (lanes.length) required.add("selected");
      if (parallel) required.add("partition");
    }
  }
  return required;
}

export function verify(jobs: Jobs, parallel: boolean) {
  const required = requiredJobs(jobs, parallel);
  for (const name of new Set([...required, ...Object.keys(jobs)])) {
    const expected = required.has(name) ? "success" : "skipped";
    const actual = jobs[name]?.result ?? "missing";
    if (actual !== expected) throw new Error(name + " expected " + expected + ", got " + actual);
  }
  return [...required];
}

if (import.meta.main) {
  const gate = Bun.argv[2] === "gate";
  let jobs: Jobs = {};
  let passed = false;
  try {
    jobs = JSON.parse(process.env.NEEDS ?? "{}") ?? {};
    for (const [name, job] of Object.entries(jobs)) console.log(name === "gate" ? "Release build" : name, job.result);
    if (gate)
      console.log(
        process.env.SCOPED_QUALIFY === "true"
          ? "Scoped release qualification rows passed"
          : process.env.TALIA_GATE_FAILURES
            ? "Diagnostic rows passed"
            : process.env.FILTERED === "true"
              ? "Filtered rows passed"
              : "Required release qualification jobs passed",
        process.env.SCOPED_QUALIFY === "true"
          ? verifyGateScoped(
              jobs,
              process.env.GATE_PLATFORM ?? "",
              process.env.SCOPED_FILTER ?? "",
              process.env.ISOLATE === "true",
            )
          : verifyGate(
              jobs,
              process.env.FILTERED === "true",
              process.env.TALIA_GATE_FAILURES,
              process.env.GATE_PLATFORM,
              process.env.ISOLATE === "true",
              process.env.QUALIFY === "true",
            ),
      );
    else console.log("Passed", verify(jobs, process.env.PARALLEL === "true").join(", "));
    passed = true;
  } catch (error) {
    console.error("::error::" + (error instanceof Error ? error.message : String(error)));
    process.exitCode = 1;
  }
  if (process.env.GITHUB_STEP_SUMMARY)
    appendFileSync(process.env.GITHUB_STEP_SUMMARY, resultOverview(jobs, gate, passed, process.env));
}
