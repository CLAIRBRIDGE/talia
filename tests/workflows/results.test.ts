import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { evaluate } from "../../scripts/ci/expressions.ts";
import type { Jobs } from "../../scripts/ci/result.ts";

function resultStep(name: "ci" | "gate-platform") {
  type Job = {
    needs: string[];
    if: string;
    steps: { run?: string; env?: Record<string, string> }[];
  };
  const source = readFileSync(`.github/workflows/${name}.yml`, "utf8");
  const { jobs } = Bun.YAML.parse(source) as { jobs: Record<string, Job> };
  const { result, ...dependencies } = jobs;
  expect(result.if).toBe("always()");
  expect(result.needs.toSorted()).toEqual(Object.keys(dependencies).sort());
  const step = result.steps.find((step) => step.run?.startsWith("bun scripts/ci/result.ts"));
  if (!step?.run || !step.env) throw Error("Missing " + name + " result step");
  const { run, env } = step;
  return (needs: Jobs, pass: boolean, parallel = false, filter = "", qualify = false) => {
    const context = { needs, inputs: { parallel, filter, qualify, platform: "linux-arm64" } };
    const values = Object.entries(env).map(([key, expression]) => [key, evaluate(expression, context)]);
    const child = Bun.spawnSync(["bash", "-eo", "pipefail", "-c", run], {
      env: { PATH: process.env.PATH, ...Object.fromEntries(values) },
      timeout: 5000,
    });
    expect(child.exitCode, child.stdout.toString() + child.stderr.toString()).toBe(pass ? 0 : 1);
  };
}

function build(lane: string, number: string, parallel = false) {
  const rows = (parallel ? [1, 2] : [0]).map((shard) => ({
    lane,
    id: shard ? lane + "-" + shard : lane,
    name: shard ? lane + " " + shard + "/2" : lane,
    shard,
    single: false,
    count: 8,
    jvm: false,
    lean: false,
  }));
  return {
    result: "success",
    outputs: { matrix: JSON.stringify(rows), suite: number, parallelism: "8", total: String(rows.length * 8) },
  };
}

test("the CI result command rejects a skipped lane, an incomplete shard pair and missing artifacts", () => {
  const check = resultStep("ci");
  for (const parallel of [false, true]) {
    const active = parallel ? "partition" : "selected";
    const fast = build("default", "1234", parallel);
    const jobs: Jobs = {
      classify: {
        result: "success",
        outputs: {
          class: "engine",
          serve_ui: "false",
          static: "false",
          pages: "false",
          proofs: "false",
          isolate: "true",
          lanes: parallel ? "[]" : '["default"]',
        },
      },
      provenance: { result: "success", outputs: { valid: "false" } },
      fast,
      [active]: { result: "success" },
    };
    check(jobs, true, parallel);
    for (const result of ["skipped", "failure", "cancelled"]) check({ ...jobs, [active]: { result } }, false, parallel);
    for (const bad of [{ suite: "" }, { matrix: "[{}]" }, { total: "0" }, { matrix: "[]", total: "0" }]) {
      check({ ...jobs, fast: { ...fast, outputs: { ...fast.outputs, ...bad } } }, false, parallel);
    }
    if (parallel) {
      const [first] = JSON.parse(fast.outputs.matrix);
      const outputs = { ...fast.outputs, total: "8", matrix: JSON.stringify([first]) };
      check({ ...jobs, fast: { ...fast, outputs } }, false, true);
    }
  }
});

test("successful Rust tests cannot mask a skipped or failed Workbench job", () => {
  const check = resultStep("ci");
  const fast = build("default", "1234");
  const jobs: Jobs = {
    classify: {
      result: "success",
      outputs: {
        class: "tooling",
        static: "false",
        pages: "false",
        proofs: "false",
        serve_ui: "true",
        isolate: "true",
        lanes: '["default"]',
      },
    },
    provenance: { result: "success", outputs: { valid: "false" } },
    fast: { ...fast, outputs: { ...fast.outputs, workbench: "1235" } },
    selected: { result: "success" },
    workbench: { result: "success" },
  };
  check(jobs, true);
  for (const result of ["skipped", "failure", "cancelled"]) check({ ...jobs, workbench: { result } }, false);
  for (const workbench of ["", "1234", "1234,1235", "0", undefined])
    check({ ...jobs, fast: { ...fast, outputs: { ...fast.outputs, workbench } } }, false);
});

test("the release qualification result command propagates failures and cancellations from either profile", () => {
  const check = resultStep("gate-platform");
  const gate = build("release", "2001");
  const jobs: Jobs = {
    gate: { ...gate, outputs: { ...gate.outputs, inventory: "2002" } },
    release: { result: "success" },
    hooks: build("hooks", "2003"),
    featured: { result: "success" },
  };
  check(jobs, true);
  const emptyHooks = {
    ...jobs,
    hooks: { result: "success", outputs: { matrix: "[]", total: "0" } },
    featured: { result: "skipped" },
  };
  check(emptyHooks, false);
  check(emptyHooks, true, false, "test(specific)");
  for (const [id, item] of Object.entries(jobs)) {
    for (const result of ["cancelled", "failure", "skipped"]) check({ ...jobs, [id]: { ...item, result } }, false);
  }
});

test("regular CI and release qualification require every ordinary shard and reject splits on a single VM", () => {
  const jobs = (lane: string, no: string) => {
    const buildRow = build(lane, no, true);
    const rows = JSON.parse(buildRow.outputs.matrix).map((row: object) => ({ ...row, parts: 2 }));
    return { ...buildRow, outputs: { ...buildRow.outputs, matrix: JSON.stringify(rows) } };
  };
  const partial = (job: ReturnType<typeof jobs>) => ({
    ...job,
    outputs: { ...job.outputs, total: "8", matrix: JSON.stringify(JSON.parse(job.outputs.matrix).slice(0, 1)) },
  });
  const selected = { result: "success" };
  const ci = resultStep("ci");
  const fast = jobs("tools", "123");
  const classify = (isolate: string) => ({
    ...selected,
    outputs: {
      class: "engine",
      serve_ui: "false",
      proofs: "false",
      static: "false",
      pages: "false",
      lanes: '["tools"]',
      isolate,
    },
  });
  const current = {
    classify: classify("true"),
    provenance: { ...selected, outputs: { valid: "false" } },
    fast,
    selected,
  };
  ci(current, true);
  ci({ ...current, fast: partial(fast) }, false);
  ci({ ...current, classify: classify("false") }, false);
  const gate = resultStep("gate-platform");
  const release = jobs("release", "222");
  const run = (plan: typeof release) =>
    gate(
      {
        gate: { ...plan, outputs: { ...plan.outputs, inventory: "111" } },
        release: selected,
        hooks: build("hooks", "333"),
        featured: selected,
      },
      plan === release,
    );
  run(release);
  run(partial(release));
});

test("only both complete ARM profiles with Lean and a separate conformance report can reach recording", () => {
  const check = resultStep("gate-platform");
  const release = build("release", "101");
  const hooks = build("hooks", "102");
  const jobs: Jobs = {
    gate: {
      result: "success",
      outputs: {
        ...release.outputs,
        matrix: release.outputs.matrix.replace('"lean":false', '"lean":true'),
        inventory: "103",
        qualification: "true",
      },
    },
    hooks: { result: "success", outputs: { ...hooks.outputs, qualification: "true" } },
    release: { result: "success" },
    featured: { result: "success" },
    conformance: { result: "success", outputs: { supplement: "104" } },
  };
  check(jobs, true, false, "", true);
  check(jobs, false, false, "test(example)", true);
  check(jobs, false);
  for (const id of Object.keys(jobs)) {
    for (const result of ["skipped", "failure", "cancelled"])
      check({ ...jobs, [id]: { ...jobs[id], result } }, false, false, "", true);
  }
  for (const id of ["gate", "hooks"]) {
    for (const field of ["qualification", "total", "matrix", "suite"])
      check(
        { ...jobs, [id]: { result: "success", outputs: { ...jobs[id].outputs, [field]: undefined } } },
        false,
        false,
        "",
        true,
      );
  }
  for (const supplement of [undefined, "0", "101", "102", "103"]) {
    check({ ...jobs, conformance: { result: "success", outputs: { supplement } } }, false, false, "", true);
  }
  check(
    { ...jobs, gate: { result: "success", outputs: { ...jobs.gate.outputs, matrix: release.outputs.matrix } } },
    false,
    false,
    "",
    true,
  );
});
