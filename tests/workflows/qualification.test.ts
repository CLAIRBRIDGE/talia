import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { evaluate } from "../../scripts/ci/expressions.ts";
import { gatePlan } from "../../scripts/ci/runners.ts";

type Step = {
  id?: string;
  name: string;
  uses?: string;
  if: string;
  env: Record<string, string>;
  run: string;
  with: Record<string, string>;
};
type Job = {
  needs: string | string[];
  steps: Step[];
  outputs: Record<string, string>;
  with: Record<string, string>;
  if: string;
  "runs-on": string;
};
function workflow(name: string) {
  return Bun.YAML.parse(readFileSync(".github/workflows/" + name + ".yml", "utf8")) as {
    on: {
      workflow_dispatch: { inputs: Record<string, { default?: boolean }> };
    };
    jobs: Record<string, Job>;
  };
}
const caller = workflow("gate"),
  jobs = workflow("gate-platform").jobs;
function stepById(job: Job, id: string) {
  const step = job.steps.find((item) => item.id === id);
  if (!step) throw Error("Missing workflow step " + id);
  return step;
}
const route = stepById(caller.jobs.plan, "route");
const github = {
  event_name: "workflow_dispatch",
  ref: "refs/heads/main",
  ref_protected: true,
  repository: "CLAIRBRIDGE/talia",
  event: { repository: { default_branch: "main", private: false } },
};
function plan(qualify: boolean, platforms = "non-local", filter = "", focus = "", base_commit = "") {
  const inputs = {
    qualify,
    platforms,
    filter,
    focus,
    base_commit,
    provider: "blacksmith",
  };
  const env = Object.fromEntries(
    Object.entries(route.env).map(([k, v]) => [k, evaluate(v, { inputs, github, vars: {} })]),
  );
  expect(env.QUALIFY).toBe(String(qualify));
  return {
    ...env,
    GITHUB_REPOSITORY: github.repository,
    GITHUB_REF: github.ref,
    GITHUB_EVENT_NAME: github.event_name,
  };
}
test("full qualification requires the release repository regardless of visibility", () => {
  const full = plan(true);
  expect(gatePlan(full).include).toHaveLength(2);
  expect(gatePlan({ ...full, PRIVATE: "true" }).include).toHaveLength(2);
  for (const other of [
    { GITHUB_REPOSITORY: "CLAIRBRIDGE/talia-fork" },
    { GITHUB_REPOSITORY: "example/talia" },
    { GITHUB_REPOSITORY: undefined },
  ]) {
    expect(() => gatePlan({ ...full, ...other })).toThrow("CLAIRBRIDGE/talia");
    expect(gatePlan({ ...plan(false), ...other }).include).toHaveLength(2);
  }
});

test("full qualification accepts protected ARM branches without diagnostic selectors", () => {
  expect(caller.on.workflow_dispatch.inputs.qualify.default).toBe(false);
  const full = plan(true);
  for (const platform of ["linux-arm64", "macos-arm64"]) expect(gatePlan(plan(true, platform)).include).toHaveLength(1);
  for (const invalid of [
    plan(true, "all"),
    plan(true, "linux-x64"),
    plan(true, "non-local", "none()"),
    plan(true, "non-local", "test(foo)"),
    plan(true, "non-local", "", "{}"),
    { ...full, PROTECTED: "false" },
    { ...full, GITHUB_REF: "refs/tags/v1.2.3" },
    { ...full, GITHUB_EVENT_NAME: "pull_request" },
  ])
    expect(() => gatePlan(invalid)).toThrow();
});

test("the ARM inputs reach both schedulers, the result verifier and the evidence job", () => {
  for (const qualify of [true, false]) {
    const inputs = {
      qualify,
      provider: "blacksmith",
      filter: "",
      focus: "",
      base_commit: "",
      platforms: "non-local",
    };
    const { include } = gatePlan(plan(qualify));
    expect(include).toHaveLength(2);
    for (const matrix of include) {
      const ctx = {
        matrix,
        inputs,
        needs: { plan: { outputs: { mode: "blacksmith" } } },
      };
      const values = Object.fromEntries(Object.entries(caller.jobs.gate.with).map(([k, v]) => [k, evaluate(v, ctx)]));
      expect(values.hooks).toBe("true");
      expect(values.qualify).toBe(String(qualify));
      const child = {
        inputs: {
          ...values,
          qualify: values.qualify === "true",
          hooks: values.hooks === "true",
        },
        github,
        steps: { scope: { outputs: { filter: "" } } },
      };
      for (const job of [jobs.gate, jobs.hooks]) {
        const schedule = stepById(job, "schedule");
        expect(evaluate(schedule.env.QUALIFY, child)).toBe(String(qualify));
        expect(evaluate(schedule.env.GATE_PLATFORM, child)).toBe(matrix.platform);
        for (const flag of ["true", ""])
          expect(
            evaluate(job.outputs.qualification, {
              steps: { schedule: { outputs: { qualification: flag } } },
            }),
          ).toBe(flag);
      }
      for (const sliceJob of [jobs["conformance-core"], jobs["conformance-standalone"]]) {
        expect(evaluate(sliceJob.if, child)).toBe(String(qualify));
        expect(evaluate(sliceJob["runs-on"], child)).toBe(matrix.shard);
      }
      expect(evaluate(jobs["conformance-differential"].if, child)).toBe(String(qualify));
      expect(
        evaluate(jobs["conformance-differential"]["runs-on"], {
          ...child,
          matrix: { narrow: false },
        }),
      ).toBe(matrix.shard);
      expect(
        evaluate(jobs["conformance-differential"]["runs-on"], {
          ...child,
          matrix: { narrow: true },
        }),
      ).toBe(matrix.single);
      expect(evaluate(jobs.conformance.if, child)).toBe(String(qualify));
      expect(evaluate(jobs.conformance["runs-on"], child)).toBe(matrix.single);
      expect(
        evaluate(jobs.conformance.outputs.supplement, {
          steps: { evidence: { outputs: { "artifact-id": "733" } } },
        }),
      ).toBe("733");
      expect(evaluate(jobs.result["runs-on"], child)).toBe(qualify ? matrix.single : "ubuntu-24.04");
      const steps = jobs.result.steps;
      const check = steps.findIndex((s) => s.run === "bun scripts/ci/result.ts gate");
      expect(check).toBeGreaterThan(0);
      expect(evaluate(steps[check].env.QUALIFY, child)).toBe(String(qualify));
      const record = steps[check + 1],
        recordScoped = steps[check + 2],
        upload = steps[check + 3];
      expect(record.run).toContain('qualify.ts record --platform "$PLATFORM"');
      expect(recordScoped.run).toContain('--base-commit "$BASE_COMMIT"');
      expect(evaluate(record.env.NEEDS, { needs: { proof: "pass" } })).toContain("pass");
      expect(evaluate(record.env.PLATFORM, child)).toBe(matrix.platform);
      expect(upload.with["if-no-files-found"]).toBe("error");
      for (const step of [record, upload]) expect(evaluate(step.if, child)).toBe(String(qualify));
      expect(evaluate(recordScoped.if, child)).toBe("false");
    }
  }
});

test("scoped qualification (base_commit set) disables hooks and conformance and routes to scoped recording", () => {
  const sha = "a".repeat(40);
  expect(() => gatePlan(plan(false, "non-local", "", "", sha))).toThrow("qualify=true");
  expect(() => gatePlan(plan(true, "non-local", "", "", "not-a-sha"))).toThrow("40-hex");
  const { include } = gatePlan(plan(true, "non-local", "", "", sha));
  expect(include).toHaveLength(2);
  for (const matrix of include) {
    expect(matrix.hooks).toBe(false);
    const inputs = {
      qualify: true,
      provider: "blacksmith",
      filter: "",
      focus: "",
      base_commit: sha,
      platforms: "non-local",
    };
    const ctx = {
      matrix,
      inputs,
      needs: { plan: { outputs: { mode: "blacksmith" } } },
    };
    const values = Object.fromEntries(Object.entries(caller.jobs.gate.with).map(([k, v]) => [k, evaluate(v, ctx)]));
    expect(values.hooks).toBe("false");
    expect(values["base-commit"]).toBe(sha);
    const child = {
      inputs: { ...values, qualify: true, hooks: false },
      github,
      steps: { scope: { outputs: { filter: "test(/^mcp::/)" } } },
    };
    expect(evaluate(jobs.hooks.if, child)).toBe("false");
    for (const job of [
      jobs["conformance-differential"],
      jobs["conformance-core"],
      jobs["conformance-standalone"],
      jobs.conformance,
    ]) {
      expect(evaluate(job.if, child)).toBe("false");
    }
    const schedule = stepById(jobs.gate, "schedule");
    expect(evaluate(schedule.env.QUALIFY, child)).toBe("false");
    expect(evaluate(schedule.env.FILTER, child)).toBe("test(/^mcp::/)");
    const steps = jobs.result.steps;
    const check = steps.findIndex((s) => s.run === "bun scripts/ci/result.ts gate");
    expect(evaluate(steps[check].env.QUALIFY, child)).toBe("false");
    expect(evaluate(steps[check].env.SCOPED_QUALIFY, child)).toBe("true");
    expect(evaluate(steps[check + 1].if, child)).toBe("false");
    expect(evaluate(steps[check + 2].if, child)).toBe("true");
    expect(evaluate(steps[check + 3].if, child)).toBe("true");
  }
});
test("supplemental slices reuse gate's verified release CLI without rebuilding and merge into a verified report", () => {
  expect(jobs["conformance-differential"].needs).toBe("gate");
  expect(jobs["conformance-core"].needs).toBe("gate");
  expect(jobs["conformance-differential"].steps.some((s) => s.run?.includes("cargo build"))).toBe(false);
  expect(jobs["conformance-differential"].steps.some((s) => s.run?.includes('--slice "$SLICE"'))).toBe(true);
  expect(jobs["conformance-differential"].steps.some((s) => s.run?.includes("--no-build"))).toBe(true);

  const coreSteps = jobs["conformance-core"].steps;
  const runCore = coreSteps.findIndex((s) => s.run?.includes("--slice core"));
  expect(runCore).toBeGreaterThan(0);
  expect(coreSteps.slice(0, runCore).map((s) => s.run)).toContain("cargo build --locked --offline --bin talia");
  expect(coreSteps.some((s) => s.run?.includes("cargo build --release"))).toBe(false);
  expect(coreSteps[runCore].run).toContain("--no-build");

  expect(jobs["conformance-standalone"].steps.some((s) => s.run?.includes("cargo build"))).toBe(false);
  expect(jobs["conformance-standalone"].steps.some((s) => s.run?.includes("--slice"))).toBe(true);

  const { steps } = jobs.conformance;
  const merge = steps.findIndex((s) => s.run?.includes("--profile release-supplement --merge"));
  expect(merge).toBeGreaterThan(0);
  expect(steps[merge].run).toContain(
    'qualify.ts supplement --platform "$PLATFORM" --profile artifacts/conformance/profile.json',
  );
  expect(steps[merge + 1].id).toBe("evidence");
  expect(steps[merge + 1].with["if-no-files-found"]).toBe("error");
  for (const job of [
    jobs.release,
    jobs.featured,
    jobs.result,
    jobs["conformance-differential"],
    jobs["conformance-core"],
    jobs["conformance-standalone"],
    jobs.conformance,
  ])
    expect(JSON.stringify(job)).not.toContain("secrets.");
});
test("a release tag requires native evidence and packages without repeating qualification", () => {
  const tag = workflow("release");
  expect(tag.on.workflow_dispatch.inputs["linux-suite"]).toBeUndefined();
  for (const job of [tag.jobs.qualify, tag.jobs.wasm]) expect(job.needs).toBe("provenance");
  expect(tag.jobs.draft.needs).toEqual(["provenance", "qualify", "wasm"]);
  const commands = tag.jobs.qualify.steps.map((s) => s.run).join("\n");
  expect(commands).toContain(
    'release_dry_run.ts --out artifacts/release-dry-run --java "$TALIA_JAVA" --skip-conformance',
  );
  expect(commands).not.toMatch(/cargo nextest|check_conformance|test-default|test-hooks-only|qualify\.ts/);
  const draft = tag.jobs.draft.steps[0].run;
  expect(draft).toContain('.release_profile == "skipped" and .qualification_complete == false');
  expect(draft).toContain(".binary_sha256 == $hash");
  expect(draft).toContain(".source.revision == $sha");
});
