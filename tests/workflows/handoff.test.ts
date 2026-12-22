import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { YAML } from "bun";
import { evaluate } from "../../scripts/ci/expressions.ts";
import { artifact } from "../../scripts/z3/handoff.ts";

type Step = {
  id?: string;
  name?: string;
  uses?: string;
  if: string;
  with: Record<string, string>;
  run?: string;
};
type Job = {
  steps: Step[];
  env: Record<string, string>;
  environment: { name: string };
  outputs: Record<string, string>;
  "runs-on": string;
};
function read(path: string) {
  return YAML.parse(readFileSync(join(import.meta.dir, "../../.github", path), "utf8"));
}
const {
  jobs: { gate, hooks },
} = read("workflows/gate-platform.yml") as { jobs: Record<string, Job> };
const {
  runs: { steps: setup },
} = read("actions/setup-talia/action.yml") as { runs: { steps: Step[] } };
function step(job: Job, match: (s: Step) => boolean) {
  const found = job.steps.find(match);
  if (!found) throw Error("Missing release qualification step");
  return found;
}
const release = step(gate, (s) => s.id === "handoff");
const upload = step(gate, (s) => s.id === "z3");
const restore = step(hooks, (s) => !!s.run?.includes("z3_r2.py restore"));
const download = step(hooks, (s) => s.name === "Download Z3 from this run");
const unpack = step(hooks, (s) => !!s.run?.includes("handoff.ts unpack"));
const prepare = step(hooks, (s) => s.uses === "./.github/actions/setup-talia");
const github = {
  event_name: "workflow_dispatch",
  event: { repository: { private: true, fork: false } },
  ref: "refs/heads/main",
  ref_protected: true,
  ref_type: "branch",
};
const inputs = { hooks: true, mode: "blacksmith", platform: "linux-arm64", burst: "blacksmith-32vcpu-ubuntu-2404-arm" };
const trusted = { github, inputs, vars: { TALIA_Z3_TRUSTED_REF: github.ref } };

test("only a protected private non-fork Blacksmith dispatch can hand off Z3", () => {
  for (const job of [gate, hooks]) expect(evaluate(job["runs-on"], trusted)).toBe(inputs.burst);
  for (const context of [
    trusted,
    ...["vm", "github"].map((mode) => ({ ...trusted, inputs: { ...inputs, mode } })),
    ...[
      { ref: "refs/heads/topic" },
      { ref_protected: false },
      { ref_type: "tag" },
      { event_name: "push" },
      { event_name: "pull_request" },
      { event: { repository: { private: false, fork: false } } },
      { event: { repository: { private: true, fork: true } } },
    ].map((changes) => ({ ...trusted, github: { ...github, ...changes } })),
  ]) {
    const allowed = String(context === trusted);
    expect(evaluate(release.if, context)).toBe(allowed);
    expect(evaluate(hooks.env.Z3_TRUSTED, context)).toBe(allowed);
  }
  expect(evaluate(release.if, { ...trusted, inputs: { ...inputs, hooks: false } })).toBe("false");
  expect(upload.uses).toMatch(/^actions\/upload-artifact@[a-f0-9]{40}$/);
  expect(upload.with.path).toBe("$" + "{{ runner.temp }}/gate-z3.zip");
  expect(upload.with.name).toContain("github.run_attempt");
  expect(Number(upload.with["retention-days"])).toBe(1);
  expect(download.uses).toMatch(/^actions\/download-artifact@[a-f0-9]{40}$/);
  expect(Object.keys(download.with).sort()).toEqual(["artifact-ids", "merge-multiple", "path"]);
});

test("the hooks job takes only its release artifact ID and disables R2 and persistent caches only on a miss", () => {
  const caches = setup.filter((s) => s.uses?.startsWith("actions/cache@"));
  expect(caches).toHaveLength(2);
  for (const source of [false, true]) {
    const steps = {
      handoff: { outputs: { mode: source ? "source" : "normal", receipt: source ? "a".repeat(64) : "" } },
      z3: { outputs: { "artifact-id": source ? "505" : "" } },
    };
    expect(evaluate(upload.if, { steps })).toBe(String(source));
    const outputs = Object.fromEntries(
      Object.entries(gate.outputs)
        .filter(([k]) => k.startsWith("z3_"))
        .map(([k, v]) => [k, evaluate(v, { steps })]),
    );
    const context = { ...trusted, needs: { gate: { outputs } } };
    const env = Object.fromEntries(Object.entries(hooks.env).map(([k, v]) => [k, evaluate(v, context)]));
    const id = artifact(env) ?? "";
    expect(id).toBe(source ? "505" : "");
    const checked = { steps: { handoff: { outputs: { id } } } };
    expect(evaluate(download.if, checked)).toBe(String(source));
    expect(evaluate(unpack.if, checked)).toBe(String(source));
    expect(evaluate(download.with["artifact-ids"], checked)).toBe(id);
    expect(evaluate(restore.if, context)).toBe(String(!source));
    expect(evaluate(hooks.environment.name, context)).toBe(source ? "z3-local" : "z3-read");
    const skip = evaluate(prepare.with["skip-cache"], checked);
    for (const mode of ["true", "false"]) {
      const inputs = { "skip-cache": skip, "z3-cache": mode };
      expect(caches.filter((s) => evaluate(s.if, { inputs }) === "true")).toHaveLength(source ? 0 : 1);
    }
  }
});
