import { execFileSync, spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

export const pins = {
  actionlint: {
    version: "1.7.12",
    url: "https://github.com/rhysd/actionlint/releases/download/v1.7.12/actionlint_1.7.12_linux_amd64.tar.gz",
    sha: "8aca8db96f1b94770f1b0d72b6dddcb1ebb8123cb3712530b08cc387b349a3d8",
    member: "actionlint",
  },
  shellcheck: {
    version: "0.11.0",
    url: "https://github.com/koalaman/shellcheck/releases/download/v0.11.0/shellcheck-v0.11.0.linux.x86_64.tar.xz",
    sha: "8c3be12b05d5c177a04c29e3c78ce89ac86f1595681cab149b65b97c4e227198",
    member: "shellcheck-v0.11.0/shellcheck",
  },
} as const;
type Tool = keyof typeof pins;

export function unpack(name: Tool, archive: string, dir: string) {
  const { sha, member } = pins[name];
  if (Bun.SHA256.hash(readFileSync(archive), "hex") !== sha) throw Error(name + " checksum mismatch");
  execFileSync("tar", ["-xf", archive, "-C", dir, member]);
  return join(dir, member);
}

export function checkVersion(name: Tool, output: string) {
  const version = name === "actionlint" ? output.split("\n")[0] : /^version: (.+)$/m.exec(output)?.[1];
  if (version !== pins[name].version) throw Error("Expected " + name + " " + pins[name].version);
}

function binary(name: Tool, dir?: string) {
  let path = Bun.which(name);
  if (dir) {
    const archive = join(dir, name + ".tar");
    execFileSync("curl", ["-fsSL", "--retry", "3", "--max-time", "120", "-o", archive, pins[name].url]);
    path = unpack(name, archive, dir);
  }
  if (!path) throw Error("Install " + name + " " + pins[name].version + " on PATH");
  checkVersion(name, execFileSync(path, ["--version"], { encoding: "utf8" }));
  return path;
}

type Step = { run?: string; shell?: string; name?: string };
type Job = { steps?: Step[]; defaults?: { run?: { shell?: string } } };
type Workflow = { jobs?: Record<string, Job>; runs?: Job };

// actionlint invokes ShellCheck for workflow shell steps. Composite actions
// and our Bun wrapper around bash -eo pipefail need a direct pass as well.
export function extraShellSteps(source: string) {
  const workflow = Bun.YAML.parse(source) as Workflow;
  const bodies = [];
  for (const [id, job] of Object.entries(workflow.runs ? { composite: workflow.runs } : (workflow.jobs ?? {}))) {
    for (const [index, step] of (job.steps ?? []).entries()) {
      if (!step.run) continue;
      const shell = step.shell ?? job.defaults?.run?.shell ?? "bash";
      const wrapper = shell.includes("scripts/ci/measure.ts ");
      if (!wrapper && !workflow.runs) continue;
      if (!wrapper && shell !== "bash" && shell !== "sh") throw Error("Unsupported composite shell " + shell);
      bodies.push({ label: id + " / " + (step.name ?? index + 1), shell: wrapper ? "bash" : shell, run: step.run });
    }
  }
  return bodies;
}

export function lint(dir?: string) {
  const actionlint = binary("actionlint", dir);
  const shellcheck = binary("shellcheck", dir);
  const flags = ["-config-file", ".github/actionlint.yaml", "-shellcheck", shellcheck];
  const input = [
    "on: push",
    "jobs:",
    "  test:",
    "    runs-on: ubuntu-24.04",
    "    steps:",
    "      - run: echo $" + "{{ unknown.value }}",
    "      - run: echo $bad",
  ].join("\n");
  const probe = spawnSync(actionlint, [...flags, "-oneline", "-"], { input, encoding: "utf8" });
  if (probe.status !== 1 || !probe.stdout.includes("[expression]") || !probe.stdout.includes("SC2086")) {
    throw Error(
      "Expected actionlint and ShellCheck to reject the invalid workflow fixture\n" + probe.stdout + probe.stderr,
    );
  }
  const files = (glob: string) => [...new Bun.Glob(glob).scanSync({ dot: true })].sort();
  const workflows = files(".github/workflows/*.{yml,yaml}");
  const actions = files(".github/actions/**/action.{yml,yaml}");
  if (!workflows.length || !actions.length) throw Error("Expected workflows and composite actions");
  execFileSync(actionlint, [...flags, ...workflows], { stdio: "inherit" });
  for (const file of [...workflows, ...actions]) {
    for (const step of extraShellSteps(readFileSync(file, "utf8"))) {
      const result = spawnSync(shellcheck, ["--norc", "--shell", step.shell, "-"], {
        input: "set -e\n" + step.run,
        encoding: "utf8",
      });
      if (result.status !== 0) throw Error(file + " / " + step.label + "\n" + result.stdout + result.stderr);
    }
  }
  console.log(
    "actionlint",
    pins.actionlint.version,
    "and ShellCheck",
    pins.shellcheck.version,
    "passed",
    workflows.length,
    "workflows and",
    actions.length,
    "actions",
  );
}

if (import.meta.main) {
  const args = process.argv.slice(2);
  if (args.length && (args.length !== 1 || args[0] !== "--install")) throw Error("Expected [--install]");
  if (args.length && (process.platform !== "linux" || process.arch !== "x64"))
    throw Error("--install requires Linux x64");
  const dir = args.length ? mkdtempSync(join(tmpdir(), "talia-lint-")) : undefined;
  try {
    lint(dir);
  } finally {
    if (dir) rmSync(dir, { recursive: true, force: true });
  }
}
