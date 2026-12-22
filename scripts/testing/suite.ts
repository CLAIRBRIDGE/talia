import { execFileSync } from "node:child_process";
import {
  appendFileSync,
  chmodSync,
  copyFileSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  realpathSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { availableParallelism } from "node:os";
import { join } from "node:path";
import { hookOnlyFilter } from "../ci/hook_only_filter.ts";
import { checkGateInputs, failureFilter, failures, leanPattern, verifyFailures } from "./gate_failures.ts";
import { withLabels } from "./labels.ts";
import {
  exclusiveFilter,
  key,
  listing,
  type Profile,
  parallelism,
  type Row,
  rows,
  schedule,
  type Task,
  validateInventory,
  validateTask,
} from "./matrix.ts";
import { argsFor, type List, split } from "./partition.ts";

export { argsFor, split };

import { packRuntime } from "./runtime_archive.ts";
import { changedPaths, laneCommands, laneFor, ROOT, readRules, select, testCommands } from "./select_tests.ts";
import { availableGiB, runPhase, runPlan } from "./selector_runtime.ts";
import { toolReaders } from "./selector_tool_readers.ts";
import { planLines, priority } from "./test_plan.ts";

const env = process.env;
function required(name: string) {
  const value = env[name];
  if (!value) throw Error("Missing " + name);
  return value;
}
function output(name: string, value: unknown) {
  appendFileSync(required("GITHUB_OUTPUT"), name + "=" + JSON.stringify(value) + "\n");
}
function run(command: string, ...args: string[]) {
  console.log([command, ...args].join(" "));
  execFileSync(command, args, { stdio: "inherit" });
}
function copy(name: string, into: string) {
  const path = Bun.which(name);
  if (!path) throw Error("Missing " + name);
  copyFileSync(path, join(into, name));
}

function archive(suite: string, mode: "ci" | "release" | "hooks") {
  const profile =
    mode === "release"
      ? ["--release"]
      : ["--cargo-profile", mode === "ci" ? "test-fast" : "release-hooks", "--features", "test-hooks"];
  if (mode === "hooks" && process.platform === "linux" && process.arch === "arm64") env.CARGO_BUILD_JOBS = "1";
  const path = join(required("RUNNER_TEMP"), "build.tar.zst");
  run("cargo", "nextest", "archive", ...profile, "--locked", "--archive-file", path);
  copy("cargo-nextest", suite);
  copy("bun", suite);

  // Extract once outside the uploaded directory. Subsequent lists reuse Nextest's metadata.
  const dir = join(required("RUNNER_TEMP"), "inventory");
  mkdirSync(dir);
  const metadata = join(dir, "target/nextest");
  let source = ["--archive-file", path, "--extract-to", dir];
  const list: List = (lane, filter, shard = 0, parts = 2) => {
    const args = [
      "nextest",
      "list",
      ...source,
      "--workspace-remap",
      ROOT,
      "--message-format",
      "json",
      ...argsFor(lane, filter, shard, parts),
    ];
    const json = execFileSync("cargo-nextest", args, { maxBuffer: 64 * 1024 * 1024, encoding: "utf8" });
    source = [
      "--binaries-metadata",
      join(metadata, "binaries-metadata.json"),
      "--cargo-metadata",
      join(metadata, "cargo-metadata.json"),
      "--target-dir-remap",
      join(dir, "target"),
    ];
    return listing(JSON.parse(json));
  };
  return { list, dir, path };
}

export function gateFilter(extra: string, hooks?: string) {
  const direct = "not test(" + leanPattern.toString() + ")";
  const extraReaders = [...toolReaders(ROOT)[0]]
    .filter(([name, tools]) => tools.includes("lean") && !leanPattern.test(name))
    .map(([name]) => "test(=" + name + ")");
  let filter = extraReaders.length ? "(" + direct + ") - (" + extraReaders.join(" | ") + ")" : direct;
  if (extra) filter = "(" + filter + ") & (" + extra + ")";
  if (hooks) filter = "(" + filter + ") & ((" + hooks + ") | test(/^cli::build_identity::/))";
  return filter;
}

export function ciFilters(units: string[]) {
  const filters = new Map<Profile, string>();
  for (const [label, cmd] of testCommands(units, { ci: true })) {
    const lane = laneFor(label);
    if (lane === "default" || lane === "tools") filters.set(lane, cmd[cmd.indexOf("-E") + 1]);
  }
  // Named selections and cross-tool readers may also be in a storage sweep.
  const tools = filters.get("tools"),
    defaults = filters.get("default");
  if (tools && defaults) filters.set("default", "(" + defaults + ") - (" + tools + ")");
  return filters;
}

export function ciRustTasks(
  list: List,
  filters: Map<Profile, string>,
  alone: Set<string>,
  partition: boolean,
  isolate: boolean,
  cap: number,
) {
  const tasks: Task[] = [];
  for (const [lane, filter] of filters)
    tasks.push(
      ...split(list, lane, filter, alone, partition, isolate && !(lane === "default" && filters.has("tools")), cap),
    );
  return tasks;
}
function ciTasks(list: List, alone: Set<string>, cap: number) {
  const base = env.BASE;
  const partition = env.PARALLEL === "true";
  const units = base ? select(changedPaths(base + "..HEAD"), readRules()) : ["all"];
  const tasks = ciRustTasks(list, ciFilters(units), alone, partition, env.ISOLATE === "true", cap);
  const commands = testCommands(units, { ci: true });
  const seeds = laneCommands(commands, "seeds").length > 0;
  const reports = laneCommands(commands, "reports").length > 0;
  const models = join(required("RUNNER_TEMP"), "models");
  if (seeds || reports) {
    mkdirSync(models);
    copy("bun", models);
  }
  const dir = join(models, "seed");
  if (seeds)
    run(
      "python3",
      "-B",
      "tests/symbolic-seeds/run.py",
      "--prepare-dir",
      dir,
      "--cargo-profile",
      "test-fast",
      "--features",
      "test-hooks",
    );
  else if (reports) {
    mkdirSync(dir);
    copyFileSync("target/test-fast/talia", join(dir, "talia"));
  }
  for (const lane of ["seeds", "reports"] as const) {
    if (lane === "seeds" ? !seeds : !reports) continue;
    tasks.push({
      row: { lane, name: lane, id: lane, single: false, count: 1, jvm: false, lean: false, shard: 0 },
      filter: "",
    });
  }
  const expected: unknown = partition ? ["default"] : JSON.parse(required("LANES"));
  if (
    !Array.isArray(expected) ||
    expected.length === 0 ||
    JSON.stringify([...new Set(tasks.map(({ row }) => row.lane))].sort()) !== JSON.stringify(expected.toSorted())
  )
    throw Error("Selected lanes do not match CI plan");
  return tasks;
}

function identity(mode: string) {
  return {
    mode,
    head: required("GITHUB_SHA"),
    os: process.platform,
    arch: process.arch,
    workspace: realpathSync(ROOT),
  };
}

function gateTasks(list: List, mode: "release" | "hooks", alone: Set<string>, cap: number) {
  const inventory = list(mode, "all()").inventory;
  const file = join(required("RUNNER_TEMP"), "release.json");
  let hooks: string | undefined;
  if (mode === "release") {
    const count = Object.values(inventory["rust-suites"]).reduce(
      (n, suite) => n + Object.keys(suite.testcases ?? {}).length,
      0,
    );
    writeFileSync(file, JSON.stringify({ build: identity("release"), count, inventory }));
  } else {
    const previous: unknown = JSON.parse(readFileSync(file, "utf8"));
    if (
      !previous ||
      typeof previous !== "object" ||
      !("build" in previous) ||
      JSON.stringify(previous.build) !== JSON.stringify(identity("release"))
    )
      throw Error("Wrong release inventory");
    hooks = hookOnlyFilter(validateInventory(previous), inventory);
  }
  return gateRows(list, mode, alone, hooks, env, cap);
}

export function gateRows(
  list: List,
  mode: "release" | "hooks",
  alone: Set<string>,
  hooks: string | undefined,
  inputs: NodeJS.ProcessEnv,
  cap = 8,
) {
  const focus = inputs.TALIA_GATE_FAILURES;
  if (inputs.QUALIFY === "true") {
    if (focus || inputs.FILTER || !["linux-arm64", "macos-arm64"].includes(inputs.GATE_PLATFORM ?? ""))
      throw Error("Qualification requires an unfiltered ARM platform");
    if (mode === "hooks" && (!hooks || hooks === "none()")) throw Error("Missing hook-only tests");
    const filter = mode === "release" ? "all()" : "(" + hooks + ") | test(/^cli::build_identity::/)";
    const tasks = split(list, mode, filter, alone, false, inputs.ISOLATE === "true", cap);
    if (!tasks.length) throw Error("Empty qualification suite");
    return tasks;
  }
  checkGateInputs(focus, inputs.FILTER);
  if (!focus)
    return split(list, mode, gateFilter(inputs.FILTER ?? "", hooks), alone, false, inputs.ISOLATE === "true", cap);
  const expected = failures(inputs.GATE_PLATFORM ?? "", mode, focus);
  if (!expected.length) return [];
  const filter = gateFilter(failureFilter(expected), hooks);
  const selected = list(mode, filter);
  verifyFailures(expected, selected.matches);
  console.log("Exact diagnostic selection", JSON.stringify(expected));
  const tasks = schedule(mode, failureFilter(expected), selected.matches, alone);
  const normal = expected.filter((test) => !alone.has(key(test)));
  for (const task of tasks) {
    if (task.row.lean) throw Error("Lean tests are excluded from release qualification");
    if (task.row.single) continue;
    task.row.selected = normal.map(key);
    task.filter = failureFilter(normal);
    verifyFailures(normal, list(mode, task.filter).matches);
  }
  return tasks;
}

// The matrix output travels separately from the archive. Pin each replay to
// the exact selection, partition and payload that the producer verified.
export async function payloadDigest(folder: string, lane: Row["lane"]) {
  const files =
    lane === "seeds"
      ? ["seed/talia", "seed/replay"]
      : lane === "reports"
        ? ["seed/talia"]
        : ["tests.tar.zst", "cargo-nextest"];
  const digest = new Bun.CryptoHasher("sha256");
  for (const name of files) {
    const file = Bun.file(join(folder, name));
    if (!file.size) throw Error("Missing replay input " + name);
    digest.update(name + ":" + file.size + ":");
    for await (const chunk of file.stream()) digest.update(chunk);
  }
  return digest.digest("hex");
}

export function replayId({ row, filter }: Task, digest: string) {
  return row.lane + "-" + Bun.SHA256.hash(JSON.stringify([{ ...row, id: "" }, filter, digest]), "hex");
}

async function prepare(mode: "ci" | "release" | "hooks", suite: string) {
  const cap = parallelism(env.TALIA_EXCLUSIVE_MAX_PARALLEL);
  if (!["true", "false"].includes(required("ISOLATE"))) throw Error("Invalid isolation plan");
  mkdirSync(suite);
  const { list, dir, path } = archive(suite, mode);
  const exclusive = env.ISOLATE === "true";
  const alone = new Set(exclusive ? list("tools", exclusiveFilter()).matches.map(key) : []);
  const tasks = mode === "ci" ? ciTasks(list, alone, cap) : gateTasks(list, mode, alone, cap);
  const modelTask = (task: Task) => task.row.lane === "seeds" || task.row.lane === "reports";
  const models = tasks.filter(modelTask);
  const runtime = tasks.filter((task) => !modelTask(task));
  const transfer = runtime.length ? await packRuntime(dir, join(suite, "tests.tar.zst")) : 0;
  const groups = new Map(tasks.map(({ row }) => [row, row.parts ? row.lane : row.id]));
  const manifest = async (folder: string, entries: Task[]) => {
    const digests = new Map<string, string>();
    for (const task of entries) {
      const lane = task.row.lane;
      const key = modelTask(task) ? lane : "runtime";
      const digest = digests.get(key) ?? (await payloadDigest(folder, lane));
      digests.set(key, digest);
      task.row.id = replayId(task, digest);
    }
    writeFileSync(join(folder, "plan.json"), JSON.stringify({ build: identity(mode), tasks: entries }));
    return readdirSync(folder, { recursive: true, encoding: "utf8" }).reduce((size, name) => {
      const item = statSync(join(folder, name));
      return size + (item.isFile() ? item.size : 0);
    }, 0);
  };
  const modelBytes = models.length ? await manifest(join(required("RUNNER_TEMP"), "models"), models) : 0;
  const runtimeBytes = await manifest(suite, runtime);
  // Start the independent ordinary workloads before the queue of single cases.
  const ordinary =
    mode !== "ci" && env.TALIA_GATE_FAILURES
      ? failures(required("GATE_PLATFORM"), mode, env.TALIA_GATE_FAILURES)
          .map(key)
          .filter((name) => !alone.has(name))
      : [];
  const matrix = withLabels(
    tasks.map(({ row }) => ({ ...row, group: groups.get(row) })).sort((a, b) => priority(a) - priority(b)),
    ordinary.length === 1 ? ordinary[0] : undefined,
  );
  const total = matrix.reduce((n, r) => n + r.count, 0);
  rows(JSON.stringify(matrix), mode === "ci" ? ["default", "tools", "seeds", "reports"] : [mode]);
  output("matrix", matrix);
  output("total", total);
  output("parallelism", cap);
  if (mode !== "ci" && env.QUALIFY === "true") output("qualification", true);
  const lines = planLines(mode, matrix, cap, statSync(path).size, transfer, runtimeBytes, modelBytes);
  if (ordinary.length)
    lines.push(
      "",
      "<details><summary>Selected tests</summary>",
      "",
      ...ordinary.map((name) => "- `" + name + "`"),
      "",
      "</details>",
    );
  console.log(lines.join("\n"));
  if (env.GITHUB_STEP_SUMMARY) appendFileSync(env.GITHUB_STEP_SUMMARY, lines.join("\n") + "\n");
}

export function workers(row: Row, cpus = availableParallelism()) {
  if (row.single || row.selected?.length === 1) return 1;
  if (row.lane === "tools" && row.jvm) return Math.min(cpus, 16);
  return cpus;
}

export function readTask(raw: string, mode: string, id: string) {
  if (!["ci", "release", "hooks"].includes(mode)) throw Error("Unknown replay mode");
  const plan: { build: unknown; tasks: Task[] } = JSON.parse(raw);
  if (JSON.stringify(plan.build) !== JSON.stringify(identity(mode)))
    throw Error("Archive commit, configuration or workspace differs from the build");
  const matrix = rows(
    JSON.stringify(plan.tasks.map((task) => task.row)),
    mode === "ci" ? ["default", "tools", "seeds", "reports"] : [mode],
  );
  const task = plan.tasks[matrix.findIndex((row) => row.id === id)];
  if (!task || typeof task.filter !== "string") throw Error("Missing planned test " + id);
  validateTask(task);
  return task;
}

async function replay(suite: string) {
  const mode = required("MODE");
  const task = readTask(readFileSync(join(suite, "plan.json"), "utf8"), mode, required("ROW"));
  const { row, filter } = task;
  if (replayId(task, await payloadDigest(suite, row.lane)) !== row.id)
    throw Error("Replay selection or payload differs from scheduled row");
  console.log("Replay identity", JSON.stringify(row));
  console.log("Running " + row.name + " (" + row.count + ")");
  if (row.lane === "seeds" || row.lane === "reports") {
    const dir = join(suite, "seed");
    chmodSync(join(dir, "talia"), 0o755);
    if (row.lane === "seeds") {
      chmodSync(join(dir, "replay"), 0o755);
      env.TALIA_SEED_BIN_DIR = dir;
    } else env.STOPS_TALIA = join(dir, "talia");
    const units = [row.lane === "seeds" ? "symbolic_seeds" : "report_models"];
    return runPlan(laneCommands(testCommands(units, { ci: true }), row.lane), true, { summary: "" });
  }
  if (!filter) throw Error("Missing Nextest expression");
  chmodSync(join(suite, "cargo-nextest"), 0o755);
  mkdirSync("target/tmp", { recursive: true });
  const threads = workers(row);
  console.log("Nextest threads", threads, "CPUs", availableParallelism(), "available GiB", availableGiB());
  return runPhase(
    row.name,
    [
      join(suite, "cargo-nextest"),
      "nextest",
      "run",
      "--archive-file",
      join(suite, "tests.tar.zst"),
      "--workspace-remap",
      ROOT,
      "--extract-to",
      ROOT,
      "--extract-overwrite",
      "--no-fail-fast",
      ...(env.TALIA_DIAGNOSTIC_PLATFORM ? ["--status-level", "pass"] : []),
      "--no-tests",
      "fail",
      "--test-threads",
      String(threads),
      ...argsFor(row.lane, filter, row.shard, row.parts),
    ],
    true,
    { summary: "" },
  );
}

if (import.meta.main) {
  const [mode] = Bun.argv.slice(2);
  const suite = join(required("RUNNER_TEMP"), "suite");
  if (mode === "replay") process.exitCode = await replay(suite);
  else if (mode === "ci" || mode === "release" || mode === "hooks") await prepare(mode, suite);
  else throw Error("Expected ci, release, hooks or replay");
}
