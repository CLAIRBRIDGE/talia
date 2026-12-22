import {
  appendFileSync,
  cpSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";
import { linuxAvailableBytes } from "../ci/runner_memory.ts";
import schedule from "../lean/schedule.json";

export type Command = [label: string, args: string[]];
type Result<T> = T | Promise<T>;
type ProcessResult = [status: number, output: string];
type LeanRunner = (args: string[], cwd?: string) => Result<ProcessResult>;
type Log = (line: string) => void;
type LeanPhase = {
  ci: boolean;
  usage: Bun.ResourceUsage[];
  log: Log;
};
export type LeanOptions = Partial<LeanPhase> & {
  which?: (name: string) => boolean | string | null;
  run?: LeanRunner;
  lake?: (build: string[], root: string[], run: LeanRunner, dir: string) => Result<ProcessResult>;
};
export type PhaseOptions = {
  run?: (args: string[], usage: Bun.ResourceUsage[]) => Result<[number, string?]>;
  lean?: (commands: Command[], options: LeanPhase) => Result<number>;
  log?: Log;
  summary?: string;
};
const message = (error: unknown) => (error instanceof Error ? error.message : String(error));
const ROOT = resolve(import.meta.dir, "../..");
const LIBRARY = "Lean Talia library";
const read = (path: string) => readFileSync(path, "utf8");

export function proofSchedule() {
  const groups = schedule.flatMap(({ group, parts }) =>
    Array.from({ length: parts }, (_, i): [string, string | null] => [group, parts > 1 ? `${i + 1}/${parts}` : null]),
  );
  const heavy = new Set(schedule.filter((item) => item.heavy).map((item) => item.group));
  return { groups, heavy };
}

export function leanCommands(python: string): Command[] {
  const bundle = process.platform === "linux" ? "linux" : "darwin_aarch64";
  const local = join(ROOT, `.tools/lean-4.24.0-${bundle}`, "bin/lean");
  const lean = process.env.TALIA_LEAN || (existsSync(local) ? local : Bun.which("lean") || "lean");
  const lake = join(dirname(Bun.which(lean) || lean), "lake");
  const check = (name: string) => [python, "-B", `scripts/lean/check_lean_${name}.py`, "--lean", lean];
  const commands: Command[] = [];
  for (const [group, part] of [["base"], ...proofSchedule().groups]) {
    const command = [...check("talia"), "--group", group];
    if (part) command.push("--shard", part);
    commands.push([`${LIBRARY} (${group}${part ? ` ${part}` : ""})`, command]);
  }
  return [
    ...commands,
    [`${LIBRARY} (fairness)`, check("fairness")],
    [`${LIBRARY} (view)`, check("view")],
    [`${LIBRARY} (Lake build)`, [lake, "-d", "proofs", "build"]],
    [`${LIBRARY} (root module)`, [lake, "-d", "proofs", "env", "lean", "proofs/Talia.lean"]],
  ];
}

export function cpuSet(text: string) {
  const cpus = new Set<number>();
  for (const part of text.split(",")) {
    const match = part.trim().match(/^(\d+)(?:-(\d+))?$/);
    if (!match || Number(match[2] ?? match[1]) > 1048575) throw Error("Invalid TALIA_CPUS range");
    for (let n = +match[1]; n <= +(match[2] ?? match[1]); n++) cpus.add(n);
  }
  return cpus;
}

function allowedCPUs() {
  if (process.platform !== "linux") return null;
  const allowed = read("/proc/self/status").match(/^Cpus_allowed_list:\s*(.+)$/m)?.[1];
  if (!allowed) return null;
  const cpus = cpuSet(allowed);
  if (!process.env.TALIA_CPUS) return cpus;
  const requested = cpuSet(process.env.TALIA_CPUS);
  const mask = new Set([...requested].filter((n) => cpus.has(n)));
  return mask.size ? mask : cpus;
}

export function withAffinity(command: string[]) {
  if (!process.env.TALIA_CPUS) return command;
  const mask = allowedCPUs();
  return mask ? ["taskset", "-c", [...mask].join(","), ...command] : command;
}

export function availableGiB() {
  const bytes = linuxAvailableBytes();
  return bytes === null ? null : bytes / 2 ** 30;
}

export function leanPlan(
  heavy: number,
  light: number,
  env: Record<string, string | undefined> = process.env,
  cpus = allowedCPUs()?.size ?? availableParallelism(),
): [number, number] {
  const memory = env.TALIA_LEAN_MEMORY_GIB ? Number(env.TALIA_LEAN_MEMORY_GIB) : availableGiB();
  let slots = memory == null ? 1 : Math.max(1, Math.min(heavy, Math.floor((memory - heavy - 2) / 18)));
  if (env.TALIA_LEAN_HEAVY_SLOTS) slots = Math.max(1, Number(env.TALIA_LEAN_HEAVY_SLOTS));
  let jobs = Math.floor(cpus / 2) - heavy;
  if (memory != null)
    jobs = Math.min(jobs, Math.floor(memory - Math.min(slots, heavy) * 18 - Math.max(0, heavy - slots)));
  if (env.TALIA_LEAN_JOBS) jobs = Number(env.TALIA_LEAN_JOBS);
  if (!Number.isInteger(slots) || !Number.isInteger(jobs)) throw Error("Invalid Lean concurrency settings");
  return [slots, Math.max(1, Math.min(light, jobs))];
}

export function phaseEnv(env: NodeJS.ProcessEnv = process.env, ci = false): NodeJS.ProcessEnv {
  if (!ci) return env;
  const binary = env.TALIA_BIN ? resolve(ROOT, env.TALIA_BIN) : undefined;
  const fuzz = env.TALIA_FUZZ_BIN ? resolve(ROOT, env.TALIA_FUZZ_BIN) : binary;
  if (!binary && !fuzz) return env;
  return {
    ...env,
    ...(binary ? { TALIA_BIN: binary } : {}),
    ...(fuzz ? { TALIA_FUZZ_BIN: fuzz } : {}),
  };
}

async function spawn(
  command: string[],
  usage: Bun.ResourceUsage[],
  capture = false,
  cwd = ROOT,
  ci = false,
): Promise<ProcessResult> {
  const child = Bun.spawn(withAffinity(command), {
    cwd,
    env: phaseEnv(process.env, ci),
    stdin: "inherit",
    stdout: capture ? "pipe" : "inherit",
    stderr: capture ? "pipe" : "inherit",
    detached: capture && process.platform !== "win32",
  });
  let expired = false;
  const timeout =
    capture &&
    setTimeout(() => {
      expired = true;
      try {
        if (process.platform === "win32") child.kill("SIGKILL");
        else process.kill(-child.pid, "SIGKILL");
      } catch {
        child.kill("SIGKILL");
      }
    }, 1800000);
  try {
    const [status, output, errors] = await Promise.all([
      child.exited,
      capture ? new Response(child.stdout).text() : "",
      capture ? new Response(child.stderr).text() : "",
    ]);
    const stats = child.resourceUsage();
    if (stats) usage.push(stats);
    return [expired ? 124 : status, output + errors];
  } finally {
    if (timeout) clearTimeout(timeout);
  }
}

async function lakeBuild(build: string[], root: string[], run: LeanRunner, dir: string): Promise<ProcessResult> {
  const folder = join(dir, "proofs");
  cpSync(join(ROOT, "proofs"), folder, {
    recursive: true,
    filter: (name) => basename(name) !== ".lake",
  });
  const [status, output] = await run([build[0], "-d", folder, ...build.slice(3)], folder);
  if (status) return [status, output];
  const [code, checked] = await run(
    [root[0], "-d", folder, ...root.slice(3, -1), basename(root[root.length - 1])],
    folder,
  );
  return [code, output + checked + (code ? "" : "Checked Talia (Talia.lean)\n")];
}

export async function runLeanTalia(
  commands: Command[],
  {
    ci = false,
    usage = [],
    which = Bun.which,
    run = (args, cwd) => spawn(args, usage, true, cwd),
    lake = lakeBuild,
    log = console.log,
  }: LeanOptions = {},
) {
  const [base, ...variants] = commands.slice(0, -4);
  const [fairness, view, [lakeLabel, build], [, root]] = commands.slice(-4);
  const strict = Number(process.env.TALIA_REQUIRE_TOOLS === "1");
  if (!which(base[1][4])) {
    console.error(`${LIBRARY}: not run. Lean is unavailable at ${base[1][4]}. Set TALIA_LEAN.`);
    return strict;
  }
  const hasLake = which(build[0]);
  if (!hasLake) console.error(`${lakeLabel}: not run. Lake is unavailable at ${build[0]}.`);
  const { heavy } = proofSchedule();
  const large = variants.filter(([, cmd]) => heavy.has(cmd[cmd.indexOf("--group") + 1]));
  const small = variants.filter((item) => !large.includes(item));
  const [slots, jobs] = leanPlan(large.length, small.length);
  const temp = mkdtempSync(join(tmpdir(), "talia-lean-"));
  const saved = join(temp, "build"),
    gate = join(temp, "gate");
  const started = performance.now();
  const statuses = new Map<string, number>();
  async function timed(label: string, callback: () => Result<ProcessResult>) {
    const start = performance.now();
    let status: number, output: string;
    try {
      [status, output] = await callback();
    } catch (error) {
      status = 1;
      output = message(error);
    }
    if (status && ci) log(`::error::${label} failed (exit ${status})`);
    statuses.set(label, status);
    log(
      `${label}: ${status ? `FAIL (exit ${status})` : "PASS"} in ${((performance.now() - start) / 60000).toFixed(1)} min\n${output.trimEnd()}`,
    );
    return status;
  }
  async function worker(queue: Command[]) {
    while (queue.length) {
      const item = queue.shift();
      if (!item) break;
      const [label, cmd] = item;
      await timed(label, () => run([...cmd, "--build", saved, "--heavy-gate", gate]));
    }
  }
  try {
    mkdirSync(gate);
    for (let i = 0; i < slots; i++) writeFileSync(join(gate, `slot-${i}`), "");
    const first = timed(base[0], () => run([...base[1], "--save-build", saved]));
    const others: (Promise<number> | Promise<void>)[] = [fairness, view].map(([label, cmd]) =>
      timed(label, () => run(cmd)),
    );
    if (hasLake) others.push(timed(lakeLabel, () => lake(build, root, run, temp)));
    if (await first) {
      for (const [label] of variants) log(`${label}: not run. The base build failed.`);
    } else {
      log(
        `${LIBRARY}: ${large.length} heavy groups, ${slots} heavy compile slots, ${small.length} other groups, ${jobs} at once`,
      );
      others.push(
        ...Array.from({ length: large.length }, () => worker(large)),
        ...Array.from({ length: jobs }, () => worker(small)),
      );
    }
    await Promise.all(others);
    log(`${LIBRARY}: ${((performance.now() - started) / 60000).toFixed(1)} min`);
    return (!hasLake && strict) || commands.map(([label]) => statuses.get(label)).find(Boolean) || 0;
  } finally {
    rmSync(temp, { recursive: true, force: true });
  }
}

function isLeanPlan(command: string[] | Command[]): command is Command[] {
  return Array.isArray(command[0]);
}

export async function runPhase(
  label: string,
  command: string[] | Command[],
  ci: boolean,
  { run, lean = runLeanTalia, log = console.log, summary = process.env.GITHUB_STEP_SUMMARY }: PhaseOptions = {},
) {
  const execute = run ?? ((args: string[], stats: Bun.ResourceUsage[]) => spawn(args, stats, false, ROOT, ci));
  const usage: Bun.ResourceUsage[] = [],
    start = performance.now();
  let status: number;
  try {
    if (isLeanPlan(command)) status = await lean(command, { ci, usage, log });
    else if (
      label === "Lean and TLC emitter rules" &&
      (!Bun.which(command[4]) || !Bun.which(command[6]) || !existsSync(resolve(ROOT, command[8])))
    ) {
      console.error(`${label}: not run. Set TALIA_LEAN, TALIA_JAVA, and TALIA_TLC_JAR.`);
      status = Number(process.env.TALIA_REQUIRE_TOOLS === "1");
    } else [status] = await execute(command, usage);
  } catch (error) {
    console.error(`${label}: ${message(error)}`);
    status = 1;
  }
  if (!ci) return status;
  if (status) log(`::error::${label} failed (exit ${status})`);
  let row = `${label} | exit ${status} | elapsed ${((performance.now() - start) / 1000).toFixed(2)}s`;
  if (usage.length) {
    const seconds = (field: "user" | "system") =>
      (usage.reduce((sum, stats) => sum + Number(stats.cpuTime[field]), 0) / 1e6).toFixed(2);
    const mib = Math.max(...usage.map((stats) => stats.maxRSS)) / 2 ** 20;
    row += ` | child CPU ${seconds("user")}s user, ${seconds("system")}s system | largest child RSS = ${mib.toFixed(1)} MiB`;
  } else row += " | child CPU and RSS unavailable";
  log(row);
  if (summary) {
    try {
      appendFileSync(summary, `- ${row}\n`);
    } catch (error) {
      console.error(`Could not write the step summary: ${message(error)}`);
    }
  }
  return status;
}

export async function runPlan(commands: Command[], ci = false, options?: PhaseOptions) {
  const lean: Command[] = [];
  let result = 0;
  for (const [label, command] of commands) {
    if (label.startsWith(`${LIBRARY} (`)) lean.push([label, command]);
    else {
      const status = await runPhase(label, command, ci, options);
      result ||= status;
    }
  }
  if (lean.length) {
    const status = await runPhase(LIBRARY, lean, ci, options);
    result ||= status;
  }
  return result;
}
