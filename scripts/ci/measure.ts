#!/usr/bin/env bun
import { appendFileSync, readdirSync, readFileSync, statfsSync } from "node:fs";
import { availableParallelism, freemem } from "node:os";
import { isAbsolute, join } from "node:path";
import { linuxAvailableBytes } from "./runner_memory.ts";

const MIB = 2 ** 20;
const phase = /^[a-z][a-z0-9-]{0,47}$/;
type Reading = number | null;
type Space = { ramMiB: Reading; diskMiB: Reading };
export type Observation = Space & {
  step: string;
  exit: number;
  seconds: number;
  user: Reading;
  system: Reading;
  rssMiB: Reading;
};

function logPath() {
  const dir = process.env.RUNNER_TEMP;
  if (!dir || !isAbsolute(dir)) throw Error("Missing runner directory");
  return join(dir, "talia-steps.jsonl");
}

function sample(read: () => Reading, previous: Reading) {
  try {
    const bytes = read();
    if (bytes !== null && Number.isFinite(bytes) && bytes >= 0)
      return Math.min(previous ?? Infinity, Math.floor(bytes / MIB));
  } catch {}
  return previous;
}

function update(space: Space) {
  space.ramMiB = sample(process.platform === "linux" ? linuxAvailableBytes : freemem, space.ramMiB);
  space.diskMiB = sample(() => {
    const fs = statfsSync(".");
    return fs.bavail * fs.bsize;
  }, space.diskMiB);
}

// A captured Lean command can start its own process group below the shell.
function childGroups(leader: number) {
  const groups = new Set([leader]);
  if (process.platform !== "linux") return groups;
  const deadline = performance.now() + 250;
  const descendants = new Set([leader]);
  for (const pid of descendants) {
    if (performance.now() >= deadline) break;
    try {
      const stat = readFileSync(`/proc/${pid}/stat`, "utf8");
      const group = Number(stat.slice(stat.lastIndexOf(")") + 2).split(" ")[2]);
      if (group === pid) groups.add(pid);
      const tasks = `/proc/${pid}/task`;
      for (const tid of readdirSync(tasks)) {
        if (performance.now() >= deadline) break;
        try {
          for (const id of readFileSync(join(tasks, tid, "children"), "utf8").split(" ")) {
            if (/^[1-9]\d*$/.test(id)) descendants.add(Number(id));
          }
        } catch {}
      }
    } catch {}
  }
  return groups;
}

async function stopGroups(pid: number, signal: "SIGINT" | "SIGTERM") {
  const groups = childGroups(pid);
  function send(value: NodeJS.Signals | 0) {
    for (const group of groups) {
      try {
        process.kill(-group, value);
      } catch {
        groups.delete(group);
      }
    }
  }
  send(signal);
  for (let i = 0; groups.size && i < 20; i++) {
    await Bun.sleep(50);
    send(0);
  }
  if (groups.size) {
    send("SIGKILL");
    await Bun.sleep(100);
  }
}

async function waitForStep(child: Bun.Subprocess) {
  let cancelled = 0;
  let stopped: Promise<void> | undefined;
  const forced = Promise.withResolvers<number>();
  function cancel(signal: "SIGINT" | "SIGTERM") {
    if (cancelled) return;
    cancelled = signal === "SIGINT" ? 130 : 143;
    stopped = stopGroups(child.pid, signal).then(() => forced.resolve(137));
  }
  const interrupt = () => cancel("SIGINT");
  const terminate = () => cancel("SIGTERM");
  process.on("SIGINT", interrupt);
  process.on("SIGTERM", terminate);
  try {
    const exit = await Promise.race([child.exited, forced.promise]);
    // Bash can exit before a worker that ignored the first signal.
    if (stopped) {
      await stopped;
      child.unref();
    }
    return exit || cancelled;
  } finally {
    process.off("SIGINT", interrupt);
    process.off("SIGTERM", terminate);
  }
}

type Usage = Pick<Bun.ResourceUsage, "cpuTime" | "maxRSS">;
export function childUsage(usage: Usage | undefined, platform = process.platform) {
  return {
    user: usage ? Number(usage.cpuTime.user) / 1e6 : null,
    system: usage ? Number(usage.cpuTime.system) / 1e6 : null,
    rssMiB: usage && platform === "linux" ? usage.maxRSS / MIB : null,
  };
}

async function measure(step: string, path: string) {
  const low: Space = { ramMiB: null, diskMiB: null };
  update(low);
  const start = performance.now();
  const child = Bun.spawn(["bash", "--noprofile", "--norc", "-eo", "pipefail", "--", path], {
    stdio: ["inherit", "inherit", "inherit"],
    detached: true,
  });
  const interval = setInterval(() => update(low), 5000);
  const exit = await waitForStep(child);
  clearInterval(interval);
  process.exitCode = exit;
  try {
    const seconds = (performance.now() - start) / 1000;
    update(low);
    const row: Observation = {
      step,
      exit,
      seconds,
      ...childUsage(child.resourceUsage()),
      ...low,
    };
    const json = JSON.stringify(row);
    console.log(`Step resources ${json}`);
    appendFileSync(logPath(), `${json}\n`, { mode: 0o600 });
  } catch {
    console.warn("Could not save the step measurements. The command exit code still applies.");
  }
}

function object(value: unknown): value is Record<string, unknown> {
  return !!value && typeof value === "object" && !Array.isArray(value);
}

function valid(value: unknown): value is number {
  return typeof value === "number" && Number.isFinite(value) && value >= 0;
}

function observation(value: unknown): value is Observation {
  return (
    object(value) &&
    typeof value.step === "string" &&
    phase.test(value.step) &&
    valid(value.exit) &&
    Number.isInteger(value.exit) &&
    value.exit <= 255 &&
    valid(value.seconds) &&
    value.seconds > 0 &&
    [value.user, value.system, value.rssMiB, value.ramMiB, value.diskMiB].every((n) => n === null || valid(n))
  );
}

export function readRows(source: string) {
  const rows: Observation[] = [];
  let invalid = 0;
  for (const line of source.split("\n")) {
    if (!line) continue;
    try {
      const row: unknown = JSON.parse(line);
      if (observation(row)) {
        rows.push(row);
        continue;
      }
    } catch {}
    invalid++;
  }
  return { rows, invalid };
}

const limits = {
  maxSeconds: "wall s",
  minCpuPercent: "CPU %",
  maxRssMiB: "RSS MiB",
  minRamMiB: "RAM MiB",
  minDiskMiB: "free disk MiB",
};
type Budget = Partial<Record<keyof typeof limits, number>>;
function budget(value: unknown): value is Budget {
  return (
    object(value) &&
    Object.keys(value).length > 0 &&
    Object.entries(value).every(
      ([k, n]) => Object.hasOwn(limits, k) && valid(n) && n > 0 && (k !== "minCpuPercent" || n <= 100),
    )
  );
}

function parseBudgets(raw: string) {
  const result = new Map<string, Budget>();
  if (!raw) return result;
  const parsed: unknown = JSON.parse(raw);
  if (!object(parsed)) throw Error("Invalid budgets");
  for (const [key, entry] of Object.entries(parsed)) {
    if (!/^[a-zA-Z0-9_-]+(?:\.[a-zA-Z0-9_-]+){4,5}$/.test(key) || !budget(entry)) throw Error("Invalid budget");
    result.set(key, entry);
  }
  return result;
}

function compare(row: Observation, percent: Reading, budget: Budget) {
  const readings = {
    maxSeconds: row.seconds,
    minCpuPercent: percent,
    maxRssMiB: row.rssMiB,
    minRamMiB: row.ramMiB,
    minDiskMiB: row.diskMiB,
  };
  const failures = [];
  for (const key of Object.keys(limits) as (keyof typeof limits)[]) {
    const limit = budget[key];
    if (limit === undefined) continue;
    const value = readings[key];
    const min = key.startsWith("min");
    if (value === null) failures.push(`${limits[key]} unavailable`);
    else if (min ? value < limit : value > limit) failures.push(limits[key] + (min ? " below " : " above ") + limit);
  }
  return failures;
}

const show = (value: Reading, digits = 0) => (value === null ? "n/a" : value.toFixed(digits));

export function report(source: string, job: string, group: string, cpus: number, raw: string) {
  const { rows, invalid } = readRows(source);
  const warnings = [];
  let budgets = new Map<string, Budget>();
  try {
    budgets = parseBudgets(raw);
  } catch {
    warnings.push("Check the format of TALIA_STEP_BUDGETS. No budgets were applied.");
  }
  if (invalid) warnings.push(`Ignored ${invalid} invalid measurements.`);
  if (!rows.length) return { summary: "No step measurements were available.\n", warnings };
  const field = (s: string) => (/^[a-zA-Z0-9_-]{1,64}$/.test(s) ? s : "unknown");
  const key = [field(job), ...(group ? [field(group)] : []), process.platform, process.arch, cpus].join(".");
  const lines = [
    `### Step resources for \`${key}\``,
    "",
    "| Step | Exit | Wall s | CPU s | Mean cores | CPU % | Peak RSS MiB | RAM left MiB | Free disk MiB | Budget |",
    "|---|---:|---:|---:|---:|---:|---:|---:|---:|---|",
  ];
  let seconds = 0;
  for (const row of rows) {
    const cpu = row.user === null || row.system === null ? null : row.user + row.system;
    const cores = cpu === null ? null : cpu / row.seconds;
    const percent = cores === null ? null : (100 * cores) / cpus;
    const budget = budgets.get(`${key}.${row.step}`);
    const issues = budget ? compare(row, percent, budget) : [];
    const status = budget ? issues.join(", ") || "OK" : "none";
    if (issues.length) warnings.push(`${row.step} exceeded its budget or lacked data. Check ${status}.`);
    lines.push(
      "| " +
        [
          row.step,
          row.exit,
          show(row.seconds, 2),
          show(cpu, 2),
          show(cores, 2),
          show(percent, 1),
          show(row.rssMiB),
          show(row.ramMiB),
          show(row.diskMiB),
          status,
        ].join(" | ") +
        " |",
    );
    seconds += row.seconds;
  }
  lines.push(
    "",
    `${show(seconds / 60, 2)} runner minutes for the listed steps only. CPU % uses ${cpus} logical CPUs.`,
    process.platform === "linux"
      ? "CPU includes children the shell waited for. RSS is the largest process peak. RAM uses MemAvailable and cgroup limits."
      : "CPU uses the shell's OS counters. Descendant coverage and RSS units are unverified. RSS is omitted. RAM shows free memory.",
    "RAM and free workspace disk show the lowest runner readings at both ends and every 5 seconds.",
    "",
  );
  return { summary: lines.join("\n"), warnings };
}

export function jobSummary(source: string, details: string, warnings: string[], replayLabel?: string) {
  const { rows, invalid } = readRows(source);
  const failed = rows.find((row) => row.exit !== 0);
  const replay = rows.some((row) => row.step === "replay");
  const parts: string[] = [];
  if (failed) {
    const statuses: Record<number, string> = { 130: "Interrupted", 137: "Killed", 143: "Terminated" };
    const status = statuses[failed.exit];
    parts.push(status ? `${status} (${failed.exit})` : `Exit ${failed.exit}`);
  }
  if (warnings.length || invalid) parts.push("Check resource warnings");
  if (rows.length) {
    const seconds = Math.ceil(rows.reduce((sum, row) => sum + row.seconds, 0));
    parts.push(seconds < 60 ? `${seconds}s` : `${Math.floor(seconds / 60)}m ${seconds % 60}s`);
  }
  const title = replayLabel?.trim();
  if (title || replay) {
    if (!replay) parts.unshift("No replay measurement");
    else if (!failed && !warnings.length && !invalid) return "";
    parts.unshift(title && /^[A-Za-z0-9 ·/,.-]{1,64}$/.test(title) ? title : "Replay");
  } else {
    if (!rows.length) return details;
    parts.unshift(`Resources for ${rows.length}${rows.length === 1 ? " step" : " steps"}`);
  }
  return `\n<details><summary>${parts.join(" · ")}</summary>\n\n${details}\n</details>\n`;
}

function printReport() {
  const env = process.env;
  let source = "";
  try {
    source = readFileSync(logPath(), "utf8");
  } catch {}
  const { summary, warnings } = report(
    source,
    env.GITHUB_JOB || "local",
    env.TALIA_STEP_GROUP || "",
    availableParallelism(),
    env.TALIA_STEP_BUDGETS || "",
  );
  for (const warning of warnings) console.warn(`::warning::${warning}`);
  console.log(summary);
  const display = jobSummary(source, summary, warnings, env.TALIA_REPLAY_LABEL);
  if (display && env.GITHUB_STEP_SUMMARY) {
    try {
      appendFileSync(env.GITHUB_STEP_SUMMARY, display);
    } catch {
      console.warn("Could not write the job summary. See the report in this log.");
    }
  }
}

if (import.meta.main) {
  const args = Bun.argv.slice(2);
  if (args.length === 1 && args[0] === "report") printReport();
  else if (args.length === 2 && phase.test(args[0]) && args[0] !== "report" && args[1]) {
    await measure(args[0], args[1]);
  } else {
    console.error("Use measure.ts STEP SCRIPT or measure.ts report");
    process.exitCode = 2;
  }
}
