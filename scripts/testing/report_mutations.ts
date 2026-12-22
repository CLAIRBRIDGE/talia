#!/usr/bin/env bun
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, constants, tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";
import { cpuSet, withAffinity } from "./selector_runtime.ts";

export type SuiteName = "result_logic" | "stops";

export const SUITES: Record<SuiteName, { models: readonly string[]; equivalent: string }> = {
  result_logic: {
    models: ["result", "parity_summary", "ordered_batch"],
    equivalent: "m15_parity_skips_compare",
  },
  stops: {
    models: ["stops", "report_paths", "late_budget_report"],
    equivalent: "m08_budget_check_292_gone",
  },
};

export const ALL_SUITES: readonly SuiteName[] = ["result_logic", "stops"];

// Complete verdicts from src/trace/report_types.rs. Reject unknown or missing values.
const COMPLETE_ACTUALS = new Set([
  "Holds",
  "InductiveHolds",
  "NotInductive",
  "BoundedHolds",
  "Counterexample",
  "Witness",
  "Unreachable",
  "BoundedUnreachable",
  "Deadlock",
  "NotViolatedInSimulation",
]);
const DEFAULT_ROOT = resolve(import.meta.dir, "../..");
const DEFAULT_TALIA_TIMEOUT_SEC = 110;
const DEFAULT_HARD_TIMEOUT_MS = 120_000;
const DEFAULT_KILL_AFTER_MS = 5_000;

export class UsageError extends Error {
  readonly exitCode = 2;
}

export interface CaseTask {
  suite: SuiteName;
  name: string;
  outDir: string;
  modelPath: string;
}

export interface CaseResult {
  suite: SuiteName;
  name: string;
  code: number;
  signal: string | null;
  timedOut: boolean;
  label: string;
  failed: boolean;
  summaryLine: string;
  errText: string;
}

export interface RunOptions {
  root?: string;
  cwd?: string;
  taliaBin: string;
  suites: readonly SuiteName[];
  outDir?: string;
  cleanupOut?: boolean;
  names?: readonly string[];
  workers?: number;
  jobs?: number;
  gate?: boolean;
  python?: string;
  taliaTimeoutSec?: number;
  timeoutMs?: number;
  killAfterMs?: number;
  env?: Record<string, string | undefined>;
  stdout?: (text: string) => void;
  stderr?: (text: string) => void;
  registerSignals?: boolean;
}

export interface RunResult {
  exitCode: number;
  interruptedSignal: NodeJS.Signals | null;
  outDir: string;
  results: CaseResult[];
  summaries: Record<string, string>;
}

interface ActiveChild {
  pid: number;
  kill: (signal?: NodeJS.Signals | number) => void;
  exited: Promise<number>;
}

export function parseSuiteName(value: string): SuiteName {
  if (value === "result_logic" || value === "stops") return value;
  throw new UsageError(`unknown report suite: ${value}`);
}

export function parsePositiveInt(name: string, raw: string | undefined, fallback: number): number {
  if (raw === undefined || raw === "") return fallback;
  if (!/^[1-9]\d*$/.test(raw)) throw new UsageError(`${name} must be a positive integer, got: ${raw}`);
  const parsed = Number(raw);
  if (!Number.isSafeInteger(parsed) || parsed < 1) {
    throw new UsageError(`${name} must be a positive integer, got: ${raw}`);
  }
  return parsed;
}

export function defaultJobCount(env: Record<string, string | undefined> = process.env): number {
  if (process.platform === "linux") {
    try {
      const allowed = readFileSync("/proc/self/status", "utf8").match(/^Cpus_allowed_list:\s*(.+)$/m)?.[1];
      if (allowed) {
        const cpus = cpuSet(allowed);
        if (env.TALIA_CPUS) {
          const requested = cpuSet(env.TALIA_CPUS);
          const overlap = [...requested].filter((cpu) => cpus.has(cpu)).length;
          if (overlap > 0) return overlap;
        }
        if (cpus.size > 0) return cpus.size;
      }
    } catch {}
  }
  return Math.max(1, availableParallelism());
}

export function signalExitCode(signal: string | number | null): number {
  if (typeof signal === "number" && Number.isInteger(signal) && signal > 0) return 128 + signal;
  if (typeof signal === "string") {
    const signals = constants.signals as Record<string, number | undefined>;
    const number = signals[signal];
    if (typeof number === "number" && number > 0) return 128 + number;
  }
  return 128;
}

export function classifyReportJson(text: string): string {
  let report: unknown;
  try {
    report = JSON.parse(text);
  } catch {
    return "no JSON report";
  }
  if (!report || typeof report !== "object" || Array.isArray(report)) return "no JSON report";
  const record = report as { stopped?: unknown; jobs?: unknown };
  if (record.stopped || !Array.isArray(record.jobs) || record.jobs.length === 0) {
    return "no complete model verdict";
  }
  const failedSet = new Set<string>();
  for (const entry of record.jobs) {
    if (!entry || typeof entry !== "object" || Array.isArray(entry)) return "no complete model verdict";
    const job = entry as {
      matched?: unknown;
      actual?: unknown;
      spec?: unknown;
      property?: unknown;
      scenario?: unknown;
    };
    if (
      typeof job.matched !== "boolean" ||
      typeof job.actual !== "string" ||
      !COMPLETE_ACTUALS.has(job.actual) ||
      typeof job.spec !== "string" ||
      typeof job.property !== "string" ||
      typeof job.scenario !== "string"
    ) {
      return "no complete model verdict";
    }
    if (!job.matched) {
      failedSet.add(`${job.spec}/${job.property}@${job.scenario}`);
    }
  }
  const failed = [...failedSet].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  return failed.length ? failed.join(" ") : "NOT CAUGHT";
}

export function evaluateCaseOutcome(input: {
  suite: SuiteName;
  name: string;
  gate: boolean;
  code: number;
  signal: string | null;
  timedOut: boolean;
  caught: string;
}): { label: string; failed: boolean } {
  const { suite, name, gate, code, signal, timedOut, caught } = input;
  const spec = SUITES[suite];
  let label = caught;
  let failed = timedOut || signal !== null || caught === "no JSON report" || caught === "no complete model verdict";
  if (gate) {
    const isEquivalent = name === spec.equivalent;
    const isBaseline = spec.models.includes(name);
    if (isEquivalent || isBaseline) {
      if (!failed && code === 0 && caught === "NOT CAUGHT") {
        label = isEquivalent ? "equivalent" : "original";
      } else {
        failed = true;
      }
    } else if (code !== 1 || caught === "NOT CAUGHT") {
      failed = true;
    }
  }
  return { label, failed };
}

export async function runBoundedQueue<T, R>(
  items: readonly T[],
  concurrency: number,
  worker: (item: T, index: number) => Promise<R>,
  shouldStop?: () => boolean,
): Promise<(R | undefined)[]> {
  if (!Number.isInteger(concurrency) || concurrency < 1) {
    throw new UsageError(`concurrency must be a positive integer, got: ${concurrency}`);
  }
  const results = new Array<R | undefined>(items.length);
  if (items.length === 0) return results;
  let next = 0;
  const slots = Math.min(concurrency, items.length);
  let failure: { error: unknown } | undefined;
  await Promise.all(
    Array.from({ length: slots }, async () => {
      try {
        while (next < items.length && !failure && !shouldStop?.()) {
          const index = next++;
          results[index] = await worker(items[index], index);
        }
      } catch (error) {
        failure ??= { error };
      }
    }),
  );
  // Active workers must finish before the caller removes their output directory.
  if (failure) throw failure.error;
  return results;
}

function killGroup(child: ActiveChild, signal: NodeJS.Signals) {
  try {
    if (process.platform === "win32") child.kill(signal);
    else process.kill(-child.pid, signal);
  } catch {
    try {
      child.kill(signal);
    } catch {}
  }
}

function validateCaseName(name: string) {
  if (!name || name === "." || name === ".." || name.includes("/") || name.includes("\\")) {
    throw new UsageError(`invalid mutation case name: ${name}`);
  }
}

function prepareSuite(
  root: string,
  suite: SuiteName,
  suiteOut: string,
  python: string,
  gate: boolean,
  explicitNames: readonly string[] | undefined,
  env: Record<string, string | undefined>,
): CaseTask[] {
  const srcDir = join(suiteOut, "src");
  mkdirSync(srcDir, { recursive: true });
  const generator = join(root, "tests", "self", suite, "mutations.py");
  const gen = Bun.spawnSync([python, "-B", generator, srcDir], {
    cwd: root,
    env,
    stdout: "pipe",
    stderr: "pipe",
  });
  if (gen.exitCode !== 0) {
    const err = gen.stderr.toString().trim() || `mutations.py exited with ${gen.exitCode}`;
    throw new Error(`${suite}: failed to generate mutations: ${err}`);
  }
  const generatedText = gen.stdout.toString();
  writeFileSync(join(suiteOut, "generated.txt"), generatedText);
  const generated = generatedText
    .split(/\r?\n/)
    .map((line) => line.trim())
    .filter(Boolean);

  const selected = explicitNames && explicitNames.length > 0 ? [...explicitNames] : generated;
  for (const name of selected) validateCaseName(name);

  let ordered = selected;
  if (gate) {
    const spec = SUITES[suite];
    if (!generated.includes(spec.equivalent)) {
      throw new Error(`${suite}: equivalent mutant ${spec.equivalent} missing from generated.txt`);
    }
    for (const model of spec.models) {
      copyFileSync(join(root, "tests", "self", suite, `${model}.tal`), join(srcDir, `${model}.tal`));
    }
    ordered = [...spec.models, ...selected];
  }

  if (new Set(ordered).size !== ordered.length) throw new UsageError(`${suite}: duplicate mutation case`);
  return ordered.map((name) => ({
    suite,
    name,
    outDir: suiteOut,
    modelPath: join(srcDir, `${name}.tal`),
  }));
}

async function executeCase(
  task: CaseTask,
  config: {
    root: string;
    taliaBin: string;
    workers: number;
    gate: boolean;
    taliaTimeoutSec: number;
    timeoutMs: number;
    killAfterMs: number;
    env: Record<string, string | undefined>;
    active: Set<ActiveChild>;
    isInterrupted: () => boolean;
  },
): Promise<CaseResult> {
  const { suite, name, outDir, modelPath } = task;
  const command = withAffinity([
    config.taliaBin,
    "check",
    modelPath,
    "--engine",
    "native",
    "--workers",
    String(config.workers),
    "--timeout",
    String(config.taliaTimeoutSec),
    "--json",
    "--profile",
    join(outDir, `${name}.profile`),
    "--engine-log",
    join(outDir, `${name}.log`),
    "--engine-log-counters",
  ]);
  const started = performance.now();
  const child = Bun.spawn(command, {
    cwd: config.root,
    env: config.env,
    stdin: "ignore",
    stdout: "pipe",
    stderr: "pipe",
    detached: process.platform !== "win32",
  });
  config.active.add(child);
  if (config.isInterrupted()) killGroup(child, "SIGTERM");

  let timedOut = false;
  let killedAfterTimeout = false;
  let killTimer: ReturnType<typeof setTimeout> | undefined;
  const timeoutTimer = setTimeout(() => {
    timedOut = true;
    killGroup(child, "SIGTERM");
    killTimer = setTimeout(() => {
      killedAfterTimeout = true;
      killGroup(child, "SIGKILL");
    }, config.killAfterMs);
  }, config.timeoutMs);

  let exited: number;
  let jsonText: string;
  let errText: string;
  try {
    [exited, jsonText, errText] = await Promise.all([
      child.exited,
      new Response(child.stdout).text(),
      new Response(child.stderr).text(),
    ]);
  } finally {
    clearTimeout(timeoutTimer);
    if (killTimer) clearTimeout(killTimer);
    config.active.delete(child);
  }

  const elapsedSec = (performance.now() - started) / 1000;
  const usage = child.resourceUsage();
  const userSec = usage ? Number(usage.cpuTime.user) / 1e6 : 0;
  const sysSec = usage ? Number(usage.cpuTime.system) / 1e6 : 0;

  const signal = child.signalCode ? String(child.signalCode) : null;
  let code: number;
  if (timedOut) {
    code = killedAfterTimeout ? 137 : 124;
  } else if (signal !== null) {
    code = exited > 0 ? exited : signalExitCode(signal);
  } else {
    code = exited;
  }

  if (timedOut && !errText.trim()) {
    errText = `${name}: timed out after ${(config.timeoutMs / 1000).toFixed(1)}s (exit ${code})\n`;
  } else if (signal !== null && !timedOut && !errText.trim()) {
    errText = `${name}: terminated by signal ${signal} (exit ${code})\n`;
  }

  writeFileSync(join(outDir, `${name}.json`), jsonText);
  writeFileSync(join(outDir, `${name}.err`), errText);
  writeFileSync(
    join(outDir, `${name}.time`),
    `real ${elapsedSec.toFixed(3)}s\nuser ${userSec.toFixed(3)}s\nsys ${sysSec.toFixed(3)}s\n`,
  );

  const caught = classifyReportJson(jsonText);
  const { label, failed } = evaluateCaseOutcome({ suite, name, gate: config.gate, code, signal, timedOut, caught });
  const summaryLine = `${name} exit=${code} ${label}`;
  writeFileSync(join(outDir, `${name}.summary`), `${summaryLine}\n`);

  return { suite, name, code, signal, timedOut, label, failed, summaryLine, errText };
}

export async function runReportSuites(options: RunOptions): Promise<RunResult> {
  const root = resolve(options.root ?? DEFAULT_ROOT);
  const cwd = resolve(options.cwd ?? process.cwd());
  const suites = options.suites;
  if (suites.length === 0) throw new UsageError("at least one suite is required");
  if (suites.length > 1 && options.names && options.names.length > 0) {
    throw new UsageError("explicit mutation names can only be passed for a single suite");
  }

  const workers = options.workers ?? 1;
  const jobs = options.jobs ?? 1;
  if (!Number.isInteger(workers) || workers < 1) throw new UsageError(`invalid workers: ${workers}`);
  if (!Number.isInteger(jobs) || jobs < 1) throw new UsageError(`invalid jobs: ${jobs}`);

  const gate = options.gate ?? false;
  const python = options.python ?? "python3";
  const taliaTimeoutSec = options.taliaTimeoutSec ?? DEFAULT_TALIA_TIMEOUT_SEC;
  const timeoutMs = options.timeoutMs ?? DEFAULT_HARD_TIMEOUT_MS;
  const killAfterMs = options.killAfterMs ?? DEFAULT_KILL_AFTER_MS;
  const env = options.env ?? process.env;
  const stdout = options.stdout ?? ((text: string) => process.stdout.write(text));
  const stderr = options.stderr ?? ((text: string) => process.stderr.write(text));

  const taliaBin = options.taliaBin.includes("/") ? resolve(cwd, options.taliaBin) : options.taliaBin;
  const ownsOut = options.cleanupOut ?? !options.outDir;
  const outRoot = options.outDir ? resolve(cwd, options.outDir) : mkdtempSync(join(tmpdir(), "talia-reports-"));
  const active = new Set<ActiveChild>();

  let interruptedSignal: NodeJS.Signals | null = null;
  let forceKillTimer: ReturnType<typeof setTimeout> | undefined;
  const onSignal = (sig: NodeJS.Signals) => {
    const first = interruptedSignal === null;
    interruptedSignal = sig;
    for (const child of active) killGroup(child, first ? "SIGTERM" : "SIGKILL");
    if (first && !forceKillTimer) {
      forceKillTimer = setTimeout(() => {
        for (const child of active) killGroup(child, "SIGKILL");
      }, killAfterMs);
    }
  };
  const onSigint = () => onSignal("SIGINT");
  const onSigterm = () => onSignal("SIGTERM");

  if (options.registerSignals) {
    process.on("SIGINT", onSigint);
    process.on("SIGTERM", onSigterm);
  }

  try {
    mkdirSync(outRoot, { recursive: true });
    const suiteDirs = new Map<SuiteName, string>();
    const tasks: CaseTask[] = [];
    for (const suite of suites) {
      const suiteOut = suites.length === 1 ? outRoot : join(outRoot, suite);
      suiteDirs.set(suite, suiteOut);
      tasks.push(...prepareSuite(root, suite, suiteOut, python, gate, options.names, env));
    }

    const rawResults = await runBoundedQueue(
      tasks,
      jobs,
      (task) =>
        executeCase(task, {
          root,
          taliaBin,
          workers,
          gate,
          taliaTimeoutSec,
          timeoutMs,
          killAfterMs,
          env,
          active,
          isInterrupted: () => interruptedSignal !== null,
        }),
      () => interruptedSignal !== null,
    );

    if (active.size > 0) {
      await Promise.allSettled([...active].map((child) => child.exited));
    }

    const results = rawResults.filter((item): item is CaseResult => item !== undefined);
    const summaries: Record<string, string> = {};

    if (interruptedSignal !== null) {
      return {
        exitCode: signalExitCode(interruptedSignal),
        interruptedSignal,
        outDir: outRoot,
        results,
        summaries,
      };
    }

    let anyFailed = false;
    for (const result of results) {
      if (result.failed) {
        anyFailed = true;
        stderr(`${result.summaryLine}\n${result.errText}`);
      }
    }

    for (const suite of suites) {
      const suiteOut = suiteDirs.get(suite);
      if (!suiteOut) continue;
      const lines = results.filter((item) => item.suite === suite).map((item) => item.summaryLine);
      const text = lines.length ? `${lines.join("\n")}\n` : "";
      summaries[suite] = text;
      writeFileSync(join(suiteOut, "summary.txt"), text);
      if (!anyFailed) stdout(text);
    }

    return {
      exitCode: anyFailed ? 1 : 0,
      interruptedSignal: null,
      outDir: outRoot,
      results,
      summaries,
    };
  } finally {
    if (forceKillTimer) clearTimeout(forceKillTimer);
    if (options.registerSignals) {
      process.off("SIGINT", onSigint);
      process.off("SIGTERM", onSigterm);
    }
    for (const child of active) killGroup(child, "SIGKILL");
    if (active.size > 0) {
      await Promise.allSettled([...active].map((child) => child.exited));
    }
    if (ownsOut && existsSync(outRoot)) {
      rmSync(outRoot, { recursive: true, force: true });
    }
  }
}

export function parseCli(
  argv: readonly string[],
  env: Record<string, string | undefined> = process.env,
  cwd = process.cwd(),
): RunOptions {
  let allSuites = false;
  let rootFlag: string | undefined;
  let suiteFlag: string | undefined;
  let outFlag: string | undefined;
  let taliaFlag: string | undefined;
  let workersFlag: string | undefined;
  let jobsFlag: string | undefined;
  let gateFlag: boolean | undefined;
  const names: string[] = [];

  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--") {
      names.push(...argv.slice(i + 1));
      break;
    }
    if (arg === "--all-suites") {
      allSuites = true;
    } else if (arg === "--gate") {
      gateFlag = true;
    } else if (arg === "--no-gate") {
      gateFlag = false;
    } else if (arg === "--root" && i + 1 < argv.length) {
      rootFlag = argv[++i];
    } else if (arg === "--suite" && i + 1 < argv.length) {
      suiteFlag = argv[++i];
    } else if (arg === "--out" && i + 1 < argv.length) {
      outFlag = argv[++i];
    } else if (arg === "--talia" && i + 1 < argv.length) {
      taliaFlag = argv[++i];
    } else if (arg === "--workers" && i + 1 < argv.length) {
      workersFlag = argv[++i];
    } else if (arg === "--jobs" && i + 1 < argv.length) {
      jobsFlag = argv[++i];
    } else if (arg.startsWith("-")) {
      throw new UsageError(`unknown option: ${arg}`);
    } else {
      names.push(arg);
    }
  }

  const suites: readonly SuiteName[] = allSuites
    ? ALL_SUITES
    : [parseSuiteName(suiteFlag ?? env.STOPS_SUITE ?? "stops")];
  const gate = gateFlag ?? (allSuites ? true : env.STOPS_GATE === "1");
  const outDir = outFlag ?? (env.STOPS_OUT ? env.STOPS_OUT : allSuites ? undefined : join(cwd, "out", "mutations"));
  const cleanupOut = allSuites && !outFlag && !env.STOPS_OUT;
  const taliaBin = taliaFlag ?? (env.STOPS_TALIA || join(cwd, "target", "release", "talia"));
  const defaultJobs = allSuites ? defaultJobCount(env) : 1;
  const workers = parsePositiveInt("STOPS_WORKERS", workersFlag ?? env.STOPS_WORKERS, 1);
  const jobs = parsePositiveInt("STOPS_JOBS", jobsFlag ?? env.STOPS_JOBS, defaultJobs);

  return {
    root: rootFlag ? resolve(cwd, rootFlag) : DEFAULT_ROOT,
    cwd,
    taliaBin,
    suites,
    outDir,
    cleanupOut,
    names,
    workers,
    jobs,
    gate,
    env,
    registerSignals: true,
  };
}

async function main(argv: readonly string[]): Promise<number> {
  try {
    const options = parseCli(argv);
    const result = await runReportSuites(options);
    return result.exitCode;
  } catch (error) {
    const text = error instanceof Error ? error.message : String(error);
    process.stderr.write(`${basename(import.meta.file)}: ${text}\n`);
    return error instanceof UsageError ? error.exitCode : 1;
  }
}

if (import.meta.main) {
  process.exitCode = await main(Bun.argv.slice(2));
}
