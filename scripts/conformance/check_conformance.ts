#!/usr/bin/env bun
/** Run a conformance profile with DAG-parallel stages, retained logs, and immediate failure output. */

import { createHash } from "node:crypto";
import { cpSync, existsSync, mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { availableParallelism } from "node:os";
import { basename, dirname, join, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

export const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "../..");

export type Profile = "fast" | "expanded" | "release" | "release-supplement";
export type Stage = readonly [name: string, command: string[]];

type StepResult = {
  name: string;
  command: string[];
  returncode: number | null;
  reason: string | null;
  seconds: number;
  log: string;
};

const SOURCE_DIRS = [
  "src",
  "grammar",
  "scripts",
  "tests",
  "proofs",
  "examples",
  "experiments/emitter/src",
  "experiments/emitter/fixtures",
] as const;

const SOURCE_SUFFIXES = new Set([
  ".rs",
  ".isle",
  ".pest",
  ".py",
  ".ts",
  ".json",
  ".tal",
  ".tla",
  ".cfg",
  ".lean",
  ".toml",
]);

const EXPLICIT_SOURCE_FILES = [
  "scripts/bun.lock",
  "justfile",
  ".gitattributes",
  ".config/nextest.toml",
  "Cargo.toml",
  "Cargo.lock",
  "build.rs",
  "tests/compiler/contract-compile-cases.txt",
  "examples/public/upstream/LICENSE.md",
  "experiments/emitter/Cargo.toml",
  "experiments/emitter/Cargo.lock",
  "experiments/emitter/build.rs",
  "experiments/emitter/scalar.isle",
  "src/certification/scalar.isle",
  "experiments/emitter/rules.isle",
] as const;

const DATA_DEPS: Readonly<Record<string, readonly string[]>> = {
  syntax: ["corpus"],
  "observed-proof": ["semantics"],
  "scalar-certification": ["pilot-tests"],
  "scalar-graphs": ["scalar-certification"],
  binary: ["build"],
};

export const SUPPLEMENT_SLICES: Readonly<Record<string, readonly string[]>> = {
  "native-differential": ["native-differential"],
  "symbolic-differential": ["symbolic-differential"],
  faults: ["backend-faults"],
  emitter: ["pilot-tests", "scalar-certification", "scalar-graphs", "abstract-proof"],
  core: [
    "ci-scripts",
    "tooling",
    "public-sources",
    "corpus",
    "syntax",
    "contracts",
    "simple",
    "jugs",
    "handshake",
    "semantics",
    "choices",
    "fragments",
    "backend-parity",
    "observed-proof",
    "build",
    "binary",
  ],
};

const PRIORITY: Readonly<Record<string, number>> = {
  "backend-faults": 100,
  "symbolic-differential": 95,
  "scalar-certification": 90,
  "native-differential": 85,
  semantics: 80,
  contracts: 75,
  choices: 70,
  "pilot-tests": 65,
  syntax: 60,
  "backend-parity": 55,
  simple: 50,
  "ci-scripts": 45,
  handshake: 40,
  jugs: 35,
  corpus: 30,
};

const STAGE_TIMEOUT_MS = 2400 * 1000;
const FAILURE_TAIL_LINES = 120;

export function pythonDefault(): string {
  return process.env.PYTHON || Bun.which("python3") || "python3";
}

export function javaDefault(): string {
  if (process.env.TALIA_JAVA) return process.env.TALIA_JAVA;
  const homebrew = "/opt/homebrew/opt/openjdk/bin/java";
  if (existsSync(homebrew)) return homebrew;
  return Bun.which("java") || "java";
}

export function jarDefault(root = ROOT): string {
  return process.env.TALIA_TLC_JAR || join(root, ".tools/tla2tools-1.7.4.jar");
}

export function leanDefault(root = ROOT): string {
  const bundle = process.platform === "linux" ? "lean-4.24.0-linux" : "lean-4.24.0-darwin_aarch64";
  const local = join(root, ".tools", bundle, "bin", "lean");
  if (process.env.TALIA_LEAN) return process.env.TALIA_LEAN;
  try {
    if (statSync(local).isFile()) return local;
  } catch {
    // Fall back to PATH lookup.
  }
  return Bun.which("lean") || "lean";
}

export function hostInfo(platform = process.platform, arch = process.arch): { system: string; machine: string } {
  const system = platform === "linux" ? "Linux" : platform === "darwin" ? "Darwin" : platform;
  const machine = arch === "x64" ? "x86_64" : arch === "arm64" ? (platform === "darwin" ? "arm64" : "aarch64") : arch;
  return { system, machine };
}

function walkFiles(dir: string, acc: string[]) {
  if (!existsSync(dir)) return;
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.name === ".lake" || entry.name === "node_modules") continue;
    const full = join(dir, entry.name);
    if (entry.isDirectory()) {
      walkFiles(full, acc);
    } else if (entry.isFile()) {
      const dot = entry.name.lastIndexOf(".");
      if (dot >= 0 && SOURCE_SUFFIXES.has(entry.name.slice(dot))) acc.push(full);
    }
  }
}

export function sourceHashes(root = ROOT): Record<string, string> {
  const found = new Set<string>();
  const collected: string[] = [];
  for (const dir of SOURCE_DIRS) walkFiles(join(root, dir), collected);
  for (const file of collected) found.add(file);

  const emitterDir = join(root, "experiments/emitter");
  if (existsSync(emitterDir)) {
    for (const entry of readdirSync(emitterDir, { withFileTypes: true })) {
      if (entry.isFile() && entry.name.endsWith(".py")) found.add(join(emitterDir, entry.name));
    }
  }
  for (const name of EXPLICIT_SOURCE_FILES) {
    const full = join(root, name);
    if (existsSync(full)) found.add(full);
  }

  const pairs = [...found]
    .map((full) => [relative(root, full).split(sep).join("/"), full] as const)
    .sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));

  const hashes: Record<string, string> = {};
  for (const [rel, full] of pairs) {
    hashes[rel] = createHash("sha256").update(readFileSync(full)).digest("hex");
  }
  return hashes;
}

export function steps(
  profile: Profile,
  out: string,
  java: string,
  lean: string,
  jar = jarDefault(),
  python = pythonDefault(),
  noBuild = false,
): Stage[] {
  const script = (name: string, ...args: string[]) => [python, "-B", name, ...args];
  const noBuildArgs = noBuild ? ["--no-build"] : [];

  const fast: Stage[] = [
    ["ci-scripts", ["bun", "scripts/ci/test_scripts.ts"]],
    ["rust", ["cargo", "nextest", "run", "--release", "--locked", "--offline", "--profile", "full"]],
    ["tooling", [python, "-B", "-m", "unittest", "discover", "-s", "tests/python"]],
    ["public-sources", script("scripts/conformance/verify_public_sources.py", "--out", join(out, "provenance.json"))],
    ["corpus", script("scripts/conformance/validate_compiler_corpus.py", "--out", join(out, "corpus"))],
  ];
  if (profile === "fast") return fast;

  const expanded: Stage[] = [
    [
      "syntax",
      script(
        "scripts/conformance/validate_emitted_syntax.py",
        join(out, "corpus/corpus.json"),
        "--java",
        java,
        "--jar",
        jar,
        "--out",
        join(out, "syntax"),
      ),
    ],
    ...(
      [
        ["contracts", "scripts/conformance/validate_contracts.py"],
        ["simple", "scripts/conformance/validate_simple.py"],
        ["jugs", "scripts/conformance/validate_jugs.py"],
        ["handshake", "scripts/conformance/validate_handshake.py"],
        ["semantics", "scripts/conformance/validate_semantics.py"],
        ["choices", "scripts/conformance/validate_choices.py"],
        ["fragments", "scripts/conformance/validate_fragments.py"],
      ] as const
    ).map(([name, runner]): Stage => [name, script(runner, "--java", java, "--jar", jar, "--out", join(out, name))]),
    // Native is the default engine; it must agree with TLC wherever TLC runs.
    [
      "native-differential",
      script(
        "scripts/conformance/validate_native_differential.py",
        ...noBuildArgs,
        "--out",
        join(out, "native-differential"),
      ),
    ],
    [
      "symbolic-differential",
      script(
        "scripts/conformance/validate_symbolic_differential.py",
        ...noBuildArgs,
        "--simple-timeout",
        "1500",
        "--out",
        join(out, "symbolic-differential"),
      ),
    ],
  ];
  if (profile === "expanded") return [...fast, ...expanded];

  const release: Stage[] = [
    [
      "backend-parity",
      script(
        "scripts/conformance/validate_backend_parity.py",
        "--java",
        java,
        "--jar",
        jar,
        "--out",
        join(out, "backend-parity"),
      ),
    ],
    [
      "backend-faults",
      script(
        "scripts/conformance/validate_backend_faults.py",
        "--java",
        java,
        "--jar",
        jar,
        "--out",
        join(out, "backend-faults"),
      ),
    ],
    ["pilot-tests", ["cargo", "test", "--manifest-path", "experiments/emitter/Cargo.toml", "--locked", "--offline"]],
    [
      "scalar-certification",
      script("experiments/emitter/certify.py", "--lean", lean, "--out", join(out, "scalar-certification")),
    ],
    [
      "scalar-graphs",
      script(
        "experiments/emitter/check_pilot_graphs.py",
        join(out, "scalar-certification"),
        "--java",
        java,
        "--jar",
        jar,
        "--out",
        join(out, "scalar-graphs"),
      ),
    ],
    ["abstract-proof", script("scripts/lean/check_lean.py", "--lean", lean, "--out", join(out, "abstract-proof"))],
    [
      "observed-proof",
      script(
        "scripts/lean/check_lean_conformance.py",
        join(out, "semantics"),
        "--lean",
        lean,
        "--out",
        join(out, "observed-proof"),
      ),
    ],
    ["build", script("scripts/build/build_compiler.py", ...noBuildArgs)],
    ["binary", script("scripts/conformance/validate_binary.py", "--out", join(out, "binary"))],
  ];

  const stages = [...fast, ...expanded, ...release];
  return profile === "release-supplement" ? stages.filter(([name]) => name !== "rust") : stages;
}

export function stageDependencies(stageNames: readonly string[]): Map<string, Set<string>> {
  const present = new Set(stageNames);
  const deps = new Map<string, Set<string>>();
  const hasRust = present.has("rust");
  const hasBuild = present.has("build");

  for (const name of stageNames) {
    const req = new Set<string>();
    if (hasRust && name !== "rust") req.add("rust");
    // Run `build` before parallel stages so `target/release/talia` is ready with no Cargo lock contention.
    if (hasBuild && name !== "build" && name !== "rust") req.add("build");
    for (const dep of DATA_DEPS[name] ?? []) {
      if (present.has(dep)) req.add(dep);
    }
    deps.set(name, req);
  }
  return deps;
}

export function formatFailureTail(name: string, logPath: string, maxLines = FAILURE_TAIL_LINES): string {
  let content = "";
  try {
    content = readFileSync(logPath, "utf8");
  } catch {
    return `--- ${name} log unavailable (${logPath}) ---`;
  }
  const lines = content.replace(/\r\n/g, "\n").trimEnd().split("\n");
  const shown = lines.length > maxLines ? lines.slice(-maxLines) : lines;
  const header =
    lines.length > maxLines
      ? `--- ${name} failure log (last ${maxLines} of ${lines.length} lines: ${logPath}) ---`
      : `--- ${name} failure log (${logPath}) ---`;
  return `${header}\n${shown.join("\n")}\n--- end ${name} failure log ---`;
}

export type StageRunner = (
  name: string,
  command: string[],
  logPath: string,
  env: Record<string, string | undefined>,
) => Promise<{ returncode: number | null; reason: string | null; seconds: number }>;

async function defaultStageRunner(
  name: string,
  command: string[],
  logPath: string,
  env: Record<string, string | undefined>,
): Promise<{ returncode: number | null; reason: string | null; seconds: number }> {
  const started = performance.now();
  const proc = Bun.spawn(command, {
    cwd: ROOT,
    env,
    stdout: Bun.file(logPath),
    stderr: "pipe",
  });

  // Merge stderr into the same log file while keeping stdout streaming directly to disk.
  const stderrChunks: Uint8Array[] = [];
  const readStderr = (async () => {
    if (!proc.stderr) return;
    for await (const chunk of proc.stderr) stderrChunks.push(chunk);
  })();

  let timedOut = false;
  const timer = setTimeout(() => {
    timedOut = true;
    try {
      proc.kill("SIGTERM");
    } catch {
      // Process may have already exited.
    }
    setTimeout(() => {
      try {
        proc.kill("SIGKILL");
      } catch {
        // Ignore if already dead.
      }
    }, 5000).unref();
  }, STAGE_TIMEOUT_MS);

  try {
    const code = await proc.exited;
    clearTimeout(timer);
    await readStderr;
    if (stderrChunks.length > 0) {
      const existing = existsSync(logPath) ? readFileSync(logPath) : Buffer.alloc(0);
      writeFileSync(logPath, Buffer.concat([existing, ...stderrChunks]));
    }
    const seconds = Number(((performance.now() - started) / 1000).toFixed(3));
    if (timedOut) {
      return {
        returncode: null,
        reason: `Command '${command.join(" ")}' timed out after ${STAGE_TIMEOUT_MS / 1000}s`,
        seconds,
      };
    }
    return { returncode: code, reason: null, seconds };
  } catch (error) {
    clearTimeout(timer);
    const seconds = Number(((performance.now() - started) / 1000).toFixed(3));
    return { returncode: null, reason: `${name}: ${error instanceof Error ? error.message : String(error)}`, seconds };
  }
}

export async function runStages(options: {
  profile: Profile;
  selected: Stage[];
  out: string;
  java: string;
  jar: string;
  jobs: number;
  runner?: StageRunner;
  hashSource?: () => Record<string, string>;
  host?: { system: string; machine: string };
  logOut?: (line: string) => void;
  logErr?: (line: string) => void;
}): Promise<{ passed: boolean; reportPath: string }> {
  const {
    profile,
    selected,
    out,
    java,
    jar,
    jobs,
    runner = defaultStageRunner,
    hashSource = () => sourceHashes(ROOT),
    host = hostInfo(),
    logOut = (line) => console.log(line),
    logErr = (line) => console.error(line),
  } = options;

  mkdirSync(dirname(out), { recursive: true });
  mkdirSync(out, { recursive: false });
  const startedAll = performance.now();
  const initialHashes = hashSource();
  const canonicalOrder = selected.map(([name]) => name);
  const commandByName = new Map(selected);
  const deps = stageDependencies(canonicalOrder);
  const results = new Map<string, StepResult>();
  const running = new Set<string>();
  const pending = new Set<string>(canonicalOrder);
  let failed = false;

  const scope =
    profile === "release-supplement"
      ? "Supplement only. Full Rust Nextest results required separately."
      : "Conformance on this host only.";

  const reportPath = join(out, "profile.json");
  const writeReport = (finalize: boolean) => {
    const orderedSteps = canonicalOrder.flatMap((name) => {
      const r = results.get(name);
      return r ? [r] : [];
    });
    const unrun = canonicalOrder.filter((name) => !results.has(name));
    let inputsUnchanged: boolean | null = null;
    let passed = unrun.length === 0 && orderedSteps.every((step) => step.returncode === 0);
    if (finalize && unrun.length === 0) {
      const finalHashes = hashSource();
      inputsUnchanged = JSON.stringify(initialHashes) === JSON.stringify(finalHashes);
      passed = passed && inputsUnchanged;
    }
    const report = {
      format: 1,
      profile,
      started_at: startedAt,
      host,
      scope,
      input_sha256: initialHashes,
      inputs_unchanged: inputsUnchanged,
      passed,
      steps: orderedSteps,
      unrun,
    };
    writeFileSync(reportPath, `${JSON.stringify(report, null, 2)}\n`, "utf8");
    return passed;
  };

  const startedAt = new Date().toISOString();
  writeReport(false);
  logOut(`[conformance] profile=${profile} stages=${selected.length} jobs=${jobs}`);

  const baseEnv: Record<string, string | undefined> = { ...process.env, TALIA_TLC_JAR: jar };
  const javaParent = dirname(java);
  if (javaParent && javaParent !== ".") {
    baseEnv.PATH = `${javaParent}${process.platform === "win32" ? ";" : ":"}${baseEnv.PATH ?? ""}`;
  }

  const pickReady = (): string | undefined => {
    const ready: string[] = [];
    for (const name of pending) {
      const req = deps.get(name) ?? new Set<string>();
      let satisfied = true;
      for (const dep of req) {
        if (results.get(dep)?.returncode !== 0) {
          satisfied = false;
          break;
        }
      }
      if (satisfied) ready.push(name);
    }
    ready.sort((a, b) => (PRIORITY[b] ?? 0) - (PRIORITY[a] ?? 0));
    return ready[0];
  };

  await new Promise<void>((resolveAll) => {
    const launch = () => {
      while (!failed && running.size < jobs) {
        const next = pickReady();
        if (!next) break;
        // `rust` runs alone so Cargo/Nextest owns the machine cleanly.
        if (next === "rust" && running.size > 0) break;
        if (running.has("rust")) break;

        pending.delete(next);
        running.add(next);
        const command = commandByName.get(next);
        if (!command) continue;
        const logPath = join(out, `${next}.log`);
        const env = next === "rust" ? { RUST_MIN_STACK: "16777216", ...baseEnv } : baseEnv;
        logOut(`  start  ${next}`);

        runner(next, command, logPath, env).then(({ returncode, reason, seconds }) => {
          running.delete(next);
          results.set(next, { name: next, command, returncode, reason, seconds, log: logPath });
          if (returncode === 0) {
            logOut(`  PASS   ${next.padEnd(24)} ${seconds.toFixed(1).padStart(6)}s`);
          } else {
            failed = true;
            const detail = reason ? reason : `exit ${returncode}`;
            logOut(`  FAIL   ${next.padEnd(24)} ${seconds.toFixed(1).padStart(6)}s (${detail})`);
            logErr(formatFailureTail(next, logPath));
          }
          writeReport(false);

          if ((failed && running.size === 0) || (pending.size === 0 && running.size === 0)) {
            resolveAll();
            return;
          }
          launch();
        });
      }

      if ((failed && running.size === 0) || (pending.size === 0 && running.size === 0)) {
        resolveAll();
      }
    };
    launch();
  });

  const passed = writeReport(true);
  const wallSec = (performance.now() - startedAll) / 1000;
  const sumSec = [...results.values()].reduce((acc, s) => acc + s.seconds, 0);
  const status = passed ? "PASS" : "FAIL";
  logOut(
    `[conformance] ${status} ${results.size}/${selected.length} stages in ${wallSec.toFixed(1)}s (sum ${sumSec.toFixed(1)}s)`,
  );
  return { passed, reportPath };
}

export function selectSlice(selected: Stage[], sliceName: string): Stage[] {
  const names = SUPPLEMENT_SLICES[sliceName];
  if (!names) {
    throw Error(`Unknown --slice '${sliceName}' (expected one of: ${Object.keys(SUPPLEMENT_SLICES).join(", ")})`);
  }
  const wanted = new Set(names);
  const filtered = selected.filter(([name]) => wanted.has(name));
  if (filtered.length !== wanted.size) {
    const found = new Set(filtered.map(([name]) => name));
    const missing = names.filter((n) => !found.has(n));
    throw Error(`Slice '${sliceName}' stages missing from profile: ${missing.join(", ")}`);
  }
  return filtered;
}

type ProfileReport = {
  format: number;
  profile: string;
  started_at: string;
  host: { system: string; machine: string };
  scope: string;
  input_sha256: Record<string, string>;
  inputs_unchanged: boolean | null;
  passed: boolean;
  steps: StepResult[];
  unrun: string[];
};

export function latestSliceDirs(sliceDirs: readonly string[]): string[] {
  const bySlice = new Map<string, { attempt: number; dir: string }>();
  const plain: string[] = [];
  for (const dir of sliceDirs) {
    const match = basename(dir).match(/^(.+)-([1-9]\d*)$/);
    if (!match) {
      plain.push(dir);
      continue;
    }
    const [, prefix, attemptText] = match;
    const attempt = Number(attemptText);
    const current = bySlice.get(prefix);
    if (!current || attempt > current.attempt) {
      bySlice.set(prefix, { attempt, dir });
    }
  }
  return [...plain, ...[...bySlice.values()].map((entry) => entry.dir)].sort();
}

export function mergeSlices(options: {
  profile: Profile;
  sliceDirs: string[];
  out: string;
  expectedStageNames: readonly string[];
}): string {
  const { profile, out, expectedStageNames } = options;
  const sliceDirs = latestSliceDirs(options.sliceDirs);
  if (!sliceDirs.length) throw Error("No slice directories found to merge");

  mkdirSync(dirname(out), { recursive: true });
  mkdirSync(out, { recursive: false });

  let refHost: { system: string; machine: string } | undefined;
  let refHashes: Record<string, string> | undefined;
  let earliestStartedAt: string | undefined;
  const stepByName = new Map<string, StepResult>();

  for (const dir of sliceDirs) {
    const file = join(dir, "profile.json");
    if (!existsSync(file)) throw Error(`Missing slice report: ${file}`);
    const data = JSON.parse(readFileSync(file, "utf8")) as ProfileReport;
    if (data.format !== 1 || data.profile !== profile) {
      throw Error(`Slice ${file} has incompatible format/profile (${data.format}/${data.profile})`);
    }
    if (data.passed !== true || data.inputs_unchanged !== true || !Array.isArray(data.unrun) || data.unrun.length > 0) {
      throw Error(`Slice ${file} did not pass cleanly with unchanged inputs`);
    }
    if (!refHost) {
      refHost = data.host;
      refHashes = data.input_sha256;
    } else {
      if (JSON.stringify(data.host) !== JSON.stringify(refHost)) {
        throw Error(`Slice ${file} host mismatch: ${JSON.stringify(data.host)} != ${JSON.stringify(refHost)}`);
      }
      if (JSON.stringify(data.input_sha256) !== JSON.stringify(refHashes)) {
        throw Error(`Slice ${file} source input hashes differ from earlier slice`);
      }
    }
    if (!earliestStartedAt || data.started_at < earliestStartedAt) earliestStartedAt = data.started_at;

    for (const step of data.steps) {
      if (step.returncode !== 0) throw Error(`Slice ${file} stage '${step.name}' failed (${step.returncode})`);
      if (stepByName.has(step.name)) throw Error(`Duplicate stage '${step.name}' across merged slices`);
      stepByName.set(step.name, { ...step, log: join(out, `${step.name}.log`) });
    }

    for (const entry of readdirSync(dir, { withFileTypes: true })) {
      if (entry.name === "profile.json") continue;
      const src = join(dir, entry.name);
      const dst = join(out, entry.name);
      if (existsSync(dst)) throw Error(`Duplicate artifact entry '${entry.name}' across merged slices`);
      cpSync(src, dst, { recursive: true });
    }
  }

  const missing = expectedStageNames.filter((name) => !stepByName.has(name));
  const extra = [...stepByName.keys()].filter((name) => !expectedStageNames.includes(name));
  if (missing.length || extra.length) {
    throw Error(`Merged stages mismatch (missing: [${missing.join(", ")}], extra: [${extra.join(", ")}])`);
  }

  const orderedSteps = expectedStageNames.map((name) => {
    const step = stepByName.get(name);
    if (!step) throw Error(`Missing stage ${name}`);
    return step;
  });

  const report: ProfileReport = {
    format: 1,
    profile,
    started_at: earliestStartedAt ?? new Date().toISOString(),
    host: refHost ?? hostInfo(),
    scope:
      profile === "release-supplement"
        ? "Supplement only. Full Rust Nextest results required separately."
        : "Conformance on this host only.",
    input_sha256: refHashes ?? {},
    inputs_unchanged: true,
    passed: true,
    steps: orderedSteps,
    unrun: [],
  };
  const reportPath = join(out, "profile.json");
  writeFileSync(reportPath, `${JSON.stringify(report, null, 2)}\n`, "utf8");
  return reportPath;
}

async function main(argv: string[]) {
  const { values } = parseArgs({
    args: argv,
    options: {
      profile: { type: "string", default: "fast" },
      out: { type: "string" },
      java: { type: "string", default: javaDefault() },
      jar: { type: "string", default: jarDefault() },
      lean: { type: "string", default: leanDefault() },
      jobs: { type: "string" },
      slice: { type: "string" },
      merge: { type: "string" },
      "no-build": { type: "boolean", default: false },
      list: { type: "boolean", default: false },
    },
  });

  const profile = values.profile as Profile;
  if (!["fast", "expanded", "release", "release-supplement"].includes(profile)) {
    throw Error(`Invalid --profile: ${values.profile}`);
  }
  if (!values.list && !values.out) {
    throw Error("--out is required for a run");
  }
  const out = resolve(values.out ?? "artifacts/profile-preview");
  let selected = steps(profile, out, values.java, values.lean, values.jar, pythonDefault(), values["no-build"]);

  if (values.merge) {
    if (values.slice || values.list) throw Error("--merge cannot be combined with --slice or --list");
    const mergeRoot = resolve(values.merge);
    const sliceDirs = latestSliceDirs(
      readdirSync(mergeRoot, { withFileTypes: true })
        .filter((e) => e.isDirectory())
        .map((e) => join(mergeRoot, e.name))
        .sort(),
    );
    const reportPath = mergeSlices({
      profile,
      sliceDirs,
      out,
      expectedStageNames: selected.map(([name]) => name),
    });
    console.log(`[conformance] merged ${sliceDirs.length} slices (${selected.length} stages) -> ${reportPath}`);
    return 0;
  }

  if (values.slice) {
    selected = selectSlice(selected, values.slice);
  }

  if (values.list) {
    for (const [name, command] of selected) {
      console.log(`${name}: ${command.join(" ")}`);
    }
    return 0;
  }

  if (profile !== "release-supplement" && !Bun.which("cargo-nextest")) {
    throw Error("cargo-nextest is required for isolated Rust tests");
  }

  const defaultJobs = Math.min(4, Math.max(2, Math.floor(availableParallelism() / 4)));
  const jobs = values.jobs ? Number(values.jobs) : defaultJobs;
  if (!Number.isSafeInteger(jobs) || jobs < 1) {
    throw Error(`--jobs must be a positive integer, got ${values.jobs}`);
  }

  const { passed } = await runStages({
    profile,
    selected,
    out,
    java: values.java,
    jar: values.jar,
    jobs,
  });
  return passed ? 0 : 1;
}

if (import.meta.main) {
  main(Bun.argv.slice(2))
    .then((code) => {
      process.exitCode = code;
    })
    .catch((error) => {
      console.error(error instanceof Error ? error.message : String(error));
      process.exitCode = 1;
    });
}
