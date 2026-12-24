#!/usr/bin/env bun
import {
  accessSync,
  constants,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { safeDestination, sha256, unpack } from "./archive.ts";

const root = resolve(import.meta.dir, "../..");
const cacheKey = process.platform === "win32" ? "LOCALAPPDATA" : "XDG_CACHE_HOME";
const z3Files = new Set(["z3", "z3.exe", "libz3.so", "libz3.dylib", "libz3.dll"]);
const symbolicModel = `state value: Int
init { value = 0 }
step { next { value' = value + 1 } }
invariant nonnegative { value >= 0 }
spec main {}
`;

export function verifyChecksums(directory: string) {
  const text = readFileSync(join(directory, "SHA256SUMS"), "utf8");
  if (!text) throw new Error("SHA256SUMS is empty");
  return text
    .replace(/\r?\n$/, "")
    .split(/\r?\n/)
    .map((line) => {
      const match = /^([a-f0-9]{64}) {2}([^/\\]+)$/.exec(line);
      if (!match) throw new Error(`invalid SHA256SUMS entry: ${JSON.stringify(line)}`);
      const [, expected, file] = match;
      const actual = sha256(safeDestination(directory, file));
      if (actual !== expected) throw new Error(`checksum mismatch for ${file}: expected ${expected}, got ${actual}`);
      return { file, sha256: actual, passed: true };
    });
}

function runCommand(command: string[], smoke?: { cwd: string; env: NodeJS.ProcessEnv }) {
  if (!smoke) {
    const result = Bun.spawnSync(command, {
      cwd: root,
      stdout: "inherit",
      stderr: "inherit",
    });
    if (!result.success) throw new Error(`${command.join(" ")} failed with status ${result.exitCode}`);
    return "";
  }
  const result = Bun.spawnSync(command, {
    ...smoke,
    timeout: 180_000,
    killSignal: "SIGKILL",
  });
  if (result.exitedDueToTimeout)
    throw new Error(`unpacked binary timed out after 180 seconds: ${command.slice(1).join(" ")}`);
  const output = result.stdout.toString() + result.stderr.toString();
  if (!result.success) throw new Error(`unpacked binary failed ${command.slice(1).join(" ")}:\n${output}`);
  return output;
}

type Manifest = {
  archive: { file: string; sha256: string };
  members: {
    path: string;
    role?: string;
    executable?: boolean;
    sha256?: string;
  }[];
};

function checkMembers(directory: string, members: Manifest["members"]) {
  const talia = members.filter((member) => member.role === "talia");
  if (talia.length !== 1) throw new Error("release manifest must identify exactly one Talia executable");
  if (readdirSync(directory, { recursive: true, withFileTypes: true }).some((entry) => z3Files.has(entry.name))) {
    throw new Error("release archive must not contain separate Z3 files");
  }
  for (const member of members) {
    const path = safeDestination(directory, member.path);
    if (!statSync(path, { throwIfNoEntry: false })?.isFile()) {
      throw new Error(`unpacked archive is missing member ${member.path}`);
    }
    if ((member.sha256 !== undefined || member.role === "talia") && sha256(path) !== member.sha256) {
      throw new Error(`unpacked member checksum mismatch: ${member.path}`);
    }
    if (process.platform !== "win32" && (member.executable || member.role === "talia")) {
      try {
        accessSync(path, constants.X_OK);
      } catch {
        throw new Error(`unpacked member is not executable: ${member.path}`);
      }
    }
  }
  return talia[0];
}

export async function smokeArchive(
  release: string,
  jar: string,
  validationOut: string,
  run = runCommand,
  skipDebugCompare = false,
) {
  const manifests = readdirSync(release).filter((name) => name.endsWith(".manifest.json"));
  if (manifests.length !== 1) throw new Error(`expected one release manifest, found ${manifests.length}`);
  const manifest: Manifest = JSON.parse(readFileSync(join(release, manifests[0]), "utf8"));
  const archive = safeDestination(release, manifest.archive.file);
  if (sha256(archive) !== manifest.archive.sha256) throw new Error("release manifest archive checksum does not match");

  const temporary = mkdtempSync(join(tmpdir(), "talia-release-smoke-"));
  try {
    const unpacked = join(temporary, "unpacked");
    mkdirSync(unpacked);
    await unpack(archive, unpacked);
    const roots = readdirSync(unpacked, { withFileTypes: true });
    if (roots.length !== 1 || !roots[0].isDirectory())
      throw new Error("archive must contain exactly one root directory");
    const directory = join(unpacked, roots[0].name);
    const member = checkMembers(directory, manifest.members);
    const binary = safeDestination(directory, member.path);
    const validateCommand = [
      "python3",
      "scripts/conformance/validate_binary.py",
      "--binary",
      binary,
      "--out",
      validationOut,
    ];
    if (skipDebugCompare) validateCommand.push("--skip-debug-compare");
    run(validateCommand);
    const report = JSON.parse(readFileSync(join(validationOut, "binary.json"), "utf8"));
    if (report.passed !== true || report.binary_sha256 !== member.sha256) {
      throw new Error("standalone validation did not cover the packaged executable");
    }

    const cwd = join(temporary, "empty working directory 模型");
    mkdirSync(cwd);
    const env: NodeJS.ProcessEnv = {
      ...process.env,
      TALIA_TLC_JAR: resolve(jar),
      [cacheKey]: join(temporary, "smoke-cache"),
    };
    delete env.TALIA_Z3;
    const smoke = (args: string[], environment = env) => {
      const output = run([binary, ...args], { cwd, env: environment });
      return { arguments: args, returncode: 0, output, passed: true };
    };
    const source = join(root, "examples/public/drafts/simple-execution.tal");
    const records = [
      smoke(["--version"]),
      smoke(["doctor"]),
      smoke(["compile", source, "--out", join(temporary, "compiled example")]),
      smoke(["check", source, "--engine", "native"]),
    ];
    const symbolic = join(temporary, "linked-symbolic.tal");
    writeFileSync(symbolic, symbolicModel);
    const cache = join(temporary, "linked-symbolic-cache");
    records.push(
      smoke(["check", symbolic, "--engine", "symbolic", "--length", "2"], {
        ...env,
        [cacheKey]: cache,
      }),
    );
    if (existsSync(cache)) throw new Error("linked symbolic smoke unexpectedly wrote the tool cache");
    return records;
  } finally {
    rmSync(temporary, { recursive: true, force: true });
  }
}

type Options = {
  out: string;
  jar?: string;
  java?: string;
  lean?: string;
  "skip-conformance"?: boolean;
};

export async function dryRun(options: Options, run = runCommand) {
  const out = resolve(options.out);
  mkdirSync(dirname(out), { recursive: true });
  mkdirSync(out);
  const report = {
    format: "talia-release-dry-run-v1",
    started_at: new Date().toISOString(),
    scope: "host-only; never tags, pushes, publishes, or signs",
    release_profile: options["skip-conformance"] ? "skipped" : "running",
    qualification_complete: false,
    checksums: [] as ReturnType<typeof verifyChecksums>,
    smoke: [] as Awaited<ReturnType<typeof smokeArchive>>,
    passed: false,
    error: undefined as string | undefined,
  };
  try {
    if (!options["skip-conformance"]) {
      const command = [
        "bun",
        "scripts/conformance/check_conformance.ts",
        "--profile",
        "release",
        "--out",
        join(out, "conformance"),
      ];
      if (options.java) command.push("--java", options.java);
      if (options.lean) command.push("--lean", options.lean);
      run(command);
      report.release_profile = "passed";
    }
    const release = join(out, "release");
    run(["bun", "scripts/release/build_release.ts", "--out", release]);
    report.checksums = verifyChecksums(release);
    report.smoke = await smokeArchive(
      release,
      options.jar ?? join(root, ".tools/tla2tools-1.7.4.jar"),
      join(out, "packaged-binary"),
      run,
      Boolean(options["skip-conformance"]),
    );
    report.qualification_complete = report.release_profile === "passed";
    report.passed = true;
  } catch (error) {
    if (report.release_profile === "running") report.release_profile = "failed";
    report.error = error instanceof Error ? error.message : String(error);
  }
  const path = join(out, "dry-run.json");
  writeFileSync(path, `${JSON.stringify({ ...report, finished_at: new Date().toISOString() }, null, 2)}\n`);
  if (report.error !== undefined) throw new Error(report.error);
  return { path, complete: report.qualification_complete };
}

async function main() {
  let values: Partial<Options> & { help?: boolean };
  try {
    values = parseArgs({
      args: Bun.argv.slice(2),
      options: {
        out: { type: "string" },
        java: { type: "string" },
        lean: { type: "string" },
        jar: { type: "string" },
        "skip-conformance": { type: "boolean" },
        help: { type: "boolean", short: "h" },
      },
    }).values;
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    return 2;
  }
  if (values.help || !values.out) {
    const print = values.help ? console.log : console.error;
    print(`Usage: bun scripts/release/release_dry_run.ts --out DIR [--java PATH] [--lean PATH] [--jar FILE] [--skip-conformance]
Qualify a host release in a new directory without tagging, pushing, publishing, or signing it.
--java and --lean are forwarded to release conformance. --jar supplies the TLC jar used by talia doctor.
--skip-conformance exercises packaging and smoke checks only. Qualification remains incomplete.`);
    return values.help ? 0 : 2;
  }
  try {
    const result = await dryRun({ ...values, out: values.out });
    console.log(`Release dry run ${result.complete ? "COMPLETE" : "INCOMPLETE"}: ${result.path}`);
    return 0;
  } catch (error) {
    console.error(`Release dry run FAILED: ${error instanceof Error ? error.message : String(error)}`);
    return 1;
  }
}

if (import.meta.main) process.exitCode = await main();
