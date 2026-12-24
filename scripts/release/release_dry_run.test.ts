import { afterEach, beforeEach, expect, test } from "bun:test";
import {
  chmodSync,
  cpSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";
import { createTar, safeDestination, sha256 } from "./archive.ts";
import { dryRun, smokeArchive, verifyChecksums } from "./release_dry_run.ts";

let dir: string;
let release: string;
let out: string;
let jar: string;

beforeEach(() => {
  dir = mkdtempSync(join(tmpdir(), "talia-dry-run-"));
  release = join(dir, "fixture");
  out = join(dir, "evidence", "dry run");
  jar = join(dir, "tlc.jar");
  mkdirSync(release);
});

afterEach(() => rmSync(dir, { recursive: true, force: true }));

async function fixture(mode = 0o755, includeZ3 = false) {
  const stage = join(dir, "stage");
  mkdirSync(stage);
  const binary = join(stage, "talia");
  writeFileSync(binary, "talia-binary");
  chmodSync(binary, mode);
  if (includeZ3) {
    mkdirSync(join(stage, "lib"));
    writeFileSync(join(stage, "lib/libz3.so"), "solver");
  }
  const archive = join(release, "fixture.tar.gz");
  await createTar(archive, stage, "fixture");
  const manifest = {
    archive: { file: basename(archive), sha256: sha256(archive) },
    members: [
      {
        path: "talia",
        role: "talia",
        executable: true,
        sha256: sha256(binary),
      },
    ],
  };
  const path = join(release, "fixture.manifest.json");
  const save = () => {
    writeFileSync(path, JSON.stringify(manifest));
    writeFileSync(join(release, "SHA256SUMS"), [archive, path].map((p) => `${sha256(p)}  ${basename(p)}\n`).join(""));
  };
  save();
  return { manifest, save };
}

test("checksums cover the named payloads and reject malformed lines, escapes, and mismatches", () => {
  const sums = join(dir, "SHA256SUMS");
  writeFileSync(join(dir, "archive.tar.gz"), "release");
  const digest = new Bun.CryptoHasher("sha256").update("release").digest("hex");
  writeFileSync(sums, `${digest}  archive.tar.gz\n`);
  expect(verifyChecksums(dir)).toEqual([{ file: "archive.tar.gz", sha256: digest, passed: true }]);
  for (const line of [
    "",
    "malformed",
    `${digest}  ../escape`,
    `${digest}  ..\\escape`,
    `${"0".repeat(64)}  archive.tar.gz`,
  ]) {
    writeFileSync(sums, line);
    expect(() => verifyChecksums(dir)).toThrow(/SHA256SUMS|checksum mismatch/);
  }
});

test("both archive and manifest paths must stay inside their destinations", async () => {
  expect(safeDestination(dir, "release/talia")).toBe(join(dir, "release/talia"));
  expect(() => safeDestination(dir, "../escape")).toThrow();
  const { manifest, save } = await fixture();
  manifest.members[0].path = "../outside";
  save();
  const reject = () => {
    throw new Error("unexpected command");
  };
  await expect(smokeArchive(release, jar, out, reject)).rejects.toThrow(/escape|unsafe|invalid/i);
  manifest.archive.file = "../outside";
  save();
  await expect(smokeArchive(release, jar, out, reject)).rejects.toThrow(/escape|unsafe|invalid/i);
});

test("unpacked members need the declared digest and an executable Talia binary", async () => {
  const { manifest, save } = await fixture(0o644);
  const digest = manifest.members[0].sha256;
  manifest.members[0].sha256 = "0".repeat(64);
  save();
  await expect(smokeArchive(release, jar, out, () => "")).rejects.toThrow("member checksum mismatch");
  if (process.platform !== "win32") {
    manifest.members[0].sha256 = digest;
    save();
    await expect(smokeArchive(release, jar, out, () => "")).rejects.toThrow("not executable");
  }
});

test("the archive must match its manifest, identify one Talia and exclude separate Z3 files", async () => {
  const { manifest, save } = await fixture(0o755, true);
  const smoke = () => smokeArchive(release, jar, out, () => "");
  await expect(smoke()).rejects.toThrow("separate Z3");
  manifest.members.push(manifest.members[0]);
  save();
  await expect(smoke()).rejects.toThrow("exactly one Talia");
  manifest.archive.sha256 = "0".repeat(64);
  save();
  await expect(smoke()).rejects.toThrow("archive checksum");
  writeFileSync(join(release, "extra.manifest.json"), "{}");
  await expect(smoke()).rejects.toThrow("found 2");
});

test.each(["skipped", "passed"])("qualification when release conformance is %s", async (profile) => {
  const skip = profile === "skipped";
  await fixture();
  const commands: string[][] = [];
  const cacheKey = process.platform === "win32" ? "LOCALAPPDATA" : "XDG_CACHE_HOME";
  let binary = "";
  const options = {
    out,
    jar,
    java: "java path",
    lean: "lean path",
    "skip-conformance": skip,
  };
  const result = await dryRun(options, (command, smoke) => {
    if (smoke) {
      expect(command[0]).toBe(binary);
      expect(basename(smoke.cwd)).toBe("empty working directory 模型");
      expect(readdirSync(smoke.cwd)).toEqual([]);
      expect(smoke.env.TALIA_TLC_JAR).toBe(jar);
      expect(smoke.env.TALIA_Z3).toBeUndefined();
      const cache = String(smoke.env[cacheKey]);
      if (command.includes("native")) mkdirSync(join(cache, "talia"), { recursive: true });
      if (command.includes("symbolic")) {
        expect(existsSync(cache)).toBe(false);
        expect(readFileSync(command[2], "utf8")).toContain("invariant nonnegative");
        expect(command.slice(3)).toEqual(["--engine", "symbolic", "--length", "2"]);
      }
      return "output";
    }
    commands.push(command);
    if (command[1] === "scripts/release/build_release.ts") cpSync(release, command[3], { recursive: true });
    if (command[1] === "scripts/conformance/validate_binary.py") {
      binary = command[3];
      expect(readFileSync(binary, "utf8")).toBe("talia-binary");
      mkdirSync(command[5]);
      writeFileSync(join(command[5], "binary.json"), JSON.stringify({ passed: true, binary_sha256: sha256(binary) }));
    }
    return "";
  });
  if (!skip)
    expect(commands.shift()).toEqual([
      "bun",
      "scripts/conformance/check_conformance.ts",
      "--profile",
      "release",
      "--out",
      join(out, "conformance"),
      "--java",
      options.java,
      "--lean",
      options.lean,
    ]);
  expect(commands).toEqual([
    ["bun", "scripts/release/build_release.ts", "--out", join(out, "release")],
    [
      "python3",
      "scripts/conformance/validate_binary.py",
      "--binary",
      binary,
      "--out",
      join(out, "packaged-binary"),
      ...(skip ? ["--skip-debug-compare"] : []),
    ],
  ]);
  expect(existsSync(binary)).toBe(false);
  expect(result).toEqual({
    path: join(out, "dry-run.json"),
    complete: !skip,
  });
  const report = JSON.parse(readFileSync(result.path, "utf8"));
  expect(report).toMatchObject({
    format: "talia-release-dry-run-v1",
    passed: true,
    release_profile: skip ? "skipped" : "passed",
    qualification_complete: !skip,
    checksums: verifyChecksums(release),
  });
  expect(report.smoke.map((r: { arguments: string[] }) => r.arguments[0])).toEqual([
    "--version",
    "doctor",
    "compile",
    "check",
    "check",
  ]);
  for (const record of report.smoke)
    expect(record).toMatchObject({
      output: "output",
      passed: true,
      returncode: 0,
    });
});

test.each([
  ["conformance", "conformance failed"],
  ["build", "build failed"],
  ["checksums", "checksum mismatch"],
  ["validation", "validation failed"],
  ["wrong digest", "standalone validation"],
  ["failed report", "standalone validation"],
  ["smoke", "binary failed"],
  ["cache", "tool cache"],
])("failure during %s keeps qualification incomplete", async (failure, expected) => {
  await fixture();
  const attempt = dryRun({ out }, (command, smoke) => {
    if (smoke) {
      if (failure === "smoke") throw new Error("binary failed");
      if (failure === "cache" && command.includes("symbolic")) {
        const key = process.platform === "win32" ? "LOCALAPPDATA" : "XDG_CACHE_HOME";
        mkdirSync(String(smoke.env[key]));
      }
      return "";
    }
    if (failure === "conformance") throw new Error("conformance failed");
    if (command[1] === "scripts/release/build_release.ts") {
      if (failure === "build") throw new Error("build failed");
      if (failure === "checksums") writeFileSync(join(release, "fixture.tar.gz"), "altered archive");
      cpSync(release, command[3], { recursive: true });
    }
    if (command[1] === "scripts/conformance/validate_binary.py") {
      if (failure === "validation") throw new Error("validation failed");
      mkdirSync(command[5]);
      writeFileSync(
        join(command[5], "binary.json"),
        JSON.stringify({
          passed: failure !== "failed report",
          binary_sha256: failure === "wrong digest" ? "0".repeat(64) : sha256(command[3]),
        }),
      );
    }
    return "";
  });
  await expect(attempt).rejects.toThrow(expected);
  const report = JSON.parse(readFileSync(join(out, "dry-run.json"), "utf8"));
  expect(report).toMatchObject({
    passed: false,
    release_profile: failure === "conformance" ? "failed" : "passed",
    qualification_complete: false,
    smoke: [],
    error: expect.stringContaining(expected),
    finished_at: expect.any(String),
  });
});

test("CLI requires a fresh output directory", () => {
  const run = (...args: string[]) =>
    Bun.spawnSync([process.execPath, resolve(import.meta.dir, "release_dry_run.ts"), ...args]);
  expect(run("--help").exitCode).toBe(0);
  expect(run().exitCode).toBe(2);
  expect(run("--unknown").exitCode).toBe(2);
  const result = run("--out", dir);
  expect(result.exitCode).toBe(1);
  expect(result.stderr.toString()).toContain("Release dry run FAILED");
  expect(existsSync(join(dir, "dry-run.json"))).toBe(false);
});
