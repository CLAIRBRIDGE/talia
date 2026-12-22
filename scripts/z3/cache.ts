import { appendFileSync, existsSync, mkdtempSync, readFileSync, realpathSync } from "node:fs";
import { basename, join } from "node:path";
import { type Build, z3Summary } from "./summary.ts";

function required(name: string) {
  const value = process.env[name];
  if (!value || /[\r\n]/.test(value)) throw Error("Missing or invalid " + name);
  return value;
}

function profile() {
  const value = required("PROFILE");
  if (value !== "release" && value !== "debug") throw Error("Invalid Z3 profile");
  return value;
}

function buildKey(folder: string, status: Build["status"]) {
  if (status === "hit")
    return basename(readFileSync(join(folder, "out/build/talia-prebuilt-z3"), "utf8").split("\n")[0]);
  return readFileSync(join(folder, "stderr"), "utf8").match(/^z3_cmake: CMake miss for ([a-f0-9]{64}) /m)?.[1];
}

function prepare() {
  const mode = profile();
  const dir = mkdtempSync(join(required("RUNNER_TEMP"), "z3-"));
  const variables = [
    "CARGO_PROFILE=" + (mode === "release" ? "release" : "dev"),
    "CARGO_TARGET_DIR=" + join(dir, "target"),
    "TALIA_PREBUILT_Z3_DIR=" + join(dir, "reviewed"),
    "Z3_STAGING_DIR=" + join(dir, "source"),
  ];
  appendFileSync(required("GITHUB_ENV"), variables.join("\n") + "\n");
}

export function installation(folder: string) {
  const log = join(folder, "stderr");
  if (![log, join(folder, "out/lib/libz3.a"), join(folder, "out/include/z3.h")].every(existsSync)) return;
  const stderr = readFileSync(log, "utf8");
  const mark = join(folder, "out/build/talia-prebuilt-z3");
  if (existsSync(mark)) {
    const [saved, prefix] = readFileSync(mark, "utf8").split("\n");
    if (
      saved &&
      prefix &&
      existsSync(prefix) &&
      realpathSync(prefix) === realpathSync(join(folder, "out")) &&
      stderr.split("\n").includes("z3_cmake: installed the prebuilt Z3 " + saved + " into " + prefix)
    )
      return "hit";
  } else if (/^running: .* "?-DCMAKE_INSTALL_PREFIX=/m.test(stderr)) return "source";
}

function run(cmd: string[], stdin: Buffer | "ignore" = "ignore") {
  const result = Bun.spawnSync(cmd, { stdin, stdout: "inherit", stderr: "inherit" });
  if (!result.success) throw Error("Z3 check failed in " + cmd[0]);
}

function link(folder: string) {
  const out = join(folder, "out");
  const binary = join(folder, "check-z3");
  const probe = "#include <z3.h>\nint main(){unsigned a,b,c,d; Z3_get_version(&a,&b,&c,&d); return !a;}\n";
  run(
    [
      process.env.CXX || "c++",
      "-I",
      join(out, "include"),
      "-x",
      "c++",
      "-",
      "-x",
      "none",
      join(out, "lib/libz3.a"),
      "-pthread",
      "-o",
      binary,
    ],
    Buffer.from(probe),
  );
  run([binary]);
}

function stage(publisher: boolean) {
  const profiles = publisher ? [profile()] : ["release", "release-hooks", "ci-release", "debug", "test-fast"];
  const target = publisher ? required("CARGO_TARGET_DIR") : "target";
  const cache = publisher
    ? required("Z3_STAGING_DIR")
    : process.env.TALIA_PREBUILT_Z3_DIR || join(required("RUNNER_TEMP"), "talia-z3");
  if (!publisher) appendFileSync(required("GITHUB_ENV"), "TALIA_PREBUILT_Z3_DIR=" + cache + "\n");
  const builds: Build[] = [];
  let publish = false;
  for (const mode of profiles) {
    for (const folder of new Bun.Glob(join(target, mode, "build/z3-sys-*")).scanSync({ onlyFiles: false })) {
      const status = installation(folder);
      if (!status) continue;
      builds.push({ mode, status, key: buildKey(folder, status) });
      if (publisher) link(folder);
      if (status === "source") {
        run(["python3", "-B", "scripts/z3/z3_cmake.py", "--save-from", folder, cache]);
        publish = true;
      }
    }
  }
  const summary = z3Summary(builds, process.env.TALIA_Z3_LOOKUP, process.env.TALIA_GATE_Z3_KEY);
  console.log(summary);
  if (process.env.GITHUB_STEP_SUMMARY) appendFileSync(process.env.GITHUB_STEP_SUMMARY, summary + "\n");
  if (publisher) {
    if (builds.length !== 1) throw Error("Expected one Z3 installation");
    appendFileSync(required("GITHUB_OUTPUT"), "publish=" + publish + "\n");
  }
}

if (import.meta.main) {
  switch (Bun.argv[2]) {
    case "prepare":
      prepare();
      break;
    case "reuse":
      stage(false);
      break;
    case "stage":
      stage(true);
      break;
    default:
      throw Error("Expected prepare, reuse or stage");
  }
}
