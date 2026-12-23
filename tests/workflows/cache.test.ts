import { expect, test } from "bun:test";
import {
  chmodSync,
  copyFileSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { YAML } from "bun";
import { z3Summary } from "../../scripts/z3/summary.ts";

test("CI keeps Talia history for the diff but fetches only shallow Z3 history", () => {
  const workflow = YAML.parse(readFileSync(".github/workflows/ci.yml", "utf8")) as {
    jobs: Record<
      string,
      { steps: { uses?: string; run?: string; with?: Record<string, unknown>; "timeout-minutes"?: number }[] }
    >;
  };
  const commands = new Set<string>();
  for (const [name, job] of Object.entries(workflow.jobs)) {
    for (const step of job.steps) {
      if (step.uses?.startsWith("actions/checkout@") && step.with?.["fetch-depth"] === 0)
        expect(step.with.submodules, name).toBeFalsy();
    }
    if (!["fast", "proofs"].includes(name)) continue;
    const [checkout, z3] = job.steps;
    expect(checkout.with?.["fetch-depth"]).toBe(0);
    expect(checkout.with?.["persist-credentials"]).toBe(false);
    expect(z3["timeout-minutes"]).toBe(2);
    if (!z3.run) throw Error("Missing Z3 fetch in " + name);
    commands.add(z3.run);
  }
  expect(commands.size).toBe(1);
  const root = mkdtempSync(join(tmpdir(), "talia-shallow-"));
  const env = { PATH: process.env.PATH, HOME: root, GIT_CONFIG_NOSYSTEM: "1", GIT_ALLOW_PROTOCOL: "file" };
  const git = (cwd: string, ...args: string[]) => {
    const result = Bun.spawnSync(["git", "-c", "user.name=Test", "-c", "user.email=test@example.org", ...args], {
      cwd,
      env,
    });
    if (!result.success) throw Error(result.stderr.toString());
    return result.stdout.toString().trim();
  };
  try {
    const source = join(root, "source");
    const repo = join(root, "repo");
    git(root, "init", "-q", source);
    git(source, "commit", "--allow-empty", "-qm", "old");
    git(source, "commit", "--allow-empty", "-qm", "pin");
    const pin = git(source, "rev-parse", "HEAD");
    git(source, "commit", "--allow-empty", "-qm", "newer than pin");
    git(root, "init", "-q", repo);
    writeFileSync(
      join(repo, ".gitmodules"),
      '[submodule "vendor/z3"]\n path = vendor/z3\n url = ' + pathToFileURL(source).href + "\n",
    );
    git(repo, "add", ".gitmodules");
    git(repo, "update-index", "--add", "--cacheinfo", "160000", pin, "vendor/z3");
    git(repo, "commit", "-qm", "pin a non-tip commit");
    const fetch = Bun.spawnSync(["bash", "-ec", [...commands][0]], { cwd: repo, env });
    expect(fetch.exitCode, fetch.stderr.toString()).toBe(0);
    const sub = join(repo, "vendor/z3");
    expect(git(sub, "rev-parse", "HEAD")).toBe(pin);
    expect(git(sub, "rev-list", "--count", "HEAD")).toBe("1");
    expect(git(sub, "rev-parse", "--is-shallow-repository")).toBe("true");
    expect(git(repo, "status", "--porcelain")).toBe("");
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

function executable(name: string) {
  const path = Bun.which(name);
  if (!path) throw Error("Missing executable " + name);
  return path;
}

test("reuse action reports only completed ci-release installations and saves fresh source builds", () => {
  const dir = mkdtempSync(join(tmpdir(), "reuse-z3-"));
  const root = join(import.meta.dir, "../..");
  const action = YAML.parse(readFileSync(join(root, ".github/actions/reuse-z3/action.yml"), "utf8")) as {
    runs: { steps: { shell: string; run: string }[] };
  };
  const [step] = action.runs.steps;
  const env = {
    PATH: process.env.PATH,
    GITHUB_STEP_SUMMARY: join(dir, "summary"),
    GITHUB_ENV: join(dir, "env"),
    RUNNER_TEMP: dir,
  };
  try {
    symlinkSync(join(root, "scripts"), join(dir, "scripts"), "dir");
    const folder = join(dir, "target/ci-release/build/z3-sys-example");
    const out = join(folder, "out");
    for (const sub of ["lib", "include", "build"]) mkdirSync(join(out, sub), { recursive: true });
    writeFileSync(join(out, "lib/libz3.a"), "library");
    writeFileSync(join(out, "include/z3.h"), "header");
    writeFileSync(join(out, "build/talia-prebuilt-z3"), "cache\n" + out + "\n");
    for (const line of ["prebuilt Z3 cache", "installed the prebuilt Z3 cache into " + out]) {
      writeFileSync(join(folder, "stderr"), "z3_cmake: " + line);
      const run = Bun.spawnSync([step.shell, "-c", step.run], { cwd: dir, env });
      expect(run.exitCode, run.stderr.toString()).toBe(0);
      expect(
        readFileSync(env.GITHUB_STEP_SUMMARY, "utf8").includes("CMake installed the prebuilt library for ci-release"),
      ).toBe(line.startsWith("installed"));
      expect(readFileSync(env.GITHUB_ENV, "utf8")).toContain("TALIA_PREBUILT_Z3_DIR=" + dir + "/talia-z3");
    }
    rmSync(join(out, "build/talia-prebuilt-z3"));
    writeFileSync(join(folder, "stderr"), 'running: cd . && cmake "-DCMAKE_INSTALL_PREFIX=' + out + '"');
    const bin = join(dir, "bin");
    mkdirSync(bin);
    writeFileSync(join(bin, "python3"), '#!/bin/sh\nprintf "%s\\n" "$@" > save.log\n', { mode: 0o755 });
    const save = Bun.spawnSync([step.shell, "-c", step.run], {
      cwd: dir,
      env: { ...env, PATH: bin + ":" + env.PATH },
    });
    expect(save.exitCode, save.stderr.toString()).toBe(0);
    expect(readFileSync(env.GITHUB_STEP_SUMMARY, "utf8")).toContain("Built Z3 from source for ci-release");
    expect(readFileSync(join(dir, "save.log"), "utf8").trim().split("\n")).toEqual([
      "-B",
      "scripts/z3/z3_cmake.py",
      "--save-from",
      "target/ci-release/build/z3-sys-example",
      join(dir, "talia-z3"),
    ]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("ARM64 restore requests the published pin only for the same toolchain and profile", () => {
  const dir = mkdtempSync(join(tmpdir(), "talia-z3-"));
  const bin = join(dir, "bin");
  const checkout = join(dir, "vendor/z3");
  const cache = join(dir, "cache");
  const transfers = join(dir, "curl.log");
  const publisher = join(dir, "publisher");
  const checked = join(dir, "checked");
  const env = {
    HOME: dir,
    GIT_CONFIG_NOSYSTEM: "1",
    PATH: bin,
    PYTHONPATH: dir,
    TALIA_PREBUILT_Z3_DIR: cache,
    R2_ACCOUNT_ID: "a".repeat(32),
    R2_ACCESS_KEY_ID: "b".repeat(32),
    R2_SECRET_ACCESS_KEY: "c".repeat(64),
    CMAKE_VERSION: "3.31.6",
    CC_VERSION: "13.3",
    CXX_VERSION: "13.3",
    MACHINE: "aarch64",
    GITHUB_ENV: join(dir, "environment"),
    GITHUB_STEP_SUMMARY: join(dir, "summary"),
    REBUILD: "false",
  };
  const lookup = () => {
    const line = readFileSync(env.GITHUB_ENV, "utf8").trimEnd().split("\n").at(-1) ?? "";
    expect(line).toStartWith("TALIA_Z3_LOOKUP=");
    return line.slice("TALIA_Z3_LOOKUP=".length);
  };
  function tool(name: string, body: string) {
    writeFileSync(join(bin, name), "#!/bin/sh\nset -eu\n" + body + "\n", { mode: 0o755 });
  }
  function runPython(args: string[], overrides: NodeJS.ProcessEnv = {}, ok = true) {
    const run = Bun.spawnSync([executable("python3"), "-B", ...args], {
      cwd: dir,
      env: { ...env, ...overrides },
      timeout: 5000,
    });
    const output = run.stdout.toString() + run.stderr.toString();
    expect(run.success, output).toBe(ok);
    for (const value of [env.R2_ACCOUNT_ID, env.R2_ACCESS_KEY_ID, env.R2_SECRET_ACCESS_KEY])
      expect(output).not.toContain(value);
    return output;
  }
  function cli(
    op: "publish" | "restore" | "restore-public" | "preflight",
    profile: "release" | "debug",
    overrides: NodeJS.ProcessEnv = {},
    ok = true,
  ) {
    return runPython(["z3_r2.py", op, profile], overrides, ok);
  }

  try {
    mkdirSync(bin);
    symlinkSync(executable("git"), join(bin, "git"));
    for (const file of ["z3_cmake.py", "z3_r2.py"]) {
      copyFileSync(join(import.meta.dir, "../../scripts/z3", file), join(dir, file));
    }
    writeFileSync(
      join(dir, "sitecustomize.py"),
      `import os, platform
platform.system = lambda: "Linux"
platform.machine = lambda: os.environ["MACHINE"]
platform.libc_ver = lambda: ("glibc", "2.39")
`,
    );
    tool("cmake", 'echo "cmake version $CMAKE_VERSION"');
    tool("cc", 'echo "cc $CC_VERSION"');
    tool("c++", 'echo "c++ $CXX_VERSION"');
    tool(
      "curl",
      `
      case "$*" in
        *https://z3.talia.run/*)
          case "$*" in
            *--aws-sigv4*|*--config*|*--location*) exit 10 ;;
            *"--proto =https --proto-redir =https"*"--retry 2 --retry-connrefused --retry-max-time 15"*) ;;
            *) exit 11 ;;
          esac ;;
      esac
      if [ -n "\${R2_ACCESS_KEY_ID:-}\${R2_SECRET_ACCESS_KEY:-}\${R2_ACCOUNT_ID:-}" ]; then exit 9; fi
      if [ "\${FAIL:-}" = true ]; then /bin/cat >&2; echo "$*" >&2; printf "%s" "\${STATUS:-}"; exit 22; fi
      while [ "$#" -gt 1 ]; do
        case "$1" in
          --upload-file) /bin/cp "$2" archive.zip ;;
          --output)
            if [ -n "\${COUNT:-}" ]; then
              echo "<ListBucketResult xmlns='urn:s3'><KeyCount>$COUNT</KeyCount></ListBucketResult>" > "$2"
            else /bin/cp archive.zip "$2"; fi ;;
        esac
        shift
      done
      echo "$1" >> curl.log
    `,
    );
    mkdirSync(checkout, { recursive: true });
    mkdirSync(join(dir, "vendor/z3-build"));
    writeFileSync(join(dir, "vendor/z3-build/CMakeLists.txt"), "add_subdirectory(../z3 z3)");
    writeFileSync(join(checkout, "CMakeLists.txt"), "project(Z3)");
    writeFileSync(join(checkout, "LICENSE.txt"), "fixture");
    for (const args of [
      ["init", "-q"],
      ["add", "."],
      [
        "-c",
        "user.name=Test",
        "-c",
        "user.email=test@example.org",
        "-c",
        "commit.gpgsign=false",
        "commit",
        "-qm",
        "fixture",
      ],
    ]) {
      const result = Bun.spawnSync([executable("git"), ...args], { cwd: checkout, env });
      expect(result.exitCode, result.stderr.toString()).toBe(0);
    }

    const source = join(dir, "vendor/z3-build");
    const folder = join(dir, "target/release/build/z3-sys-example");
    const out = join(folder, "out");
    const build = join(out, "build");
    const configure = [source, "-B", build, "-DCMAKE_INSTALL_PREFIX=" + out, "-DCMAKE_BUILD_TYPE=Release"];
    mkdirSync(join(out, "lib"), { recursive: true });
    mkdirSync(join(out, "include"));
    writeFileSync(
      join(folder, "stderr"),
      "running: cd . && cmake " + configure.map((value) => JSON.stringify(value)).join(" "),
    );
    writeFileSync(join(out, "lib/libz3.a"), "library");
    writeFileSync(join(out, "include/z3.h"), "header");
    runPython(["z3_cmake.py", "--save-from", folder, publisher]);
    const [key] = readdirSync(publisher);
    const restored = join(cache, key);
    rmSync(out, { recursive: true });
    const pinsFile = join(dir, "z3-pins.json");
    writeFileSync(pinsFile, "{}");
    const denied = cli("preflight", "release", { FAIL: "true", STATUS: "403" }, false);
    expect(denied).toContain("Cannot list talia-z3-cache");
    expect(denied).toContain("ListObjectsV2 (s3:ListBucket)");
    expect(denied).toContain("HTTP 403");
    expect(denied).not.toContain("Building from source");
    const invalidStatus = cli("preflight", "release", { FAIL: "true", STATUS: env.R2_SECRET_ACCESS_KEY }, false);
    expect(invalidStatus).toContain("curl 22");
    expect(cli("preflight", "release", { COUNT: "0" })).toContain("No published archive");
    expect(readFileSync(transfers, "utf8")).toContain("prefix=linux%2Faarch64%2Frelease%2F");
    expect(cli("preflight", "release", { COUNT: "1" }, false)).toContain("already exists");
    expect(cli("preflight", "release", { COUNT: "bad" }, false)).toContain("invalid Z3 object list");
    expect(cli("preflight", "release", { REBUILD: "typo" }, false)).toContain("invalid publisher inputs");
    expect(cli("preflight", "release", { REBUILD: "true", FAIL: "true" })).toContain("Explicit source rebuild");
    expect(cli("publish", "release", { TALIA_PREBUILT_Z3_DIR: publisher, FAIL: "true" }, false)).toContain("curl 22");
    const published = cli("publish", "release", { TALIA_PREBUILT_Z3_DIR: publisher });
    const pins: Record<string, string> = JSON.parse(published.trim().split("\n").pop() ?? "");
    const [[name, checksum]] = Object.entries(pins);
    expect(name).toMatch(/^linux\/aarch64\/release\/[0-9a-f]{64}$/);
    writeFileSync(join(dir, "z3-pins.json"), JSON.stringify(pins));
    rmSync(transfers);

    for (const [profile, overrides] of [
      ["release", { CMAKE_VERSION: "3.31.7" }],
      ["release", { CC_VERSION: "13.4" }],
      ["release", { CXX_VERSION: "13.4" }],
      ["release", { MACHINE: "x86_64" }],
      ["debug", {}],
    ] as const) {
      const miss = cli("restore", profile, overrides);
      expect(miss).toContain("No Z3 pin for ");
      expect(miss).toContain("Input hashes");
      if (profile === "release" && !("MACHINE" in overrides)) {
        expect(miss).toContain("Identity mismatch");
        expect(miss).toContain(name);
      }
      expect(existsSync(transfers)).toBe(false);
      expect(existsSync(restored)).toBe(false);
    }

    expect(cli("restore", "release", { FAIL: "true" })).toContain("Restore failed (private transfer failed (curl 22))");
    expect(cli("preflight", "release", { FAIL: "true" }, false)).toContain("curl 22");
    const bad = "sensitive\n::warning::injected";
    const invalid = cli("restore", "release", { R2_ACCOUNT_ID: "", R2_ACCESS_KEY_ID: bad, R2_SECRET_ACCESS_KEY: "" });
    expect(invalid).toContain("invalid R2 credentials");
    const raw = lookup();
    const summarySource = z3Summary([{ mode: "release", status: "source", key }], raw);
    expect(summarySource).toContain("`R2_ACCOUNT_ID` is missing");
    expect(summarySource).toContain("`R2_ACCESS_KEY_ID` is invalid");
    expect(summarySource).toContain("`R2_SECRET_ACCESS_KEY` is missing");
    expect(summarySource.split("<details>")[0]).not.toContain(key);
    for (const value of ["sensitive", "injected", env.R2_ACCOUNT_ID, env.R2_ACCESS_KEY_ID, env.R2_SECRET_ACCESS_KEY])
      expect(invalid + summarySource + readFileSync(env.GITHUB_ENV, "utf8")).not.toContain(value);
    expect(existsSync(transfers)).toBe(false);
    expect(cli("restore", "release", { R2_SECRET_ACCESS_KEY: "" })).toContain("invalid R2 credentials");
    expect(cli("restore", "release")).toContain("Z3 verified " + key);
    const hit = z3Summary([{ mode: "release", status: "hit", key }], lookup());
    expect(hit).not.toContain("R2_SECRET_ACCESS_KEY");
    expect(hit.split("<details>")[0]).not.toContain(checksum);
    expect(hit.split("<details>")[1]).toContain(checksum);
    expect(readFileSync(transfers, "utf8")).toBe(
      `https://${env.R2_ACCOUNT_ID}.r2.cloudflarestorage.com/talia-z3-cache/${name}/${checksum}.zip\n`,
    );
    expect(readFileSync(join(restored, "lib/libz3.a"), "utf8")).toBe("library");
    rmSync(transfers);
    const prCache = join(dir, "pr-cache");
    const local = {
      TALIA_PREBUILT_Z3_DIR: prCache,
      R2_ACCOUNT_ID: "",
      R2_ACCESS_KEY_ID: "",
      R2_SECRET_ACCESS_KEY: "",
    };
    writeFileSync(pinsFile, JSON.stringify({ [name]: "../../unreviewed" }));
    expect(cli("restore-public", "release", local)).toContain("invalid Z3 pin");
    writeFileSync(pinsFile, JSON.stringify(pins));
    expect(cli("restore-public", "release", { ...local, CXX_VERSION: "13.4" })).toContain("Identity mismatch");
    expect(existsSync(transfers)).toBe(false);
    expect(cli("restore-public", "release", { ...local, FAIL: "true" })).toContain("public transfer failed (curl 22)");
    expect(JSON.parse(lookup()).transfer).toBe("curl 22");
    expect(existsSync(prCache)).toBe(false);
    expect(cli("restore-public", "release", local)).toContain("Verified public R2 download");
    expect(readFileSync(transfers, "utf8")).toBe("https://z3.talia.run/" + checksum + ".zip\n");
    expect(readFileSync(join(prCache, key, "lib/libz3.a"), "utf8")).toBe("library");
    expect(z3Summary([{ mode: "ci-release", status: "hit", key }], lookup())).toContain("from z3.talia.run");
    const archive = join(dir, "archive.zip");
    const original = readFileSync(archive);
    writeFileSync(archive, "tampered");
    expect(cli("restore-public", "release", local)).toContain("checksum mismatch");
    writeFileSync(archive, original);
    rmSync(transfers);
    expect(cli("preflight", "release", { TALIA_PREBUILT_Z3_DIR: checked })).toContain("Verified reviewed archive");
    const wrapper = (args: string[]) => runPython(["z3_cmake.py", ...args], { TALIA_PREBUILT_Z3_DIR: checked });
    expect(wrapper([...configure, "-DCMAKE_CXX_FLAGS=-DPRIVATE"])).toContain("differs in -DCMAKE_CXX_FLAGS");
    expect(readFileSync(env.GITHUB_STEP_SUMMARY, "utf8")).not.toContain("CMake installed");
    expect(wrapper(configure)).toContain("prebuilt Z3");
    expect(wrapper(["--build", build, "--target", "install"])).toContain("CMake installed prebuilt Z3 for key " + key);
    expect(readFileSync(join(out, "lib/libz3.a"), "utf8")).toBe("library");
    for (const prefix of [
      join(dir, "target/ci-release/build/z3-sys-example/out"),
      join(dir, "target/aarch64-unknown-linux-gnu/ci-release/build/z3-sys-example/out"),
      join(dir, "experiments/emitter/target/release/build/z3-sys-example/out"),
      join(dir, "target/talia-fuzz/release/build/z3-sys-example/out"),
      join(dir, "target/aarch64-unknown-linux-gnu/dist/build/z3-sys-example/out"),
    ]) {
      const next = configure.map((arg) => arg.replace(out, prefix));
      const message = wrapper(next);
      if (prefix.includes("/dist/")) {
        expect(message).toContain("Dist requires Z3 from source");
      } else {
        expect(message).toContain("prebuilt Z3");
        expect(wrapper(["--build", join(prefix, "build"), "--target", "install"])).toContain(
          "CMake installed prebuilt Z3 for key " + key,
        );
        expect(readFileSync(join(prefix, "lib/libz3.a"), "utf8")).toBe("library");
      }
    }
    const debugPrefix = join(dir, "experiments/emitter/target/debug/build/z3-sys-example/out");
    const debugConfigure = configure.map((arg) =>
      arg.replace(out, debugPrefix).replace("-DCMAKE_BUILD_TYPE=Release", "-DCMAKE_BUILD_TYPE=Debug"),
    );
    expect(wrapper(debugConfigure)).toContain("differs in -DCMAKE_BUILD_TYPE");
    const summary = readFileSync(env.GITHUB_STEP_SUMMARY, "utf8");
    expect(summary).not.toContain("-DPRIVATE");
    for (const value of [env.R2_ACCOUNT_ID, env.R2_ACCESS_KEY_ID, env.R2_SECRET_ACCESS_KEY])
      expect(summary).not.toContain(value);
    writeFileSync(join(dir, "archive.zip"), "broken");
    expect(cli("restore", "release")).toContain("checksum mismatch");
    writeFileSync(pinsFile, "{");
    expect(cli("restore", "release")).toContain("JSONDecodeError");
  } finally {
    for (const root of [cache, publisher, checked, join(dir, "pr-cache")]) {
      if (!existsSync(root)) continue;
      for (const key of readdirSync(root)) {
        for (const sub of ["", "lib", "include"]) {
          const path = join(root, key, sub);
          if (existsSync(path)) chmodSync(path, 0o755);
        }
      }
    }
    rmSync(dir, { recursive: true, force: true });
  }
}, 30_000);
