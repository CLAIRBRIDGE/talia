import { expect, test } from "bun:test";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { installation } from "./cache.ts";

test("a cache hit requires completed CMake installation evidence", () => {
  const dir = mkdtempSync(join(tmpdir(), "z3-install-"));
  try {
    const out = join(dir, "out");
    const mark = join(out, "build/talia-prebuilt-z3");
    for (const sub of ["lib", "include", "build"]) mkdirSync(join(out, sub), { recursive: true });
    const log = join(dir, "stderr");
    expect(installation(dir)).toBeUndefined();
    writeFileSync(join(out, "lib/libz3.a"), "library");
    writeFileSync(join(out, "include/z3.h"), "header");
    writeFileSync(log, 'running: cd . && "cmake" "/src" "-DCMAKE_INSTALL_PREFIX=' + out + '"');
    expect(installation(dir)).toBe("source");
    writeFileSync(mark, "cache\n" + out + "\n");
    expect(installation(dir)).toBeUndefined();
    writeFileSync(log, "z3_cmake: prebuilt Z3 cache");
    expect(installation(dir)).toBeUndefined();
    writeFileSync(log, "z3_cmake: installed the prebuilt Z3 cache into " + out);
    expect(installation(dir)).toBe("hit");
    rmSync(join(out, "lib/libz3.a"));
    expect(installation(dir)).toBeUndefined();
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("a symlinked Cargo target accepts only the same real CMake install directory", () => {
  const root = mkdtempSync(join(tmpdir(), "z3-realpath-"));
  try {
    const physical = join(root, "private", "target");
    const alias = join(root, "target");
    const out = join(physical, "out");
    for (const sub of ["lib", "include", "build"]) mkdirSync(join(out, sub), { recursive: true });
    symlinkSync(physical, alias, "dir");
    writeFileSync(join(out, "lib/libz3.a"), "library");
    writeFileSync(join(out, "include/z3.h"), "header");
    function record(prefix: string) {
      writeFileSync(join(out, "build/talia-prebuilt-z3"), `cache\n${prefix}\n`);
      writeFileSync(join(physical, "stderr"), `z3_cmake: installed the prebuilt Z3 cache into ${prefix}`);
    }
    record(out);
    expect(installation(alias)).toBe("hit");
    record(join(alias, "out"));
    expect(installation(physical)).toBe("hit");
    for (const path of [join(root, "missing"), root, ""]) {
      record(path);
      expect(installation(alias)).toBeUndefined();
    }
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});

test("publisher uses fresh separate directories, rejects incomplete builds, and keeps distribution local", () => {
  const dir = mkdtempSync(join(tmpdir(), "z3-cli-"));
  const env = {
    RUNNER_TEMP: dir,
    GITHUB_ENV: join(dir, "env"),
    GITHUB_OUTPUT: join(dir, "output"),
    GITHUB_STEP_SUMMARY: join(dir, "summary"),
  };
  const command = (op: string, overrides: NodeJS.ProcessEnv = {}) =>
    Bun.spawnSync([process.execPath, join(import.meta.dir, "cache.ts"), op], {
      cwd: dir,
      env: { ...env, ...overrides },
    });
  try {
    for (const PROFILE of ["", "dist", "debug\nOTHER=oops"])
      expect(command("prepare", { PROFILE }).success).toBe(false);
    expect(existsSync(env.GITHUB_ENV)).toBe(false);
    expect(command("reuse").success).toBe(true);
    expect(readFileSync(env.GITHUB_ENV, "utf8")).toBe("TALIA_PREBUILT_Z3_DIR=" + dir + "/talia-z3\n");
    expect(readFileSync(env.GITHUB_STEP_SUMMARY, "utf8")).toContain("No completed Z3 installation");
    const hooks = join(dir, "target/release-hooks/build/z3-sys-xyz");
    const out = join(hooks, "out");
    for (const sub of ["lib", "include", "build"]) mkdirSync(join(out, sub), { recursive: true });
    writeFileSync(join(out, "lib/libz3.a"), "library");
    writeFileSync(join(out, "include/z3.h"), "header");
    writeFileSync(join(out, "build/talia-prebuilt-z3"), "cache\n" + out);
    writeFileSync(join(hooks, "stderr"), "z3_cmake: installed the prebuilt Z3 cache into " + out);
    expect(command("reuse").success).toBe(true);
    expect(readFileSync(env.GITHUB_STEP_SUMMARY, "utf8")).toContain("installed the prebuilt library for release-hooks");
    let last = "";
    for (const PROFILE of ["release", "debug", "debug"]) {
      writeFileSync(env.GITHUB_ENV, "");
      expect(command("prepare", { PROFILE }).success).toBe(true);
      const values = Object.fromEntries(
        readFileSync(env.GITHUB_ENV, "utf8")
          .trim()
          .split("\n")
          .map((line) => line.split("=")),
      );
      expect(values.CARGO_PROFILE).toBe(PROFILE === "debug" ? "dev" : "release");
      expect(values.CARGO_TARGET_DIR).not.toBe(last);
      last = values.CARGO_TARGET_DIR;
      expect(values.TALIA_PREBUILT_Z3_DIR).not.toBe(values.Z3_STAGING_DIR);
      expect(command("stage", { ...values, PROFILE }).success).toBe(false);
      expect(existsSync(env.GITHUB_OUTPUT)).toBe(false);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
