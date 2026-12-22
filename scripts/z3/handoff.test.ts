import { expect, test } from "bun:test";
import {
  chmodSync,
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
import { gateMatrix } from "../ci/runners.ts";
import { artifact, receipt } from "./handoff.ts";

const archive = "e".repeat(64);
const source = {
  GITHUB_REPOSITORY_ID: "417",
  GITHUB_RUN_ID: "2245",
  GITHUB_RUN_ATTEMPT: "1",
  GITHUB_SHA: "f".repeat(40),
  GITHUB_REF: "refs/heads/main",
  Z3_TRUSTED: "true",
  Z3_PLATFORM: "linux-arm64",
  Z3_RUNNER: "blacksmith-32vcpu-ubuntu-2404-arm",
  Z3_MODE: "source",
  Z3_ARTIFACT: "444",
};

test("Release qualification ties each Z3 receipt to trusted run identity, platform, Blacksmith label and ZIP bytes", () => {
  const linux = (values: Record<string, string>, digest = archive) => receipt(values, digest, "linux", "arm64");
  const expected = linux(source);
  expect(expected).toMatch(/^[0-9a-f]{64}$/);
  expect(linux(source, "d".repeat(64))).not.toBe(expected);
  for (const [key, value] of Object.entries({
    GITHUB_REPOSITORY_ID: "418",
    GITHUB_RUN_ID: "2246",
    GITHUB_RUN_ATTEMPT: "2",
    GITHUB_SHA: "a".repeat(40),
    GITHUB_REF: "refs/heads/other",
  })) {
    expect(linux({ ...source, [key]: value })).not.toBe(expected);
    expect(() => linux({ ...source, [key]: "" })).toThrow();
  }
  for (const invalid of [
    { Z3_TRUSTED: "false" },
    { Z3_PLATFORM: "linux-x64" },
    { Z3_RUNNER: "ubuntu-24.04-arm" },
    { GITHUB_REF: "refs/tags/v1" },
    { GITHUB_RUN_ATTEMPT: "0" },
  ])
    expect(() => linux({ ...source, ...invalid })).toThrow();
  expect(() => linux(source, "invalid")).toThrow();
  const proofs = gateMatrix("all").include.map((row) =>
    receipt(
      { ...source, Z3_PLATFORM: row.platform, Z3_RUNNER: row.burst },
      archive,
      row.platform.startsWith("macos") ? "darwin" : "linux",
      row.platform.endsWith("x64") ? "x64" : "arm64",
    ),
  );
  expect(new Set(proofs).size).toBe(3);
});

test("only a source build with one numeric artifact ID and a receipt permits a download", () => {
  const values = { ...source, Z3_RECEIPT: archive };
  expect(artifact(values)).toBe("444");
  expect(artifact({})).toBeUndefined();
  expect(artifact({ Z3_TRUSTED: "true", Z3_MODE: "normal" })).toBeUndefined();
  for (const id of ["", "0", "-2", "1,2", "2\nwrong=3", "../4"])
    expect(() => artifact({ ...values, Z3_ARTIFACT: id })).toThrow();
  for (const invalid of [
    { Z3_RECEIPT: "" },
    { Z3_RECEIPT: "other" },
    { Z3_TRUSTED: "false" },
    { Z3_MODE: "normal" },
    { Z3_MODE: "" },
  ]) {
    expect(() => artifact({ ...values, ...invalid })).toThrow();
  }
  expect(() => artifact({ Z3_TRUSTED: "true" })).toThrow();
});

const native = gateMatrix("all").include.find(
  (row) => row.platform === `${process.platform === "darwin" ? "macos" : process.platform}-${process.arch}`,
);

test.skipIf(!native)(
  "a release ZIP installs only in a compatible hooks build, and a cache hit uploads nothing",
  () => {
    if (!native) throw Error("No native release qualification platform");
    const cwd = mkdtempSync(join(tmpdir(), "gate-z3-"));
    const folder = join(cwd, "target/release/build/z3-sys-fixture");
    const from = join(folder, "out");
    const to = join(cwd, "target/release-hooks/build/z3-sys-test/out");
    const checkout = join(cwd, "vendor/z3");
    const cmake = join(cwd, "vendor/z3-build");
    const producer = join(cwd, "release");
    const consumer = join(cwd, "hooks");
    const zip = join(producer, "gate-z3.zip");
    const download = join(consumer, "gate-z3/gate-z3.zip");
    const env: NodeJS.ProcessEnv = {
      ...source,
      PATH: process.env.PATH,
      HOME: cwd,
      GIT_CONFIG_NOSYSTEM: "1",
      GITHUB_JOB: "gate",
      GITHUB_ENV: join(producer, "env"),
      GITHUB_OUTPUT: join(producer, "output"),
      RUNNER_TEMP: producer,
      TALIA_PREBUILT_Z3_DIR: join(producer, "cache"),
      Z3_RUNNER: native.burst,
      Z3_PLATFORM: native.platform,
    };
    function run(cmd: string[], failure?: string) {
      const r = Bun.spawnSync(cmd, { env, cwd, timeout: 5000 });
      const message = r.stdout.toString() + r.stderr.toString();
      expect(r.success, message).toBe(!failure);
      if (failure) expect(message).toContain(failure);
    }
    function configure(out: string) {
      return [cmake, "-B", join(out, "build"), `-DCMAKE_INSTALL_PREFIX=${out}`, "-DCMAKE_BUILD_TYPE=Release"];
    }
    const handoff = [process.execPath, "scripts/z3/handoff.ts"];
    const wrapper = ["python3", "-B", "scripts/z3/z3_cmake.py"];
    function unlock(path: string) {
      chmodSync(path, 0o700);
      for (const file of readdirSync(path, { withFileTypes: true }))
        if (file.isDirectory()) unlock(join(path, file.name));
    }
    try {
      symlinkSync(join(import.meta.dir, ".."), join(cwd, "scripts"), "dir");
      for (const sub of [
        checkout,
        cmake,
        join(from, "lib"),
        join(from, "include"),
        join(from, "build"),
        producer,
        join(consumer, "cache"),
        join(consumer, "gate-z3"),
      ])
        mkdirSync(sub, { recursive: true });
      writeFileSync(join(checkout, "CMakeLists.txt"), "project(z3)");
      writeFileSync(join(checkout, "LICENSE.txt"), "license");
      writeFileSync(join(cmake, "CMakeLists.txt"), "add_subdirectory(../z3 z3)");
      for (const args of [
        ["init", "-q"],
        ["add", "."],
        ["-c", "user.name=fixture", "-c", "user.email=fixture@example.invalid", "commit", "-qm", "fixture"],
      ])
        run(["git", "-C", checkout, ...args]);
      writeFileSync(join(from, "lib/libz3.a"), "source archive");
      writeFileSync(join(from, "include/z3.h"), "header");
      writeFileSync(join(from, "include/extra.h"), "extra");
      writeFileSync(join(from, "lib/foreign"), "excluded");
      const command = `running: cd . && cmake ${configure(from)
        .map((s) => JSON.stringify(s))
        .join(" ")}`;
      writeFileSync(join(folder, "stderr"), command);
      run([process.execPath, "scripts/z3/cache.ts", "reuse"]);
      run([...handoff, "pack"]);
      const output = readFileSync(join(producer, "output"), "utf8");
      const bytes = readFileSync(zip);
      const proof = receipt(env, Bun.SHA256.hash(bytes, "hex"));
      expect(output).toBe(`receipt=${proof}\nmode=source\n`);
      rmSync(zip);
      writeFileSync(join(producer, "output"), "");
      writeFileSync(join(from, "build/talia-prebuilt-z3"), `saved\n${from}\n`);
      writeFileSync(join(folder, "stderr"), `z3_cmake: installed the prebuilt Z3 saved into ${from}`);
      run([...handoff, "pack"]);
      expect(readFileSync(join(producer, "output"), "utf8")).toBe("mode=normal\n");
      expect(existsSync(zip)).toBe(false);

      Object.assign(env, {
        GITHUB_JOB: "hooks",
        GITHUB_OUTPUT: join(consumer, "output"),
        GITHUB_ENV: join(consumer, "env"),
        RUNNER_TEMP: consumer,
        TALIA_PREBUILT_Z3_DIR: join(consumer, "cache"),
        Z3_RECEIPT: proof,
      });
      run([...handoff, "check"]);
      expect(readFileSync(join(consumer, "output"), "utf8")).toBe("id=444\n");
      run([...handoff, "unpack"], "Expected exactly one gate-z3.zip");
      writeFileSync(download, "tampered");
      run([...handoff, "unpack"], "digest or run identity");
      writeFileSync(download, bytes);
      env.GITHUB_RUN_ATTEMPT = "2";
      run([...handoff, "unpack"], "digest or run identity");
      env.GITHUB_RUN_ATTEMPT = "1";
      // Exercise the archive allowlist even with a receipt for the altered bytes.
      const escaped = Buffer.from(bytes.toString("latin1").replaceAll("include/extra.h", "../hack/extra.h"), "latin1");
      const linked = Buffer.from(bytes);
      const central = linked.indexOf(Buffer.from("PK\x01\x02"));
      linked.writeUInt16LE(0o120777, central + 40);
      for (const bad of [escaped, linked]) {
        writeFileSync(download, bad);
        env.Z3_RECEIPT = receipt(env, Bun.SHA256.hash(bad, "hex"));
        run([...handoff, "unpack"], "unexpected Z3 archive layout");
      }
      expect(readdirSync(join(consumer, "cache"))).toEqual([]);
      expect(existsSync(join(consumer, "env"))).toBe(false);
      env.Z3_RECEIPT = proof;
      writeFileSync(download, bytes);
      run([...handoff, "unpack"]);
      run([...handoff, "unpack"], "fresh job-local");
      const exported = readFileSync(join(consumer, "env"), "utf8");
      expect(exported).toMatch(/^TALIA_GATE_Z3_KEY=[a-f0-9]{64}\n$/);
      env.TALIA_GATE_Z3_KEY = exported.trim().split("=")[1];
      run([...wrapper, ...configure(to), "-DCMAKE_CXX_FLAGS=-Dother"], "does not match");
      run([...wrapper, ...configure(to)]);
      run([...wrapper, "--build", join(to, "build"), "--target", "install"]);
      expect(readFileSync(join(to, "lib/libz3.a"), "utf8")).toBe("source archive");
      expect(readFileSync(join(to, "include/z3.h"), "utf8")).toBe("header");
      expect(existsSync(join(to, "lib/foreign"))).toBe(false);
    } finally {
      unlock(cwd);
      rmSync(cwd, { recursive: true, force: true });
    }
  },
  15000,
);
