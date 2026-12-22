import { afterEach, beforeEach, expect, test } from "bun:test";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { differences, expectedFiles } from "./sync_skill_docs.ts";

const script = "scripts/ci/sync_skill_docs.ts";
const target = "skills/talia/references/docs";
let dir: string;

function write(path: string, data: string | Buffer) {
  mkdirSync(dirname(join(dir, path)), { recursive: true });
  writeFileSync(join(dir, path), data);
}

function run(...args: string[]) {
  return Bun.spawnSync([process.execPath, join(dir, script), ...args], {
    cwd: tmpdir(),
  });
}

beforeEach(() => {
  dir = mkdtempSync(join(tmpdir(), "talia-mirror-"));
  mkdirSync(join(dir, "scripts/ci"), { recursive: true });
  copyFileSync(join(import.meta.dir, "../..", script), join(dir, script));
  write("docs/learn/intro.md", "start");
  write("docs/reference/nested/example.bin", Buffer.from([0, 255]));
  write("docs/private.md", "outside mirror");
  write(`${target}/reference/nested/example.bin`, Buffer.from([0, 254]));
  write(`${target}/extra.md`, "obsolete");
});

afterEach(() => rmSync(dir, { recursive: true, force: true }));

test("check reports missing, changed and extra files without modifying the mirror", () => {
  expect(expectedFiles(dir)).toEqual(["learn/intro.md", "reference/nested/example.bin"]);
  const problems = ["missing: learn/intro.md", "differs: reference/nested/example.bin", "extra: extra.md"];
  expect(differences(dir)).toEqual(problems);
  const result = run("--check");
  expect(result.exitCode).toBe(1);
  expect(result.stderr.toString()).toBe(`${problems.join("\n")}\nrun: bun scripts/ci/sync_skill_docs.ts\n`);
  expect(differences(dir)).toEqual(problems);
});

test("sync replaces stale contents and preserves bytes", () => {
  expect(run().exitCode).toBe(0);
  expect(differences(dir)).toEqual([]);
  expect(readFileSync(join(dir, target, "reference/nested/example.bin"))).toEqual(Buffer.from([0, 255]));
  const check = run("--check");
  expect(check.exitCode).toBe(0);
  expect(check.stdout.toString()).toContain("ok (2 files)");
});

test("missing source directories and invalid options leave the mirror intact", () => {
  expect(run("--unknown").exitCode).toBe(2);
  rmSync(join(dir, "docs/reference"), { recursive: true });
  const result = run();
  expect(result.exitCode).toBe(1);
  expect(result.stderr.toString()).toContain("missing source directory");
  expect(readFileSync(join(dir, target, "extra.md"), "utf8")).toBe("obsolete");
});
