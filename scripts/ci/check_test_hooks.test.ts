import { afterEach, beforeEach, expect, test } from "bun:test";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { checkBinary, checkSource, namedFiles, readBaseline } from "./check_test_hooks.ts";

const script = "scripts/ci/check_test_hooks.ts";
const baseline = "scripts/ci/test-hooks-baseline.txt";
let dir: string;

beforeEach(() => {
  dir = mkdtempSync(join(tmpdir(), "talia-hooks-"));
  mkdirSync(join(dir, "scripts/ci"), { recursive: true });
  copyFileSync(join(import.meta.dir, "../..", script), join(dir, script));
});

afterEach(() => rmSync(dir, { recursive: true, force: true }));

function write(path: string, data: string | Buffer) {
  mkdirSync(dirname(join(dir, path)), { recursive: true });
  writeFileSync(join(dir, path), data);
}

function run(...args: string[]) {
  return Bun.spawnSync([process.execPath, script, ...args], { cwd: dir });
}

test("only the hook module, unit tests and baseline files may name a hook", () => {
  for (const path of ["src/test_hook.rs", "src/explore/seen_disk_tests.rs", "src/tests/temp.rs", "src/a/test.rs"]) {
    write(path, "TALIA_TEST_STORAGE_FILTER_ARM");
  }
  write("src/explore/old.rs", "TALIA_TEST_LEVEL_CHUNK");
  write("src/explore/new.rs", "TALIA_TEST_SPILL_AT_STATES");
  write("src/plain.rs", "fn main() {}");
  const found = namedFiles(dir);
  expect(found).toEqual(
    new Map([
      ["src/explore/new.rs", ["TALIA_TEST_SPILL_AT_STATES"]],
      ["src/explore/old.rs", ["TALIA_TEST_LEVEL_CHUNK"]],
    ]),
  );
  const errors = checkSource(found, new Set(["src/explore/old.rs", "src/gone.rs"]));
  expect(errors).toHaveLength(2);
  expect(errors[0]).toContain("src/explore/new.rs");
  expect(errors[1]).toContain("src/gone.rs");
  expect(checkSource(found, new Set(found.keys()))).toEqual([]);
  expect(run().exitCode).toBe(1);
});

test("binary scan catches embedded names and accepts a clean program", () => {
  write("with", Buffer.from("\xff\0TALIA_TEST_SEEN_FAULT\0TALIA_TEST_SEEN_FAULT\xfe", "latin1"));
  write("without", "x\0TALIA_SOMETHING\0");
  expect(checkBinary(join(dir, "with"))).toHaveLength(1);
  expect(checkBinary(join(dir, "without"))).toEqual([]);
  const failed = run("--binary", "with");
  expect(failed.exitCode).toBe(1);
  expect(failed.stderr.toString()).toContain("holds 1 TALIA_TEST_ names: TALIA_TEST_SEEN_FAULT");
  expect(run("--binary", "without").exitCode).toBe(0);
  expect(run("--binary").exitCode).toBe(2);
});

test("updating the baseline can remove files but cannot add one", () => {
  write("src/a.rs", "TALIA_TEST_X");
  write("src/b.rs", "TALIA_TEST_Y");
  const previous = "src/a.rs\nsrc/gone.rs\n";
  write(baseline, previous);
  expect(run("--update").exitCode).toBe(1);
  expect(readFileSync(join(dir, baseline), "utf8")).toBe(previous);
  write("src/b.rs", "fn x() {}");
  expect(run("--update").exitCode).toBe(0);
  expect(readBaseline(join(dir, baseline))).toEqual(new Set(["src/a.rs"]));
  expect(run().exitCode).toBe(0);
});

test("the repository baseline matches the source", () => {
  expect(checkSource(namedFiles(), readBaseline())).toEqual([]);
});
