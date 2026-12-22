import { expect, test } from "bun:test";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { hookOnlyFilter, type Listing } from "./hook_only_filter.ts";

function listing(suites: Record<string, string[]>): Listing {
  const binaries: Listing["rust-suites"] = {};
  for (const [binary, names] of Object.entries(suites)) {
    binaries[binary] = {
      testcases: Object.fromEntries(names.map((name) => [name, { ignored: false }])),
    };
  }
  return { "rust-suites": binaries };
}

test("the nextest expression selects exactly the added tests in sorted order", () => {
  const defaults = listing({
    "talia::it": ["cli::plain", "check::both"],
    talia: ["explore::unit"],
    "talia::bin/talia": ["main"],
  });
  const featured = listing({
    "talia::it": ["cli::plain", "check::both", "cli::stops::hook_a", "check::hook_b"],
    talia: ["explore::unit", "explore::hook_c"],
    "talia::bin/talia": ["main"],
  });
  expect(hookOnlyFilter(defaults, featured)).toBe(
    "(binary_id(=talia) & (test(=explore::hook_c))) | " +
      "(binary_id(=talia::it) & (test(=check::hook_b) | test(=cli::stops::hook_a)))",
  );
});

test("the same test name in a different binary is distinct", () => {
  expect(hookOnlyFilter(listing({ a: ["same"] }), listing({ a: ["same"], b: ["same"] }))).toBe(
    "(binary_id(=b) & (test(=same)))",
  );
});

test("no added tests select nothing", () => {
  expect(hookOnlyFilter(listing({ a: ["test"] }), listing({}))).toBe("none()");
});

test("reject names that nextest cannot represent", () => {
  expect(() => hookOnlyFilter(listing({}), listing({ a: ["a name"] }))).toThrow("cannot name");
});

test("the CLI requires two readable, valid listings and prints only the filter", () => {
  const dir = mkdtempSync(join(tmpdir(), "talia-filter-"));
  const script = join(import.meta.dir, "./hook_only_filter.ts");
  const run = (...args: string[]) => Bun.spawnSync([process.execPath, script, ...args], { cwd: dir });
  try {
    expect(run().exitCode).toBe(2);
    writeFileSync(join(dir, "default.json"), JSON.stringify(listing({})));
    writeFileSync(join(dir, "featured.json"), "{");
    const failed = run("default.json", "featured.json");
    expect(failed.exitCode).toBe(1);
    expect(failed.stdout.length).toBe(0);
    writeFileSync(join(dir, "featured.json"), JSON.stringify(listing({ a: ["test"] })));
    const result = run("default.json", "featured.json");
    expect(result.exitCode).toBe(0);
    expect(result.stdout.toString()).toBe("(binary_id(=a) & (test(=test)))\n");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
