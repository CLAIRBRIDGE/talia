import { expect } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { joinUnits, ROOT, readRules, select, TOOL_TESTS, testCommands } from "../select_tests.ts";

const read = (file: string) => readFileSync(join(ROOT, file), "utf8");
const rules = readRules();
const selected = (...paths: string[]) => select(paths, rules);
const joined = (...paths: string[]) => joinUnits(select(paths, rules, true));
const commands = (units: string[]) => Object.fromEntries(testCommands(units));
const toolFilter = (units: string[]) => commands(units)[TOOL_TESTS].at(-1) ?? "";
const cli = (args: string[], env: Record<string, string> = {}) =>
  Bun.spawnSync([process.execPath, "scripts/testing/select_tests.ts", ...args], {
    cwd: ROOT,
    env: { ...process.env, GITHUB_STEP_SUMMARY: "", ...env },
  });
function includes(values: string | readonly string[] | undefined | null, ...names: string[]) {
  if (values == null) throw Error("Expected a value to check for " + names.join(", "));
  for (const name of names) expect(values).toContain(name);
}
function excludes(values: string | readonly string[] | undefined | null, ...names: string[]) {
  if (values == null) throw Error("Expected a value to check for " + names.join(", "));
  for (const name of names) expect(values).not.toContain(name);
}
function fixture(files: Record<string, string>, fn: (root: string) => void) {
  const root = mkdtempSync(join(tmpdir(), "select-tests-"));
  try {
    for (const [name, text] of Object.entries(files)) {
      const path = join(root, name);
      mkdirSync(dirname(path), { recursive: true });
      writeFileSync(path, text, { mode: 0o700 });
    }
    return fn(root);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

export { cli, commands, excludes, fixture, includes, joined, read, rules, selected, toolFilter };
