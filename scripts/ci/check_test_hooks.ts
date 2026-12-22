#!/usr/bin/env bun
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { parseArgs } from "node:util";

const root = join(import.meta.dir, "../..");
const baselinePath = join(root, "scripts/ci/test-hooks-baseline.txt");
const unitTest = /(^|\/)(tests?|[a-z0-9_]+_tests)\.rs$|\/tests\//;

function hookNames(path: string) {
  return [...new Set(readFileSync(path, "latin1").match(/TALIA_TEST_[A-Z0-9_]+/g))].sort();
}

export function namedFiles(dir = root) {
  const found = new Map<string, string[]>();
  const files = new Bun.Glob("src/**/*.rs").scanSync({ cwd: dir, dot: true });
  for (const path of [...files].sort()) {
    if (path === "src/test_hook.rs" || unitTest.test(path)) continue;
    const names = hookNames(join(dir, path));
    if (names.length) found.set(path, names);
  }
  return found;
}

export function readBaseline(path = baselinePath) {
  if (!existsSync(path)) return new Set<string>();
  return new Set(
    readFileSync(path, "utf8")
      .split("\n")
      .filter((line) => !line.startsWith("#"))
      .map((line) => line.trim())
      .filter(Boolean),
  );
}

export function checkSource(found: Map<string, string[]>, baseline: Set<string>) {
  const errors = [];
  for (const [path, names] of found) {
    if (!baseline.has(path)) {
      errors.push(`${path}: names ${names.join(", ")}; read it with test_hook!("NAME") (src/test_hook.rs)`);
    }
  }
  for (const path of [...baseline].sort()) {
    if (!found.has(path)) {
      errors.push(`${path}: in scripts/ci/test-hooks-baseline.txt but names no hook now; remove the line`);
    }
  }
  return errors;
}

export function checkBinary(path: string) {
  const names = hookNames(path);
  return names.length ? [`${path}: holds ${names.length} TALIA_TEST_ names: ${names.slice(0, 8).join(", ")}`] : [];
}

function updateBaseline(found: Map<string, string[]>, baseline: Set<string>) {
  const additions = [...found.keys()].filter((path) => !baseline.has(path));
  if (additions.length) {
    return additions.map(
      (path) => `${path} names a hook and is not in the baseline: the baseline only shrinks; read it with test_hook!`,
    );
  }
  const header = "# Files under src/ that still read a TALIA_TEST_ variable without test_hook!.";
  writeFileSync(baselinePath, [header, ...found.keys(), ""].join("\n"));
  console.log(`test-hooks: wrote ${found.size} files (the baseline may only shrink)`);
  return [];
}

function main() {
  let values: { update?: boolean; binary?: string; help?: boolean };
  try {
    values = parseArgs({
      args: Bun.argv.slice(2),
      options: {
        update: { type: "boolean" },
        binary: { type: "string" },
        help: { type: "boolean", short: "h" },
      },
    }).values;
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    return 2;
  }
  if (values.help) {
    console.log("check_test_hooks.ts [--update | --binary PATH]");
    return 0;
  }
  let errors: string[];
  if (values.binary !== undefined) {
    errors = checkBinary(values.binary);
  } else {
    const found = namedFiles();
    const baseline = readBaseline();
    errors = values.update ? updateBaseline(found, baseline) : checkSource(found, baseline);
    if (!values.update && !errors.length) console.log(`test-hooks: ok (${found.size} files left in the baseline)`);
  }
  for (const error of errors) console.error(`test-hooks: ${error}`);
  return errors.length ? 1 : 0;
}

if (import.meta.main) process.exitCode = main();
