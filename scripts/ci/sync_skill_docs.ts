#!/usr/bin/env bun
import { copyFileSync, mkdirSync, readFileSync, rmSync, statSync } from "node:fs";
import { dirname, join } from "node:path";

const root = join(import.meta.dir, "../..");
const mirror = "skills/talia/references/docs";

function files(dir: string) {
  if (!statSync(dir, { throwIfNoEntry: false })?.isDirectory()) return [];
  return [...new Bun.Glob("**/*").scanSync({ cwd: dir, dot: true })].sort();
}

export function expectedFiles(dir: string) {
  return ["learn", "reference"].flatMap((section) => {
    const source = join(dir, "docs", section);
    if (!statSync(source, { throwIfNoEntry: false })?.isDirectory()) {
      throw new Error(`missing source directory: ${source}`);
    }
    return files(source).map((path) => join(section, path));
  });
}

export function differences(dir: string, expected = expectedFiles(dir)) {
  const remaining = new Set(files(join(dir, mirror)));
  const problems = [];
  for (const path of expected) {
    if (!remaining.delete(path)) {
      problems.push(`missing: ${path}`);
    } else if (!readFileSync(join(dir, "docs", path)).equals(readFileSync(join(dir, mirror, path)))) {
      problems.push(`differs: ${path}`);
    }
  }
  for (const path of remaining) problems.push(`extra: ${path}`);
  return problems;
}

function main(args: string[]) {
  if (args.some((arg) => arg !== "--check")) {
    console.error("sync_skill_docs.ts [--check]");
    return args.includes("-h") || args.includes("--help") ? 0 : 2;
  }
  const expected = expectedFiles(root);
  if (args.includes("--check")) {
    const problems = differences(root, expected);
    if (problems.length) {
      for (const problem of problems) console.error(problem);
      console.error("run: bun scripts/ci/sync_skill_docs.ts");
      return 1;
    }
    console.log(`skill-docs: ok (${expected.length} files)`);
  } else {
    rmSync(join(root, mirror), { recursive: true, force: true });
    for (const path of expected) {
      const target = join(root, mirror, path);
      mkdirSync(dirname(target), { recursive: true });
      copyFileSync(join(root, "docs", path), target);
    }
    console.log(`synced ${expected.length} files into ${mirror}`);
  }
  return 0;
}

if (import.meta.main) {
  try {
    process.exitCode = main(Bun.argv.slice(2));
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  }
}
