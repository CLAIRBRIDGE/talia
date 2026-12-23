import { expect, test } from "bun:test";
import {
  copyFileSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const entry = "scripts/ci/test_scripts.ts";

test("the local recipe delegates to the same entry point as conformance", () => {
  const recipe = readFileSync(join(import.meta.dir, "../../justfile"), "utf8").split("test-ci-scripts:\n")[1];
  expect(recipe.split("\n\n")[0].trim()).toBe(`bun ${entry}`);
});

const commands = [
  "scripts/ci/check_scripts.ts",
  "scripts/ci/sync_skill_docs.ts --check",
  "install --frozen-lockfile --ignore-scripts",
  "run --cwd scripts check",
];

test.each(["", ...commands])("CI checks run without just and stop on the first failure (%s)", (fail) => {
  const root = realpathSync(mkdtempSync(join(tmpdir(), "ci checks ")));
  try {
    const log = join(root, "calls");
    mkdirSync(join(root, "scripts/ci"), { recursive: true });
    copyFileSync(join(import.meta.dir, "test_scripts.ts"), join(root, entry));
    const fixture = join(root, "fixture.ts");
    writeFileSync(
      fixture,
      `#!${process.execPath}
import { appendFileSync } from "node:fs";
const args = process.argv.slice(2).join(" ");
appendFileSync(process.env.LOG!, process.cwd() + "|" + args + "\\n");
if (args === process.env.FAIL) process.exit(19);
`,
      { mode: 0o755 },
    );
    symlinkSync(fixture, join(root, "bun"));
    const result = Bun.spawnSync([process.execPath, "--no-env-file", join(root, entry)], {
      cwd: tmpdir(),
      env: { PATH: root, LOG: log, FAIL: fail },
    });
    expect(result.exitCode).toBe(fail ? 19 : 0);
    const calls = commands.map((args) => `${args.startsWith("install ") ? join(root, "scripts") : root}|${args}`);
    expect(readFileSync(log, "utf8").trimEnd().split("\n")).toEqual(
      fail ? calls.slice(0, commands.indexOf(fail) + 1) : calls,
    );
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});
