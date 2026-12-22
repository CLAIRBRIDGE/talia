import { expect, test } from "bun:test";
import { execFileSync, spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { checkScripts } from "./check_scripts.ts";

function checkout() {
  const cwd = mkdtempSync(join(tmpdir(), "script-policy-"));
  const env = { PATH: process.env.PATH, HOME: cwd, GIT_CONFIG_NOSYSTEM: "1" };
  const git = (...args: string[]) => execFileSync("git", args, { cwd, env, encoding: "utf8" }).trim();
  const write = (path: string, value = path) => {
    mkdirSync(dirname(join(cwd, path)), { recursive: true });
    writeFileSync(join(cwd, path), value);
  };
  const commit = () => {
    git("add", ".");
    git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "test");
    return git("rev-parse", "HEAD");
  };
  git("init", "-q");
  write(".gitignore", "/scripts/node_modules/");
  write("scripts/build/old.py");
  write("scripts/release/old.py");
  write("tests/python/test_old.py");
  const base = commit();
  return { cwd, env, base, git, write, commit, close: () => rmSync(cwd, { recursive: true, force: true }) };
}

test("existing Python tools can be fixed, moved or removed during a TypeScript migration", () => {
  const repo = checkout();
  try {
    repo.write("scripts/build/old.py", "updated");
    repo.git("mv", "scripts/release/old.py", "scripts/release/moved.py");
    repo.git("rm", "-q", "tests/python/test_old.py");
    repo.write("scripts/build/next.test.ts");
    repo.write("scripts/node_modules/package/example.py");
    repo.write("examples/fixture.py");
    checkScripts(repo.base, "worktree", repo.cwd);
    repo.commit();
    checkScripts(repo.base, "HEAD", repo.cwd);
  } finally {
    repo.close();
  }
});

test("local checks name staged and untracked tools, including paths with spaces", () => {
  const repo = checkout();
  try {
    const paths = [
      "setup.py",
      "scripts/new tool.py",
      "tools/a/b.py",
      ".github/helper.py",
      "tests/python/test_new.py",
      "site/scripts/build.py",
    ];
    for (const path of paths) repo.write(path);
    repo.git("add", paths[0]);
    for (const path of paths) expect(() => checkScripts(repo.base, "worktree", repo.cwd)).toThrow(path);
    checkScripts(repo.base, "HEAD", repo.cwd);
  } finally {
    repo.close();
  }
});

test("the PR planner rejects a new Python script even when the directory has a catch-all selector rule", () => {
  const repo = checkout();
  try {
    repo.write("scripts/ci/extra.py");
    repo.commit();
    const result = spawnSync(process.execPath, [resolve("scripts/ci/plan.ts")], {
      cwd: repo.cwd,
      encoding: "utf8",
      env: {
        ...repo.env,
        GIT_DIR: join(repo.cwd, ".git"),
        GIT_WORK_TREE: repo.cwd,
        GITHUB_EVENT_NAME: "pull_request",
        PR_BASE: repo.base,
      },
    });
    expect(result.status).toBe(1);
    expect(result.stderr).toContain("TypeScript on Bun");
    expect(result.stderr).toContain("scripts/ci/extra.py");
    expect(result.stdout).toBe("");
  } finally {
    repo.close();
  }
});
