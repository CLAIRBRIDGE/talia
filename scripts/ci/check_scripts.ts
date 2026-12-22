import { execFileSync } from "node:child_process";
import { existsSync } from "node:fs";
import { join } from "node:path";

const root = join(import.meta.dir, "../..");

export function checkScripts(base: string, target: "HEAD" | "worktree", cwd = root) {
  const git = (...args: string[]) => execFileSync("git", args, { cwd, encoding: "utf8" });
  const before = git("rev-parse", "--verify", "--end-of-options", base + "^{commit}").trim();
  const revisions = target === "HEAD" ? [before, "HEAD"] : [before];
  const added = git("diff", "--name-only", "--diff-filter=A", "--find-renames", "-z", ...revisions, "--", "*.py");
  const untracked = target === "worktree" ? git("ls-files", "--others", "--exclude-standard", "-z", "--", "*.py") : "";
  const scripts = (added + untracked)
    .split("\0")
    .filter(
      (path) =>
        path && (/^[^/]+\.py$/.test(path) || /^(\.github|tests|tools)\//.test(path) || /(^|\/)scripts\//.test(path)),
    );
  if (scripts.length) {
    throw Error("Use TypeScript on Bun for new tools and tests (scripts/README.md):\n" + scripts.join("\n"));
  }
}

if (import.meta.main) {
  if (!existsSync(join(root, ".git"))) {
    console.log("No Git history in this export. Skipping the new script check.");
  } else {
    try {
      checkScripts(Bun.argv[2] ?? "HEAD", "worktree");
    } catch (error) {
      console.error(error instanceof Error ? error.message : String(error));
      process.exitCode = 1;
    }
  }
}
