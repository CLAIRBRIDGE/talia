import { spawnSync } from "node:child_process";
import { join } from "node:path";

// Both release conformance and the local just recipe run these checks.
const root = join(import.meta.dir, "../..");

function bun(args: string[], cwd = root) {
  const child = spawnSync("bun", args, { cwd, stdio: "inherit" });
  if (child.error) throw child.error;
  if (child.status !== 0) process.exit(child.status ?? 1);
}

if (import.meta.main) {
  bun(["scripts/ci/check_scripts.ts"]);
  bun(["scripts/ci/sync_skill_docs.ts", "--check"]);
  bun(["install", "--frozen-lockfile", "--ignore-scripts"], join(root, "scripts"));
  bun(["run", "--cwd", "scripts", "check"]);
}
