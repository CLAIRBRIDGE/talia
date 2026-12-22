import { appendFileSync, copyFileSync, lstatSync, mkdtempSync, readdirSync } from "node:fs";
import { join } from "node:path";

// Traces can contain fixture request bodies. Only private, same-repository runs collect them.
export function collect(results: string, temp: string) {
  if (!lstatSync(results, { throwIfNoEntry: false })?.isDirectory()) return;
  let directory: string | undefined;
  let remaining = 32 * 1024 * 1024;
  let count = 0;
  for (const test of readdirSync(results, { withFileTypes: true })) {
    if (!test.isDirectory()) continue;
    const from = join(results, test.name);
    for (const file of readdirSync(from, { withFileTypes: true })) {
      if (!file.isFile() || !/^(?:trace\.zip|test-failed-\d+\.png)$/.test(file.name)) continue;
      const source = join(from, file.name);
      const { size } = lstatSync(source);
      if (!size || size > remaining) continue;
      directory ??= mkdtempSync(join(temp, "workbench-failures-"));
      copyFileSync(source, join(directory, count + "-" + test.name.slice(0, 100) + "-" + file.name));
      remaining -= size;
      if (++count >= 10) return directory;
    }
  }
  return directory;
}

if (import.meta.main) {
  const { RUNNER_TEMP, GITHUB_OUTPUT } = process.env;
  if (!RUNNER_TEMP || !GITHUB_OUTPUT) throw Error("Missing runner paths");
  const directory = collect("serve-ui/test-results", RUNNER_TEMP);
  if (directory) appendFileSync(GITHUB_OUTPUT, "directory=" + directory + "\n");
}
