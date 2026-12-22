import { expect, test } from "bun:test";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { YAML } from "bun";

const root = join(import.meta.dir, "../..");
const action = YAML.parse(readFileSync(join(root, ".github/actions/setup-lean/action.yml"), "utf8")) as {
  runs: { steps: { shell: string; run: string }[] };
};
const first = action.runs.steps[0];

function run(mode: "path" | "prefix" | "install" | "failed" | "broken" | "invalid" | "missing") {
  const dir = mkdtempSync(join(tmpdir(), "lean-timeout-"));
  const prefix = join(dir, "Homebrew prefix");
  const bin = join(prefix, "libexec", "gnubin");
  const path = join(dir, "paths");
  const log = join(dir, "brew.log");
  const executable = (name: string, code: string) =>
    writeFileSync(name, "#!" + process.execPath + "\n" + code, { mode: 0o755 });
  try {
    mkdirSync(bin, { recursive: true });
    symlinkSync(process.execPath, join(dir, "bun"));
    writeFileSync(path, "");
    writeFileSync(log, "");
    const timeout = 'console.log("timeout (GNU coreutils) 9.9");';
    if (mode === "path") executable(join(dir, "timeout"), timeout);
    if (mode === "prefix") executable(join(bin, "timeout"), timeout);
    if (mode === "install") executable(join(dir, "timeout"), 'console.log("BSD timeout");');
    if (mode !== "missing") {
      executable(
        join(dir, "brew"),
        `
        import { appendFileSync, writeFileSync } from "node:fs";
        const command = process.argv.slice(2).join(" ");
        appendFileSync(process.env.LOG, command + "\\n");
        if (command === "--prefix coreutils") console.log(process.env.PREFIX);
        else if (command === "install coreutils") {
          if (process.env.MODE === "failed") process.exit(19);
          writeFileSync(process.env.FILE, "#!" + process.execPath + "\\n" +
            (process.env.MODE === "broken" ? "process.exit(1)" : ${JSON.stringify(timeout)}), {mode: 0o755});
        } else process.exit(7);
      `,
      );
    }
    expect(first.shell).toBe("bash");
    const result = spawnSync("/bin/bash", ["--noprofile", "--norc", "-eo", "pipefail", "-c", first.run], {
      cwd: root,
      env: {
        PATH: dir,
        GITHUB_PATH: path,
        LOG: log,
        MODE: mode,
        PREFIX: mode === "invalid" ? prefix + "\n/extra" : prefix,
        FILE: join(bin, "timeout"),
      },
      encoding: "utf8",
      timeout: 10000,
    });
    return {
      code: result.status,
      error: result.stderr,
      added: readFileSync(path, "utf8").replace(bin, "<bin>"),
      calls: readFileSync(log, "utf8").trim().split("\n").filter(Boolean),
    };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("the macOS Lean step keeps a working GNU timeout already on PATH", () => {
  expect(run("path")).toMatchObject({ code: 0, added: "", calls: [] });
});
test("the macOS Lean step verifies the existing Homebrew prefix without installing", () => {
  expect(run("prefix")).toMatchObject({ code: 0, added: "<bin>\n", calls: ["--prefix coreutils"] });
});
test("a non-GNU timeout triggers one installation and a fresh prefix check", () => {
  expect(run("install")).toMatchObject({
    code: 0,
    added: "<bin>\n",
    calls: ["--prefix coreutils", "install coreutils", "--prefix coreutils"],
  });
});
for (const [mode, reason, installs] of [
  ["failed", "brew install coreutils failed", 1],
  ["broken", "did not provide a working GNU timeout", 1],
  ["invalid", "Invalid Homebrew coreutils prefix", 0],
  ["missing", "Install Homebrew and coreutils", 0],
] as const) {
  test("the macOS Lean step rejects " + mode + " setup without exporting an invalid path", () => {
    const result = run(mode);
    expect(result.code).toBe(1);
    expect(result.error).toContain(reason);
    expect(result.added).toBe("");
    expect(result.calls.filter((c) => c === "install coreutils")).toHaveLength(installs);
  });
}
