import { spawnSync } from "node:child_process";
import { appendFileSync } from "node:fs";
import { isAbsolute, join } from "node:path";

function gnuTimeout(path: string | null): boolean {
  if (!path) return false;
  const version = spawnSync(path, ["--version"], { encoding: "utf8", timeout: 5000 });
  return version.status === 0 && version.stdout.startsWith("timeout (GNU coreutils)");
}

function coreutilsPath(brew: string): string | undefined {
  const query = spawnSync(brew, ["--prefix", "coreutils"], { encoding: "utf8", timeout: 30000 });
  if (query.status !== 0) return;
  const prefix = query.stdout.trim();
  if (!isAbsolute(prefix) || /[\r\n\0]/.test(prefix)) throw Error("Invalid Homebrew coreutils prefix");
  const bin = join(prefix, "libexec", "gnubin");
  return gnuTimeout(join(bin, "timeout")) ? bin : undefined;
}

function prepare() {
  if (gnuTimeout(Bun.which("timeout"))) return;
  const brew = Bun.which("brew");
  if (!brew) throw Error("The macOS Lean build needs GNU timeout. Install Homebrew and coreutils.");
  const path = process.env.GITHUB_PATH;
  if (!path) throw Error("GITHUB_PATH is required to expose GNU timeout to the Lean build");
  let bin = coreutilsPath(brew);
  if (!bin) {
    const install = spawnSync(brew, ["install", "coreutils"], { stdio: "inherit" });
    if (install.status !== 0) throw Error("brew install coreutils failed. The Lean build needs GNU timeout.");
    bin = coreutilsPath(brew);
  }
  if (!bin) throw Error("Homebrew coreutils did not provide a working GNU timeout for the Lean build");
  appendFileSync(path, bin + "\n");
}

if (import.meta.main) prepare();
