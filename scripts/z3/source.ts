import { execFileSync } from "node:child_process";
import { appendFileSync, existsSync, mkdtempSync, readdirSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";

const source = "vendor/z3";
const reviewed: Record<string, string> = {
  "0b6cdcdbc65da25ef0f73ac9da210574d0f66cf8": "1fb17ca2a41e8ccca3a254852fa3106a0a643f741a509b6b2e3f834f37b5a3da",
};

function download(url: string) {
  return execFileSync(
    "curl",
    [
      "-q",
      "--proto",
      "=https",
      "--proto-redir",
      "=https",
      "--fail",
      "--silent",
      "--show-error",
      "--connect-timeout",
      "5",
      "--retry",
      "2",
      "--retry-connrefused",
      "--retry-max-time",
      "15",
      "--max-time",
      "20",
      "--max-filesize",
      "67108864",
      url,
    ],
    {
      maxBuffer: 64 * 1024 ** 2,
      timeout: 25000,
      stdio: "pipe",
    },
  );
}

function git(cwd: string, ...args: string[]) {
  return execFileSync("git", ["-c", "core.hooksPath=/dev/null", ...args], {
    cwd,
    encoding: "utf8",
    timeout: 110_000,
    stdio: "pipe",
  }).trim();
}

function verify(dir: string, pin: string) {
  if (
    git(dir, "rev-parse", "--show-prefix", "HEAD") !== pin ||
    git(dir, "status", "--porcelain", "--untracked-files=all")
  )
    throw Error("The Z3 checkout must be clean and match the pinned commit");
}

function restore(root: string, pin: string, digest: string, bytes: Uint8Array) {
  if (new Bun.CryptoHasher("sha256").update(bytes).digest("hex") !== digest) throw Error("Z3 source checksum mismatch");
  const dir = mkdtempSync(join(root, "vendor/.z3-"));
  try {
    git(dir, "init", "-q");
    // actions/checkout reads each submodule origin when it removes credentials.
    const origin = git(root, "config", "--file", ".gitmodules", "--get", "submodule.vendor/z3.url");
    git(dir, "remote", "add", "origin", origin);
    // The pack contains just the pinned commit and its tree. Its parents are deliberately absent.
    writeFileSync(join(dir, ".git/shallow"), pin + "\n");
    execFileSync("git", ["index-pack", "--strict", "--stdin", "--max-input-size=67108864"], {
      cwd: dir,
      input: bytes,
      stdio: "pipe",
      timeout: 30000,
    });
    git(dir, "fsck", "--full", "--strict", "--no-reflogs", pin);
    git(dir, "checkout", "-q", "--detach", pin);
    verify(dir, pin);
    renameSync(dir, join(root, source));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

export function checkout(root: string, pins = reviewed, getPack = download) {
  const pin = git(root, "ls-tree", "HEAD", "--", source).match(/^160000 commit ([a-f0-9]{40})\tvendor\/z3$/)?.[1];
  if (!pin) throw Error("Expected a pinned vendor/z3 submodule");
  const destination = join(root, source);
  if (existsSync(destination) && readdirSync(destination).length) {
    try {
      verify(destination, pin);
      return "existing";
    } catch {
      throw Error("Refusing to replace a populated vendor/z3");
    }
  }
  git(root, "submodule", "init", "--", source);
  const digest = process.env.Z3_SOURCE_MIRROR === "false" ? undefined : pins[pin];
  if (digest && /^[a-f0-9]{64}$/.test(digest)) {
    try {
      restore(root, pin, digest, getPack(`https://z3.talia.run/${digest}.pack`));
      return "restored";
    } catch (error) {
      const reason = error instanceof Error ? error.message.split("\n")[0] : "unknown error";
      console.warn(`Z3 source restore failed (${reason}). Fetching the pinned commit.`);
    }
  }
  git(root, "submodule", "update", "--init", "--depth=1", "--", source);
  verify(destination, pin);
  return "fetched";
}

if (import.meta.main) {
  const start = performance.now();
  const result = checkout(process.cwd());
  console.log(
    `Z3 source ${result} at ${git(source, "rev-parse", "HEAD")} in ${Math.round(performance.now() - start)} ms`,
  );
  if (process.env.GITHUB_OUTPUT) appendFileSync(process.env.GITHUB_OUTPUT, `result=${result}\n`);
}
