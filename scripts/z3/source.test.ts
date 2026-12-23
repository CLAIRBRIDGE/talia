import { expect, test } from "bun:test";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { checkout } from "./source.ts";

test("verify a source pack offline and fetch the exact pin on a miss", () => {
  const root = mkdtempSync(join(tmpdir(), "z3-source-"));
  const source = join(root, "source");
  const git = (cwd: string, ...args: string[]) =>
    execFileSync(
      "git",
      ["-c", "commit.gpgSign=false", "-c", "user.name=Test", "-c", "user.email=test@example.org", ...args],
      { cwd },
    )
      .toString()
      .trim();
  const fixture = (name: string, pin: string) => {
    const repo = join(root, name);
    git(root, "init", "-q", repo);
    mkdirSync(join(repo, "vendor/z3"), { recursive: true });
    writeFileSync(
      join(repo, ".gitmodules"),
      '[submodule "vendor/z3"]\n path = vendor/z3\n url = ' + pathToFileURL(source).href + "\n",
    );
    git(repo, "add", ".gitmodules");
    git(repo, "update-index", "--add", "--cacheinfo", "160000", pin, "vendor/z3");
    git(repo, "commit", "-qm", "pin");
    return repo;
  };
  const commit = (content: string) => {
    writeFileSync(join(source, "CMakeLists.txt"), content);
    git(source, "add", ".");
    git(source, "commit", "-qm", content);
    return git(source, "rev-parse", "HEAD");
  };
  const old = process.env.GIT_ALLOW_PROTOCOL;
  try {
    process.env.GIT_ALLOW_PROTOCOL = "file";
    git(root, "init", "-q", source);
    commit("old");
    const pin = commit("expected");
    const objects = git(source, "rev-list", "--objects", "--no-object-names", "--max-count=1", "HEAD");
    const pack = execFileSync("git", ["pack-objects", "--stdout"], { cwd: source, input: objects + "\n" });
    const digest = new Bun.CryptoHasher("sha256").update(pack).digest("hex");
    const pins = { [pin]: digest };
    const next = commit("next");
    commit("tip");
    renameSync(source, source + ".offline");
    const warm = fixture("warm", pin);
    let url = "";
    expect(
      checkout(warm, pins, (requested) => {
        url = requested;
        return pack;
      }),
    ).toBe("restored");
    expect(url).toBe(`https://z3.talia.run/${digest}.pack`);
    const sub = join(warm, "vendor/z3");
    expect(git(sub, "remote", "get-url", "origin")).toBe(pathToFileURL(source).href);
    expect(
      git(
        warm,
        "submodule",
        "foreach",
        "--recursive",
        "git",
        "config",
        "--local",
        "--show-origin",
        "--name-only",
        "--get-regexp",
        "remote.origin.url",
      ),
    ).toContain("remote.origin.url");
    expect(git(sub, "rev-parse", "HEAD")).toBe(pin);
    expect(git(sub, "rev-list", "--count", "HEAD")).toBe("1");
    expect(git(warm, "status", "--porcelain", "--ignore-submodules=none")).toBe("");
    expect(readFileSync(join(sub, "CMakeLists.txt"), "utf8")).toBe("expected");
    expect(checkout(warm, pins)).toBe("existing");
    writeFileSync(join(sub, "local"), "preserve");
    expect(() => checkout(warm)).toThrow("populated");
    expect(readFileSync(join(sub, "local"), "utf8")).toBe("preserve");
    renameSync(source + ".offline", source);
    let mirrorCalls = 0;
    const forkRepo = fixture("fork", pin);
    const oldMirror = process.env.Z3_SOURCE_MIRROR;
    try {
      process.env.Z3_SOURCE_MIRROR = "false";
      expect(
        checkout(forkRepo, pins, () => {
          mirrorCalls++;
          return pack;
        }),
      ).toBe("fetched");
    } finally {
      if (oldMirror === undefined) delete process.env.Z3_SOURCE_MIRROR;
      else process.env.Z3_SOURCE_MIRROR = oldMirror;
    }
    expect(mirrorCalls).toBe(0);
    expect(git(join(forkRepo, "vendor/z3"), "rev-parse", "HEAD")).toBe(pin);
    let calls = 0;
    const cold = fixture("cold", next);
    expect(
      checkout(cold, pins, () => {
        calls++;
        return pack;
      }),
    ).toBe("fetched");
    expect(calls).toBe(0);
    expect(git(join(cold, "vendor/z3"), "rev-parse", "HEAD")).toBe(next);
    expect(git(join(cold, "vendor/z3"), "rev-parse", "--is-shallow-repository")).toBe("true");
    expect(git(join(cold, "vendor/z3"), "rev-list", "--count", "HEAD")).toBe("1");
    const mismatch = fixture("digest", pin);
    expect(checkout(mismatch, { [pin]: "0".repeat(64) }, () => pack)).toBe("fetched");
    for (const [name, rev, get] of [
      ["wrong-pin", next, () => pack],
      ["bad-checksum", pin, () => pack.subarray(0, 42)],
      [
        "unavailable",
        pin,
        () => {
          throw Error("offline");
        },
      ],
    ] as const) {
      const repo = fixture(name, rev);
      expect(checkout(repo, { [rev]: digest }, get)).toBe("fetched");
      expect(git(join(repo, "vendor/z3"), "rev-parse", "HEAD")).toBe(rev);
      expect(git(repo, "status", "--porcelain", "--ignore-submodules=none")).toBe("");
    }
  } finally {
    if (old === undefined) delete process.env.GIT_ALLOW_PROTOCOL;
    else process.env.GIT_ALLOW_PROTOCOL = old;
    rmSync(root, { recursive: true, force: true });
  }
});
