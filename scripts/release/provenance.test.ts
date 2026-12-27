import { afterEach, beforeEach, describe, expect, test } from "bun:test";
import { execFileSync } from "node:child_process";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { homedir, hostname, tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import {
  COMMANDS,
  checkSupplement,
  isCarryForwardAllowed,
  NAMESPACE,
  PLATFORMS,
  type Platform,
  payload,
  planScopedDelta,
  RECEIPT,
  report,
  SCOPED_RELEASE_SCHEMA,
  SIGNERS,
  SUPPLEMENT,
  type Subsystem,
  scopedReport,
  sign,
  source,
  subsystemFilter,
  treeHash,
  verify,
} from "./provenance.ts";

const root = join(import.meta.dir, "../..");
const principal = "owner@example.org";
const read = (file: string) => readFileSync(file, "utf8");

test("the release procedure quotes the fixed commands of each tier", () => {
  const page = read(join(root, "docs/reference/release-procedure.md"));
  for (const [tier, commands] of Object.entries(COMMANDS)) {
    const rows = page.split("\n").filter((line) => line.startsWith(`| \`${tier}\` |`));
    expect(rows).toHaveLength(1);
    expect(Array.from(rows[0].split(" | ")[1].matchAll(/`([^`]+)`/g), (match) => match[1])).toEqual([...commands]);
  }
});

test("allowed signers contain only principal, namespace, key type and key", () => {
  const lines = read(join(root, SIGNERS)).trimEnd().split("\n");
  for (const line of lines) {
    const fields = line.split(/\s+/);
    expect(fields).toHaveLength(4);
    expect(fields[1]).toBe(`namespaces="${NAMESPACE}"`);
    expect(fields[2]).toStartWith("ssh-");
  }
});

test("the v1 payload is sorted compact ASCII JSON without the signature and with one trailing newline", () => {
  const value = {
    signature: "omitted",
    date: "雪😀",
    commands: ["x", "y"],
    base: "abc",
  };
  expect(payload(value).toString()).toBe('{"base":"abc","commands":["x","y"],"date":"\\u96ea\\ud83d\\ude00"}\n');
});

describe("provenance receipts", () => {
  let folder: string;
  let repo: string;
  let base: string;
  let key: string;
  let signers: string;
  const git = (...args: string[]) =>
    execFileSync("git", args, {
      cwd: repo,
      env: { PATH: process.env.PATH, HOME: folder, GIT_CONFIG_NOSYSTEM: "1" },
      encoding: "utf8",
    }).trim();
  const write = (file: string, text: string) => writeFileSync(join(repo, file), text);
  const commit = (message: string) => {
    git("add", "-A");
    git("commit", "-q", "--allow-empty", "-m", message);
    return git("rev-parse", "HEAD");
  };
  const commitSigners = (...files: string[]) => {
    write(SIGNERS, files.map(read).join(""));
    return commit("signers");
  };
  const makeKey = (name: string) => {
    const key = join(folder, name);
    execFileSync("ssh-keygen", ["-q", "-t", "ed25519", "-N", "", "-C", "", "-f", key], { cwd: folder });
    const [kind, data] = read(`${key}.pub`).split(/\s+/);
    const signers = join(folder, `${name}.signers`);
    writeFileSync(signers, `${principal} namespaces="${NAMESPACE}" ${kind} ${data}\n`);
    return { key, signers };
  };
  const profile = () => {
    const file = join(folder, "profile.json");
    writeFileSync(
      file,
      JSON.stringify({
        format: 1,
        profile: "release-supplement",
        passed: true,
        inputs_unchanged: true,
        host: { system: "Linux", machine: "x86_64" },
        unrun: [],
        steps: SUPPLEMENT.map((name) => ({ name, returncode: 0 })),
      }),
    );
    return file;
  };
  const releaseFiles = () => {
    const revision = source(repo);
    const files: Partial<Record<Platform, string>> = {};
    for (const [i, platform] of PLATFORMS.entries()) {
      const evidence =
        platform === "linux-x64"
          ? { profileSha256: checkSupplement(profile(), platform) }
          : {
              run: "https://github.com/CLAIRBRIDGE/talia/actions/runs/123/attempts/1",
              releaseArchive: i + "1",
              hooksArchive: i + "2",
              supplement: i + "3",
              releaseTests: "100",
              hooksTests: "4",
            };
      const file = join(folder, platform + ".json");
      writeFileSync(file, JSON.stringify(report(platform, revision, evidence)));
      files[platform] = file;
    }
    return files;
  };
  const signRelease = (reports = releaseFiles(), signingKey = key) =>
    sign(repo, { tier: "release", key: signingKey, reports });
  const signJoin = (from = base, signingKey = key) => sign(repo, { tier: "join", base: from, key: signingKey });
  const check = (allowedSigners = signers) => verify(repo, { minTier: "join", allowedSigners });
  const resign = (receipt: object, namespace = NAMESPACE) => {
    const signature = execFileSync("ssh-keygen", ["-Y", "sign", "-f", key, "-n", namespace, "-q"], {
      cwd: folder,
      input: payload(receipt),
      encoding: "utf8",
    });
    write(RECEIPT, JSON.stringify({ ...receipt, signature }));
    commit("receipt");
  };
  const cli = (...args: string[]) =>
    Bun.spawnSync([process.execPath, join(import.meta.dir, "provenance.ts"), "--repo", repo, ...args], {
      cwd: folder,
      env: { PATH: process.env.PATH, HOME: folder, GIT_CONFIG_NOSYSTEM: "1" },
    });

  beforeEach(() => {
    folder = mkdtempSync(join(tmpdir(), "talia-receipt-test-"));
    repo = join(folder, "repo");
    mkdirSync(repo);
    git("init", "-q", "-b", "main");
    git("config", "user.name", "Test");
    git("config", "user.email", "test@example.org");
    git("config", "commit.gpgsign", "false");
    write(".gitignore", "ignored.txt\n");
    write("a.txt", "a\n");
    mkdirSync(join(repo, ".github"));
    commit("first");
    write("b.txt", "b\n");
    base = commit("second");
    ({ key, signers } = makeKey("owner"));
  });
  afterEach(() => rmSync(folder, { recursive: true, force: true }));

  test("editing, adding or removing a tracked file changes the tree hash", () => {
    const before = treeHash(repo);
    write("a.txt", "changed\n");
    commit("change");
    const changed = treeHash(repo);
    expect(changed).not.toBe(before);
    write("c.txt", "new\n");
    commit("add");
    const added = treeHash(repo);
    expect(added).not.toBe(changed);
    git("rm", "-q", "b.txt");
    commit("remove");
    expect(treeHash(repo)).not.toBe(added);
  });

  test("adding, changing or removing the receipt preserves the original Git tree hash", () => {
    const before = treeHash(repo);
    expect(before).toBe(git("rev-parse", "HEAD^{tree}"));
    for (const text of ["{}\n", '{"changed":1}\n']) {
      write(RECEIPT, text);
      commit("receipt");
      expect(treeHash(repo)).toBe(before);
    }
    git("rm", "-q", RECEIPT);
    commit("no receipt");
    expect(treeHash(repo)).toBe(before);
  });

  test("untracked files, ignored files and worktree edits leave the tree hash unchanged", () => {
    const before = treeHash(repo);
    write("untracked.txt", "u\n");
    write("ignored.txt", "i\n");
    write("a.txt", "edited\n");
    expect(treeHash(repo)).toBe(before);
  });

  test("the temporary index leaves the user's index and worktree intact", () => {
    write("a.txt", "staged\n");
    git("add", "a.txt");
    const status = git("status", "--porcelain");
    const index = join(repo, ".git/index");
    const before = readFileSync(index);
    treeHash(repo);
    expect(readFileSync(index)).toEqual(before);
    expect(git("status", "--porcelain")).toBe(status);
  });

  test("a fresh clone and a linked worktree give the same tree hash", () => {
    write(RECEIPT, "{}\n");
    commit("receipt");
    const clone = join(folder, "clone");
    git("clone", "-q", repo, clone);
    const worktree = join(folder, "worktree");
    git("worktree", "add", "-q", "--detach", worktree, "HEAD");
    expect(treeHash(clone)).toBe(treeHash(repo));
    expect(treeHash(worktree)).toBe(treeHash(repo));
  });

  test("a shallow detached result checkout retains an uninitialized submodule and ignores only the receipt", () => {
    write(".gitmodules", '[submodule "vendor/z3"]\npath = vendor/z3\nurl = ./z3\n');
    git("update-index", "--add", "--cacheinfo", `160000,${base},vendor/z3`);
    git("add", ".gitmodules");
    git("commit", "-q", "-m", "vendor fixture");
    const tree = git("rev-parse", "HEAD^{tree}");
    write(RECEIPT, "{}\n");
    git("add", RECEIPT);
    git("commit", "-q", "-m", "receipt");
    const commitID = git("rev-parse", "HEAD");
    const runner = join(folder, "runner");
    git(
      "-c",
      "protocol.file.allow=always",
      "clone",
      "-q",
      "--depth=1",
      "--no-recurse-submodules",
      pathToFileURL(repo).href,
      runner,
    );
    git("-C", runner, "checkout", "-q", "--detach", commitID);
    expect(git("-C", runner, "rev-list", "HEAD", "--count")).toBe("1");
    const index = join(runner, ".git/index");
    const original = readFileSync(index);
    expect(source(runner)).toEqual({ tree, commit: commitID });
    expect(readFileSync(index)).toEqual(original);
    expect(git("-C", runner, "status", "--porcelain")).toBe("");
  });

  test("the tree hash is of the named commit", () => {
    const first = treeHash(repo, base);
    write("a.txt", "later\n");
    commit("later");
    expect(treeHash(repo, base)).toBe(first);
    expect(treeHash(repo, "HEAD")).not.toBe(first);
  });

  test("signing rejects dirty and untracked files but permits ignored files and the receipt", () => {
    commit("third");
    write("a.txt", "edited\n");
    expect(() => signJoin()).toThrow("has changes");
    git("checkout", "-q", "--", "a.txt");
    write("untracked.txt", "u\n");
    expect(() => signJoin()).toThrow("has changes");
    rmSync(join(repo, "untracked.txt"));
    write("ignored.txt", "i\n");
    signJoin();
    signJoin();
  });

  test("join needs a base that is a strict ancestor", () => {
    commit("third");
    expect(() => sign(repo, { tier: "join", key })).toThrow("needs --base");
    expect(() => signJoin("HEAD")).toThrow("is the signed commit");
    git("checkout", "-q", "-b", "side", base);
    write("side.txt", "s\n");
    const side = commit("side");
    git("checkout", "-q", "main");
    expect(() => signJoin(side)).toThrow("not an ancestor");
  });

  test("release takes no base", () => {
    expect(() => sign(repo, { tier: "release", key, base })).toThrow("has no base");
    expect(signRelease().base).toBeUndefined();
  });

  test("a valid join receipt names its base and signer", () => {
    const head = commit("third");
    const receipt = signJoin();
    commit("receipt");
    expect(receipt.base).toBe(base);
    expect(receipt.commands).toEqual(COMMANDS.join);
    expect(read(join(repo, RECEIPT))).toBe(`${JSON.stringify(receipt, Object.keys(receipt).sort(), 2)}\n`);
    expect(check()).toBe(
      `valid: tier join, tree ${receipt.tree}, made on ${head}, base ${base}, ${receipt.date}, signed by ${principal}`,
    );
  });

  test("release covers both tiers", () => {
    signRelease();
    commit("receipt");
    for (const minTier of ["release", "join"] as const) {
      expect(verify(repo, { minTier, allowedSigners: signers })).toContain("tier release");
    }
  });

  test("join must cover the event base and the built tree", () => {
    const before = commitSigners(signers);
    const verifyEvent = () => verify(repo, { minTier: "join", signersFrom: before, joinBase: before });
    write("a.txt", "first change\n");
    const partial = commit("first change");
    write("b.txt", "second change\n");
    commit("second change");
    signJoin(partial);
    commit("partial receipt");
    expect(verifyEvent).toThrow("differs from the comparison base");
    signJoin(before);
    commit("complete receipt");
    commit("same tree");
    expect(verifyEvent()).toContain("tier join");
    write("c.txt", "new base content\n");
    commit("changed tree");
    expect(verifyEvent).toThrow("is not the tree");
  });

  test("release covers the whole tree without a join base", () => {
    const before = commitSigners(signers);
    signRelease();
    commit("receipt");
    expect(verify(repo, { minTier: "join", signersFrom: before, joinBase: before })).toContain("tier release");
  });

  test("release signing requires three named reports and the matching local profile", () => {
    const files = releaseFiles();
    expect(() => sign(repo, { tier: "release", key })).toThrow("--linux-x64");
    expect(() => signRelease({ ...files, "macos-arm64": undefined })).toThrow("--macos-arm64");
    expect(() => signRelease({ ...files, "macos-arm64": files["linux-arm64"] })).toThrow("Wrong macos-arm64");
    const file = join(folder, "profile.json");
    writeFileSync(file, read(file) + "\n");
    expect(() => signRelease(files)).toThrow("differs from profile");
    expect(cli("sign", "release", "--linux-x64", "a", "--linux-x64", "b").exitCode).toBe(2);
    write("b.txt", "changed\n");
    commit("change");
    expect(() => signRelease(files)).toThrow("tree");
  });

  test("release rejects missing, diagnostic, failed or reused platform results even when signed", () => {
    const receipt = signRelease();
    const [local, linux, mac] = receipt.platforms ?? [];
    const invalid = [
      [local, linux],
      [local, linux, linux],
      [local, linux, mac, mac],
      [local, linux, { ...mac, status: "skipped" }],
      [local, { ...linux, status: "failed" }, mac],
      [local, { ...linux, tree: "a".repeat(40) }, mac],
      [local, { ...linux, target: mac.target }, mac],
      [local, { ...linux, suite: ["focused"] }, mac],
      [{ ...local, suite: COMMANDS.release.filter((cmd) => cmd !== "just test-storage") }, linux, mac],
      [local, linux, { ...mac, evidence: linux.evidence }],
      [local, linux, { ...mac, evidence: { ...mac.evidence, run: "https://example.org" } }],
      [
        local,
        linux,
        { ...mac, evidence: { ...mac.evidence, run: "https://github.com/example/talia/actions/runs/123/attempts/1" } },
      ],
      [local, linux, { ...mac, evidence: { ...mac.evidence, releaseTests: "0" } }],
    ];
    for (const platforms of invalid) {
      resign({ ...receipt, platforms });
      expect(() => check()).toThrow();
    }
    const old = { ...receipt, schema: "talia-provenance-v1" };
    delete old.platforms;
    resign(old);
    expect(() => check()).toThrow("schema");
  });

  test("nested evidence and trust are checked independently of source verification", () => {
    const stranger = makeKey("stranger");
    signRelease(releaseFiles(), stranger.key);
    commit("untrusted");
    expect(() => check()).toThrow("not by a key");
    const receipt = signRelease();
    const [local, linux, mac] = receipt.platforms ?? [];
    write(
      RECEIPT,
      JSON.stringify({
        ...receipt,
        platforms: [local, linux, { ...mac, evidence: { ...mac.evidence, supplement: "555" } }],
      }),
    );
    commit("tamper");
    expect(() => check()).toThrow("does not verify");
  });

  test("a standalone trusted verifier accepts three matching reports across unrelated histories", () => {
    const files = releaseFiles();
    const root = git("commit-tree", git("rev-parse", "HEAD^{tree}"), "-m", "clean history");
    git("checkout", "-q", "--detach", root);
    expect(
      cli("sign", "release", "--key", key, ...PLATFORMS.flatMap((name) => ["--" + name, files[name] ?? ""])).exitCode,
    ).toBe(0);
    commit("receipt");
    const script = join(folder, "trusted.ts");
    copyFileSync(join(import.meta.dir, "provenance.ts"), script);
    const result = Bun.spawnSync(
      [
        process.execPath,
        "--no-env-file",
        script,
        "--repo",
        repo,
        "verify",
        "--min-tier",
        "release",
        "--require-platforms",
        "--allowed-signers",
        signers,
      ],
      { cwd: folder },
    );
    expect(result.stdout.toString()).toContain("valid: tier release");
    expect(result.exitCode).toBe(0);
  });

  test("join cannot satisfy release", () => {
    commit("third");
    signJoin();
    commit("receipt");
    expect(() => verify(repo, { minTier: "release", allowedSigners: signers })).toThrow("but release is required");
  });

  test("a key outside the signers file is rejected", () => {
    const stranger = makeKey("stranger");
    commit("third");
    signJoin(base, stranger.key);
    commit("receipt");
    expect(() => check()).toThrow("not by a key of the signers file");
  });

  test("the original signers file excludes keys added by a pull request", () => {
    const saved = join(folder, "base.signers");
    copyFileSync(signers, saved);
    const intruder = makeKey("intruder");
    commitSigners(signers, intruder.signers);
    signJoin(base, intruder.key);
    commit("receipt");
    expect(check(join(repo, SIGNERS))).toStartWith("valid");
    expect(() => check(saved)).toThrow("not by a key of the signers file");
  });

  test("a receipt copied into another tree is invalid", () => {
    commit("third");
    const receipt = signJoin();
    commit("receipt");
    expect(check()).toStartWith("valid");
    write("a.txt", "a later change\n");
    commit("a later commit keeps the old receipt");
    expect(JSON.parse(read(join(repo, RECEIPT)))).toEqual(receipt);
    expect(() => check()).toThrow("is not the tree of");
  });

  test("editing a signed field breaks the signature", () => {
    commit("third");
    const receipt = signJoin();
    for (const edit of [{ date: "2000-01-01" }, { base: "0".repeat(40) }, { commit: "1".repeat(40) }]) {
      write(RECEIPT, JSON.stringify({ ...receipt, ...edit }));
      commit("edit receipt");
      expect(() => check()).toThrow("does not verify");
    }
  });

  test("even signed receipts must match the fixed tier commands", () => {
    commit("third");
    resign({ ...signJoin(), commands: ["true"] });
    expect(() => check()).toThrow("not the fixed list");
  });

  test("a signed receipt must contain exactly the fields of its tier", () => {
    commit("third");
    const receipt = signJoin();
    resign({ ...receipt, host: "a-machine" });
    expect(() => check()).toThrow("fields");
    delete receipt.base;
    resign(receipt);
    expect(() => check()).toThrow("fields");
  });

  test("signed receipts must use the known schema, tier and complete Git hashes", () => {
    commit("third");
    const receipt = signJoin();
    for (const [edit, reason] of [
      [{ schema: "other" }, "schema"],
      [{ tier: "unknown" }, "unknown tier"],
      [{ tree: "bad" }, "tree is not a full"],
      [{ commit: "g".repeat(40) }, "commit is not a full"],
      [{ base: 0 }, "base is not a full"],
    ] as const) {
      resign({ ...receipt, ...edit });
      expect(() => check()).toThrow(reason);
    }
  });

  test("signatures in another namespace fail verification", () => {
    commit("third");
    resign(signJoin(), "git");
    expect(() => check()).toThrow("does not verify");
  });

  test("an older commit's signers can verify the owner's receipt", () => {
    const before = commitSigners(signers);
    commit("work");
    signJoin(before);
    commit("receipt");
    expect(verify(repo, { minTier: "join", signersFrom: before })).toStartWith("valid");
  });

  test("a single commit adding its own key and receipt is rejected by the prior commit's signers", () => {
    const before = commitSigners(signers);
    const writer = makeKey("writer");
    commitSigners(signers, writer.signers);
    signJoin(base, writer.key);
    git("add", RECEIPT);
    git("commit", "-q", "--amend", "--no-edit");
    expect(verify(repo, { minTier: "join" })).toStartWith("valid");
    expect(() => verify(repo, { minTier: "join", signersFrom: before })).toThrow("not by a key of the signers file");
  });

  test("the judged commit cannot supply its own signers", () => {
    commitSigners(signers);
    commit("work");
    signJoin();
    commit("receipt");
    expect(() => verify(repo, { minTier: "join", signersFrom: "HEAD" })).toThrow("from the judged commit");
  });

  test("a trusted commit must have a signers file", () => {
    commit("work");
    signJoin();
    commit("receipt");
    expect(() => verify(repo, { minTier: "join", signersFrom: base })).toThrow("no .github/allowed_signers in commit");
  });

  test("the judged commit must contain a receipt", () => {
    expect(() => check()).toThrow("no .github/provenance.json in commit");
  });

  test("the receipt must be a JSON object", () => {
    write(RECEIPT, "not json");
    commit("broken receipt");
    expect(() => check()).toThrow("not JSON");
    write(RECEIPT, "[]");
    commit("array");
    expect(() => check()).toThrow("not a JSON object");
  });

  test("verification reads the committed receipt despite worktree edits", () => {
    commit("third");
    signJoin();
    commit("receipt");
    write(RECEIPT, "not json");
    expect(check()).toStartWith("valid");
  });

  test("the receipt contains no machine details", () => {
    commit("third");
    const receipt = signJoin();
    expect(Object.keys(receipt).sort()).toEqual([
      "base",
      "commands",
      "commit",
      "date",
      "schema",
      "signature",
      "tier",
      "tree",
    ]);
    for (const word of [hostname(), homedir(), process.env.USER || "\0"]) {
      expect(payload(receipt).toString()).not.toContain(word);
    }
  });

  test("the CLI reports validity and signing failures with matching exit codes", () => {
    const args = ["verify", "--min-tier", "join", "--allowed-signers", signers];
    const missing = cli(...args);
    expect(missing.exitCode).toBe(1);
    expect(missing.stdout.toString()).toStartWith("not valid:");
    const invalid = cli("sign", "join", "--key", key);
    expect(invalid.exitCode).toBe(1);
    expect(invalid.stdout.toString()).toStartWith("not signed:");
    commit("third");
    const signed = cli("sign", "join", "--key", key, "--base", base);
    expect(signed.exitCode).toBe(0);
    expect(signed.stdout.toString()).toStartWith("signed:");
    commit("receipt");
    const valid = cli(...args);
    expect(valid.exitCode).toBe(0);
    expect(valid.stdout.toString()).toStartWith("valid:");
  });

  test("the CLI accepts the configured signing key, separate receipt and trusted commit", () => {
    const trusted = commitSigners(signers);
    const head = commit("third");
    git("config", "user.signingkey", "~/owner");
    const out = join(folder, "output", "receipt.json");
    expect(cli("sign", "join", "--base", trusted, "--out", out).exitCode).toBe(0);
    const args = ["verify", "--min-tier", "join", "--commit", head, "--signers-from", trusted, "--join-base", trusted];
    expect(cli(...args, "--receipt", out).exitCode).toBe(0);
    expect(cli(...args, "--allowed-signers", signers).exitCode).toBe(2);
    expect(cli("verify").exitCode).toBe(2);
    expect(cli("verify", "--min-tier", "unknown").exitCode).toBe(2);
  });

  test("release carry-forward accepts verified non-engine deltas and rejects engine or tampered diffs", () => {
    expect(isCarryForwardAllowed(".github/workflows/ci.yml")).toBe(true);
    expect(isCarryForwardAllowed(".github/actions/setup-jvm/action.yml")).toBe(true);
    expect(isCarryForwardAllowed(".config/nextest.toml")).toBe(true);
    expect(isCarryForwardAllowed("docs/development/pull-requests.md")).toBe(true);
    expect(isCarryForwardAllowed("serve-ui/src/App.tsx")).toBe(true);
    expect(isCarryForwardAllowed("scripts/release/provenance.ts")).toBe(true);
    expect(isCarryForwardAllowed("tests/workflows/bindings.test.ts")).toBe(true);
    for (const disallowed of [
      "src/check.rs",
      "src/serve/ui.html",
      "Cargo.toml",
      "Cargo.lock",
      "build.rs",
      "grammar/talia.pest",
      "vendor/z3",
      "tests/it/cli/stops/tool_tlc.rs",
      "scripts/install.sh",
      RECEIPT,
    ]) {
      expect(isCarryForwardAllowed(disallowed), disallowed).toBe(false);
    }

    write(RECEIPT, '{"prior":true}\n');
    const qualified = commit("qualified");
    const reports = releaseFiles();

    mkdirSync(join(repo, ".github/actions/setup-jvm"), { recursive: true });
    mkdirSync(join(repo, "docs"), { recursive: true });
    write(".github/actions/setup-jvm/action.yml", "tlc: 1.8.0\n");
    write("docs/note.md", "updated\n");
    const head = commit("non-engine updates");

    expect(() => sign(repo, { tier: "release", key, reports })).toThrow("Wrong linux-x64 target, tree");
    expect(() => sign(repo, { tier: "release", key, reports, qualifiedCommit: head })).toThrow(
      "qualifiedCommit matches",
    );

    const signed = cli(
      "sign",
      "release",
      "--key",
      key,
      "--qualified-commit",
      qualified,
      "--linux-x64",
      reports["linux-x64"] ?? "",
      "--linux-arm64",
      reports["linux-arm64"] ?? "",
      "--macos-arm64",
      reports["macos-arm64"] ?? "",
    );
    expect(signed.exitCode, signed.stdout.toString() + signed.stderr.toString()).toBe(0);
    commit("carried-over receipt");

    const verified = verify(repo, { minTier: "release", allowedSigners: signers });
    expect(verified).toContain(`carried over from ${qualified} (2 non-engine paths)`);

    // Tampered carriedOverPaths must fail verification even if re-signed.
    const parsed = JSON.parse(read(join(repo, RECEIPT)));
    expect(parsed.carriedOverPaths).toEqual([".github/actions/setup-jvm/action.yml", "docs/note.md"]);
    resign({ ...parsed, carriedOverPaths: ["docs/note.md"] });
    expect(() => verify(repo, { minTier: "release", allowedSigners: signers })).toThrow("differs from actual diff");

    // Engine edit cannot carry forward from the earlier qualified commit.
    mkdirSync(join(repo, "src"), { recursive: true });
    write("src/lib.rs", "pub fn changed() {}\n");
    commit("engine edit");
    expect(() => sign(repo, { tier: "release", key, reports, qualifiedCommit: qualified })).toThrow(
      "cannot carry forward qualification across engine/test changes: src/lib.rs",
    );
  });

  test("scoped subsystem provenance (v3) chains off a full or carried base and rejects core or tampered diffs", () => {
    const baseFull = commit("base full rq");
    const fullReports = releaseFiles();
    sign(repo, { tier: "release", key, reports: fullReports });
    commit("commit full receipt");
    const baseTree = treeHash(repo, baseFull);

    // Carry-forward docs commit on top of full RQ (mirrors v0.7.0).
    mkdirSync(join(repo, "docs"), { recursive: true });
    write("docs/guide.md", "hello\n");
    commit("docs update");
    sign(repo, { tier: "release", key, reports: fullReports, qualifiedCommit: baseFull });
    const carriedCommit = commit("carried v2 receipt");

    // Multi-subsystem change: workbench + cli (zero core).
    mkdirSync(join(repo, "src/mcp"), { recursive: true });
    mkdirSync(join(repo, "src/cli"), { recursive: true });
    write("src/mcp/tools.rs", "// mcp fix\n");
    write("src/cli/upgrade.rs", "// cli fix\n");
    const head1 = commit("mcp and cli fix");

    const plan1 = planScopedDelta(repo, baseFull, head1);
    expect(plan1.kind).toBe("scoped");
    if (plan1.kind !== "scoped") throw Error("expected scoped");
    expect(plan1.subsystems).toEqual(["cli", "workbench"]);
    expect(plan1.filter).toBe(subsystemFilter(["cli", "workbench"]));

    // CLI plan --require-scoped --github-output emits exact outputs.
    const ghOut = join(folder, "gh_output.txt");
    writeFileSync(ghOut, "");
    const planned = Bun.spawnSync(
      [
        "bun",
        join(import.meta.dir, "provenance.ts"),
        "--repo",
        repo,
        "plan",
        "--base",
        carriedCommit,
        "--require-scoped",
        "--github-output",
      ],
      { env: { ...process.env, GITHUB_OUTPUT: ghOut } },
    );
    expect(planned.exitCode, planned.stdout.toString() + planned.stderr.toString()).toBe(0);
    const outText = read(ghOut);
    expect(outText).toContain(`base_commit=${baseFull}`);
    expect(outText).toContain(`base_tree=${baseTree}`);
    expect(outText).toContain("subsystems=cli,workbench");
    expect(outText).toContain(`filter=${plan1.filter}`);

    const writeScopedFiles = (subsystems: Subsystem[], targetCommit: string, wasmChecked?: boolean) => {
      const rev = { commit: targetCommit, tree: treeHash(repo, targetCommit) };
      const filter = subsystemFilter(subsystems);
      const files: Partial<Record<Platform, string>> = {};
      for (const [i, platform] of PLATFORMS.entries()) {
        const evidence =
          platform === "linux-x64"
            ? wasmChecked
              ? { releaseTests: "42", wasmChecked: true }
              : { releaseTests: "42" }
            : {
                run: "https://github.com/CLAIRBRIDGE/talia/actions/runs/555/attempts/1",
                releaseArchive: `${i + 1}00`,
                releaseTests: "42",
              };
        const file = join(folder, `scoped-${targetCommit.slice(0, 8)}-${platform}.json`);
        writeFileSync(
          file,
          JSON.stringify(
            scopedReport(platform, rev, { commit: baseFull, tree: baseTree }, subsystems, filter, evidence),
          ),
        );
        files[platform] = file;
      }
      return files;
    };

    const scoped1 = writeScopedFiles(["cli", "workbench"], head1);
    const signed1 = sign(repo, { tier: "release", key, baseCommit: carriedCommit, reports: scoped1 });
    expect(signed1.schema).toBe(SCOPED_RELEASE_SCHEMA);
    commit("commit scoped v3 receipt");

    const verified1 = verify(repo, { minTier: "release", allowedSigners: signers });
    expect(verified1).toContain(`scoped [cli, workbench] on base ${baseFull}`);

    // Tampering delta.subsystems fails verification even when re-signed.
    const parsed1 = JSON.parse(read(join(repo, RECEIPT)));
    resign({ ...parsed1, delta: { ...parsed1.delta, subsystems: ["workbench"] } });
    expect(() => verify(repo, { minTier: "release", allowedSigners: signers })).toThrow("delta.filter");

    // Restore valid v3 receipt and chain a second v3 release adding wasm (requiring wasmChecked: true).
    resign(parsed1);
    const v3Anchor = commit("restore valid v3");
    write("src/wasm.rs", "// wasm tweak\n");
    const head2 = commit("wasm tweak");

    const missingWasmFlag = writeScopedFiles(["cli", "wasm", "workbench"], head2, false);
    expect(() => sign(repo, { tier: "release", key, baseCommit: v3Anchor, reports: missingWasmFlag })).toThrow(
      "Invalid local scoped qualification evidence",
    );

    const scoped2 = writeScopedFiles(["cli", "wasm", "workbench"], head2, true);
    sign(repo, { tier: "release", key, baseCommit: v3Anchor, reports: scoped2 });
    commit("commit chained v3 receipt");
    expect(verify(repo, { minTier: "release", allowedSigners: signers })).toContain(
      `scoped [cli, wasm, workbench] on base ${baseFull}`,
    );

    // Core edit (including src/lsp/json.rs) refuses scoped signing.
    mkdirSync(join(repo, "src/lsp"), { recursive: true });
    write("src/lsp/json.rs", "// core json\n");
    const head3 = commit("core lsp json edit");
    expect(planScopedDelta(repo, baseFull, head3).kind).toBe("full");
    expect(() => sign(repo, { tier: "release", key, baseCommit: v3Anchor, reports: scoped2 })).toThrow(
      "cannot sign scoped release across core changes: src/lsp/json.rs",
    );
  });
});
