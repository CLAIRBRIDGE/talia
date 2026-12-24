import { createHash } from "node:crypto";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { isDeepStrictEqual, parseArgs } from "node:util";

export const RECEIPT = ".github/provenance.json";
export const SIGNERS = ".github/allowed_signers";
export const NAMESPACE = "talia-provenance";
const SCHEMA = "talia-provenance-v1";
export const COMMANDS = {
  join: ["just check", "just test-join BASE", "just wasm-check", "just check-release-hooks"],
  release: [
    "just test-default",
    "just test-hooks-only",
    "just test-storage",
    "bun scripts/conformance/check_conformance.ts --profile release-supplement --out OUT",
    "just test-unit lean_talia",
    "python3 -B tests/symbolic-seeds/run.py --cargo-profile release-hooks --features test-hooks",
    "just fuzz-replay",
  ],
} as const;

const RELEASE_SCHEMA = "talia-provenance-v2";
export const PLATFORMS = ["linux-x64", "linux-arm64", "macos-arm64"] as const;
export type Platform = (typeof PLATFORMS)[number];
const TARGETS = {
  "linux-x64": "x86_64-unknown-linux-gnu",
  "linux-arm64": "aarch64-unknown-linux-gnu",
  "macos-arm64": "aarch64-apple-darwin",
} as const;
const ARM_SUITE = ["release/full", "release-hooks/full/hooks-only+build-identity", "release-supplement"] as const;
type Source = { tree: string; commit: string };
type HostedEvidence = {
  run: string;
  releaseArchive: string;
  hooksArchive: string;
  supplement: string;
  releaseTests: string;
  hooksTests: string;
};
type LocalEvidence = { profileSha256: string };
type Evidence = HostedEvidence | LocalEvidence;

export function report(platform: Platform, source: Source, evidence: Evidence) {
  return {
    platform,
    target: TARGETS[platform],
    ...source,
    suite: platform === "linux-x64" ? COMMANDS.release : ARM_SUITE,
    status: "success",
    evidence,
  };
}
type Report = ReturnType<typeof report>;
type ReportFiles = Partial<Record<Platform, string>>;

function isHash(hash: unknown): hash is string {
  return typeof hash === "string" && /^[0-9a-f]{40}([0-9a-f]{24})?$/.test(hash);
}

export function checkReports(value: unknown, tree: string): asserts value is Report[] {
  if (!Array.isArray(value) || value.length !== PLATFORMS.length) throw Error("Expected all three platforms");
  const artifacts = new Set<string>();
  for (const [index, platform] of PLATFORMS.entries()) {
    checkReport(value[index], platform, tree, artifacts);
  }
}
export function checkReport(item: Report, platform: Platform, tree: string, artifacts = new Set<string>()) {
  if (!isHash(item?.commit) || !item.evidence) throw Error(`Missing ${platform} evidence`);
  const expected = report(platform, { tree, commit: item.commit }, item.evidence);
  if (!isDeepStrictEqual(item, expected)) throw Error(`Wrong ${platform} target, tree, suite or status`);
  if (platform === "linux-x64") {
    const { profileSha256 } = item.evidence as LocalEvidence;
    if (
      !isDeepStrictEqual(item.evidence, { profileSha256 }) ||
      typeof profileSha256 !== "string" ||
      !/^[0-9a-f]{64}$/.test(profileSha256)
    )
      throw Error("Invalid local profile digest");
    return;
  }
  const { run, releaseArchive, hooksArchive, supplement, releaseTests, hooksTests } = item.evidence as HostedEvidence;
  if (
    !isDeepStrictEqual(item.evidence, { run, releaseArchive, hooksArchive, supplement, releaseTests, hooksTests }) ||
    typeof run !== "string" ||
    !/^https:\/\/github\.com\/CLAIRBRIDGE\/talia\/actions\/runs\/[1-9]\d*\/attempts\/[1-9]\d*$/.test(run) ||
    ![releaseArchive, hooksArchive, supplement, releaseTests, hooksTests].every(
      (id) => typeof id === "string" && /^[1-9]\d*$/.test(id),
    )
  )
    throw Error(`Invalid ${platform} qualification evidence`);
  for (const id of [releaseArchive, hooksArchive, supplement]) {
    if (artifacts.has(id)) throw Error("Reused qualification artifact");
    artifacts.add(id);
  }
}

function releaseReports(files: ReportFiles, tree: string) {
  const reports: unknown = PLATFORMS.map((name) => {
    const file = files[name];
    if (!file) throw Error(`sign release needs --${name} FILE`);
    return JSON.parse(readFileSync(file, "utf8"));
  });
  checkReports(reports, tree);
  const local = files["linux-x64"];
  if (
    !local ||
    !isDeepStrictEqual(reports[0].evidence, {
      profileSha256: checkSupplement(join(dirname(local), "profile.json"), "linux-x64"),
    })
  )
    throw Error("Local evidence differs from profile.json");
  return reports;
}
export const SUPPLEMENT = [
  "ci-scripts",
  "tooling",
  "public-sources",
  "corpus",
  "syntax",
  "contracts",
  "simple",
  "jugs",
  "handshake",
  "semantics",
  "choices",
  "fragments",
  "native-differential",
  "symbolic-differential",
  "backend-parity",
  "backend-faults",
  "pilot-tests",
  "scalar-certification",
  "scalar-graphs",
  "abstract-proof",
  "observed-proof",
  "build",
  "binary",
];
const HOSTS = {
  "linux-x64": { system: "Linux", machine: "x86_64" },
  "linux-arm64": { system: "Linux", machine: "aarch64" },
  "macos-arm64": { system: "Darwin", machine: "arm64" },
};

export function checkSupplement(file: string, platform: Platform) {
  const data = readFileSync(file);
  const profile = JSON.parse(data.toString());
  if (
    profile?.format !== 1 ||
    profile.profile !== "release-supplement" ||
    profile.passed !== true ||
    profile.inputs_unchanged !== true ||
    !isDeepStrictEqual(profile.host, HOSTS[platform]) ||
    !isDeepStrictEqual(profile.unrun, []) ||
    !Array.isArray(profile.steps) ||
    profile.steps.length !== SUPPLEMENT.length ||
    !SUPPLEMENT.every((name, i) => profile.steps[i]?.name === name && profile.steps[i].returncode === 0)
  )
    throw Error(`Expected a complete passing ${platform} release supplement with unchanged inputs`);
  return createHash("sha256").update(data).digest("hex");
}

type Tier = keyof typeof COMMANDS;
type Body = {
  schema: string;
  tier: Tier;
  tree: string;
  commit: string;
  base?: string;
  qualifiedCommit?: string;
  carriedOverPaths?: string[];
  commands: readonly string[];
  platforms?: Report[];
  date: string;
};
type Receipt = Body & { signature: string };
type SignOptions = {
  tier: Tier;
  key?: string;
  base?: string;
  qualifiedCommit?: string;
  out?: string;
  reports?: ReportFiles;
};
type VerifyOptions = {
  minTier: Tier;
  commit?: string;
  receipt?: string;
  allowedSigners?: string;
  signersFrom?: string;
  joinBase?: string;
};

function temporary<T>(run: (dir: string) => T) {
  const dir = mkdtempSync(join(tmpdir(), "talia-provenance-"));
  try {
    return run(dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function git(repo: string, args: string[], env = process.env) {
  const result = Bun.spawnSync(["git", "-C", repo, ...args], { env });
  if (!result.success) throw Error(`git ${args.join(" ")}: ${result.stderr.toString().trim()}`);
  return result.stdout.toString();
}

function commitOf(repo: string, revision: string) {
  return git(repo, ["rev-parse", "--verify", "--end-of-options", `${revision}^{commit}`]).trim();
}

export function treeHash(repo: string, revision = "HEAD") {
  const commit = commitOf(repo, revision);
  return temporary((dir) => {
    const env = { ...process.env, GIT_INDEX_FILE: join(dir, "index") };
    git(repo, ["read-tree", commit], env);
    git(repo, ["rm", "--cached", "-f", "--quiet", "--ignore-unmatch", "--", RECEIPT], env);
    return git(repo, ["write-tree"], env).trim();
  });
}

function serialize(value: object, signed: boolean) {
  // An array replacer would whitelist only the top-level keys at every depth.
  const body = signed ? value : Object.fromEntries(Object.entries(value).filter(([name]) => name !== "signature"));
  const text = JSON.stringify(
    body,
    (_, item) => {
      if (item === null || typeof item !== "object" || Array.isArray(item)) return item;
      return Object.fromEntries(
        Object.keys(item)
          .sort()
          .map((key) => [key, item[key]]),
      );
    },
    signed ? 2 : undefined,
  );
  return `${text.replace(/[\u007f-\uffff]/g, (c) => `\\u${c.charCodeAt(0).toString(16).padStart(4, "0")}`)}\n`;
}

export function payload(value: object) {
  return Buffer.from(serialize(value, false));
}

function ssh(dir: string, args: string[], data?: Buffer) {
  return Bun.spawnSync(["ssh-keygen", "-Y", ...args], {
    cwd: dir,
    stdin: data ?? "inherit",
  });
}

export function source(repo: string) {
  const dirty = git(repo, [
    "--no-optional-locks",
    "status",
    "--porcelain",
    "--untracked-files=all",
    "--ignore-submodules=none",
  ])
    .split("\n")
    .filter((line) => line && line.slice(3) !== RECEIPT);
  if (dirty.length) throw Error(`the working tree has changes (${dirty.length} paths); commit them first`);
  const commit = commitOf(repo, "HEAD");
  return { commit, tree: treeHash(repo, commit) };
}

const CARRY_FORWARD_FILES = new Set([
  ".config/nextest.toml",
  ".gitattributes",
  ".gitignore",
  "CHANGELOG.md",
  "CITATION.cff",
  "CONTRIBUTING.md",
  "README.md",
  "SECURITY.md",
  "TRADEMARKS.md",
  "tests/README.md",
]);

export function isCarryForwardAllowed(path: string): boolean {
  if (!path || path === RECEIPT) return false;
  if (CARRY_FORWARD_FILES.has(path)) return true;
  if (/^\.github\//.test(path)) return true;
  if (/^(docs|site|serve-ui|skills)\//.test(path)) return true;
  if (/^(scripts\/(ci|release)|tests\/workflows)\//.test(path)) return true;
  return false;
}

function diffPaths(repo: string, fromCommit: string, toCommit: string): string[] {
  const raw = git(repo, ["diff", "--name-only", "-z", fromCommit, toCommit]);
  const paths = raw.split("\0").filter((entry) => entry.length > 0 && entry !== RECEIPT);
  return [...new Set(paths)].sort();
}

function checkCarryForwardDelta(repo: string, qualifiedCommit: string, commit: string) {
  if (qualifiedCommit === commit) {
    throw Error("qualifiedCommit matches the signed commit; sign without --qualified-commit");
  }
  if (!Bun.spawnSync(["git", "-C", repo, "merge-base", "--is-ancestor", qualifiedCommit, commit]).success) {
    throw Error(`qualified commit ${qualifiedCommit} is not an ancestor of ${commit}`);
  }
  const delta = diffPaths(repo, qualifiedCommit, commit);
  if (delta.length === 0) {
    throw Error(`no non-receipt paths changed since ${qualifiedCommit}; sign without --qualified-commit`);
  }
  const disallowed = delta.filter((path) => !isCarryForwardAllowed(path));
  if (disallowed.length > 0) {
    throw Error(`cannot carry forward qualification across engine/test changes: ${disallowed.join(", ")}`);
  }
  return { qualifiedTree: treeHash(repo, qualifiedCommit), delta };
}

export function sign(
  repo: string,
  { tier, base, qualifiedCommit, key, out = join(repo, RECEIPT), reports = {} }: SignOptions,
): Receipt {
  const { commit, tree } = source(repo);
  const body: Body = {
    schema: tier === "join" ? SCHEMA : RELEASE_SCHEMA,
    tier,
    tree,
    commit,
    commands: COMMANDS[tier],
    date: new Date().toISOString().slice(0, 10),
  };
  if (tier === "join") {
    if (Object.keys(reports).length) throw Error("join takes no release reports");
    if (qualifiedCommit) throw Error("join takes no --qualified-commit");
    if (!base) throw Error("sign join needs --base COMMIT, the base of `just test-join`");
    body.base = commitOf(repo, base);
    if (body.base === commit) throw Error("the base is the signed commit: `just test-join` would select nothing");
    if (!Bun.spawnSync(["git", "-C", repo, "merge-base", "--is-ancestor", body.base, commit]).success) {
      throw Error(`the base ${body.base} is not an ancestor of the signed commit ${commit}`);
    }
  } else if (base) {
    throw Error("the release tier has no base");
  } else if (qualifiedCommit) {
    const qCommit = commitOf(repo, qualifiedCommit);
    const { qualifiedTree, delta } = checkCarryForwardDelta(repo, qCommit, commit);
    body.qualifiedCommit = qCommit;
    body.carriedOverPaths = delta;
    body.platforms = releaseReports(reports, qualifiedTree);
  } else {
    body.platforms = releaseReports(reports, tree);
  }
  const configured = key || git(repo, ["config", "--get", "user.signingkey"]).trim();
  const signingKey = resolve(configured.replace(/^~(?=\/|$)/, () => homedir()));
  const signature = temporary((dir) => {
    const message = join(dir, "payload");
    writeFileSync(message, payload(body));
    const result = ssh(dir, ["sign", "-f", signingKey, "-n", NAMESPACE, "-q", message]);
    if (!result.success) throw Error(`ssh-keygen -Y sign: ${result.stderr.toString().trim()}`);
    return readFileSync(`${message}.sig`, "ascii").replaceAll("\r\n", "\n");
  });
  const receipt = { ...body, signature };
  mkdirSync(dirname(out), { recursive: true });
  writeFileSync(out, serialize(receipt, true));
  return receipt;
}

function show(repo: string, commit: string, file: string) {
  const result = Bun.spawnSync(["git", "-C", repo, "show", `${commit}:${file}`]);
  if (!result.success) throw Error(`no ${file} in commit ${commit}`);
  return result.stdout.toString();
}

function validate(value: unknown, minTier: Tier): asserts value is Receipt {
  if (typeof value !== "object" || value === null || Array.isArray(value))
    throw Error("the receipt is not a JSON object");
  const receipt = value as Record<string, unknown>;
  const tier = receipt.tier;
  if (tier !== "join" && tier !== "release") throw Error(`unknown tier '${tier}'`);
  const schema = tier === "release" ? RELEASE_SCHEMA : SCHEMA;
  if (receipt.schema !== schema) throw Error(`schema '${receipt.schema}', expected '${schema}'`);
  const carried = tier === "release" && ("qualifiedCommit" in receipt || "carriedOverPaths" in receipt);
  const hashes =
    tier === "join" ? ["tree", "commit", "base"] : carried ? ["tree", "commit", "qualifiedCommit"] : ["tree", "commit"];
  const expected = [
    "schema",
    "tier",
    "commands",
    "date",
    "signature",
    ...hashes,
    ...(tier === "release" ? ["platforms"] : []),
    ...(carried ? ["carriedOverPaths"] : []),
  ].sort();
  const fields = Object.keys(receipt).sort();
  if (!isDeepStrictEqual(fields, expected))
    throw Error(`fields [${fields.join(", ")}], expected [${expected.join(", ")}]`);
  if (tier === "join" && minTier === "release") throw Error("tier join, but release is required");
  if (!isDeepStrictEqual(receipt.commands, COMMANDS[tier]))
    throw Error(`the commands are not the fixed list of the tier ${tier}`);
  for (const name of hashes) {
    const hash = receipt[name];
    if (!isHash(hash)) {
      throw Error(`${name} is not a full commit or tree hash`);
    }
  }
  if (carried) {
    const paths = receipt.carriedOverPaths;
    if (
      !Array.isArray(paths) ||
      paths.length === 0 ||
      !paths.every((p): p is string => typeof p === "string" && isCarryForwardAllowed(p)) ||
      !isDeepStrictEqual(paths, [...new Set(paths)].sort())
    ) {
      throw Error("carriedOverPaths must be a sorted non-empty list of allowed non-engine paths");
    }
    const reportTree = Array.isArray(receipt.platforms)
      ? (receipt.platforms[0] as Report | undefined)?.tree
      : undefined;
    if (!isHash(reportTree)) throw Error("Missing qualified platform tree");
    checkReports(receipt.platforms, reportTree);
  } else if (tier === "release") {
    checkReports(receipt.platforms, receipt.tree as string);
  }
  if (typeof receipt.date !== "string" || typeof receipt.signature !== "string") {
    throw Error("date and signature must be strings");
  }
}

function readReceipt(repo: string, commit: string, file: string | undefined, minTier: Tier) {
  if (file !== undefined && !statSync(file, { throwIfNoEntry: false })?.isFile()) throw Error(`no receipt at ${file}`);
  const text = file === undefined ? show(repo, commit, RECEIPT) : readFileSync(file, "utf8");
  let value: unknown;
  try {
    value = JSON.parse(text);
  } catch (error) {
    throw Error(`the receipt is not JSON: ${error}`);
  }
  validate(value, minTier);
  return value;
}

function checkSignature(dir: string, receipt: Receipt, signers: string) {
  if (!statSync(signers, { throwIfNoEntry: false })?.isFile()) throw Error(`no signers file at ${signers}`);
  const signature = join(dir, "payload.sig");
  writeFileSync(signature, receipt.signature);
  const found = ssh(dir, ["find-principals", "-s", signature, "-f", signers]);
  const principal = found.stdout.toString().trim().split(/\s+/)[0];
  if (!found.success || !principal) throw Error("the signature is not by a key of the signers file");
  const args = ["verify", "-f", signers, "-I", principal, "-n", NAMESPACE, "-s", signature];
  const verified = ssh(dir, args, payload(receipt));
  if (!verified.success) throw Error(`the signature does not verify: ${verified.stderr.toString().trim()}`);
  return principal;
}

export function verify(repo: string, options: VerifyOptions) {
  const commit = commitOf(repo, options.commit ?? "HEAD");
  return temporary((dir) => {
    let signers = resolve(options.allowedSigners ?? join(repo, SIGNERS));
    if (options.signersFrom !== undefined) {
      const source = commitOf(repo, options.signersFrom);
      if (source === commit) throw Error(`the signers file would come from the judged commit ${commit}`);
      signers = join(dir, "allowed_signers");
      writeFileSync(signers, show(repo, source, SIGNERS));
    }
    const receipt = readReceipt(repo, commit, options.receipt, options.minTier);
    const actual = treeHash(repo, commit);
    if (receipt.tree !== actual) {
      throw Error(`tree ${receipt.tree} is not the tree of ${commit} without the receipt (${actual})`);
    }
    const principal = checkSignature(dir, receipt, signers);
    if (receipt.tier === "join" && options.joinBase !== undefined) {
      const expected = commitOf(repo, options.joinBase);
      if (receipt.base !== expected)
        throw Error(`join base ${receipt.base} differs from the comparison base ${expected}`);
    }
    let carriedNote = "";
    if (receipt.tier === "release" && receipt.qualifiedCommit !== undefined) {
      const { qualifiedTree, delta } = checkCarryForwardDelta(repo, receipt.qualifiedCommit, commit);
      checkReports(receipt.platforms, qualifiedTree);
      if (!isDeepStrictEqual(receipt.carriedOverPaths, delta)) {
        throw Error(
          `carriedOverPaths [${(receipt.carriedOverPaths ?? []).join(", ")}] differs from actual diff [${delta.join(", ")}]`,
        );
      }
      carriedNote = `, carried over from ${receipt.qualifiedCommit} (${delta.length} non-engine paths)`;
    }
    const base = receipt.tier === "join" ? `, base ${receipt.base}` : "";
    return `valid: tier ${receipt.tier}, tree ${receipt.tree}, made on ${receipt.commit}${base}${carriedNote}, ${receipt.date}, signed by ${principal}`;
  });
}

const usage = `bun provenance.ts [--repo DIR] sign join --base COMMIT [--key FILE] [--out FILE]
bun provenance.ts [--repo DIR] sign release --linux-x64 FILE --linux-arm64 FILE --macos-arm64 FILE [--qualified-commit REV] [--key FILE] [--out FILE]
bun provenance.ts [--repo DIR] verify --min-tier join|release [--require-platforms] [--commit REV] [--receipt FILE]
  [--join-base REV] [--allowed-signers FILE | --signers-from REV]`;

function main(args: string[]) {
  if (args.includes("--help") || args.includes("-h")) {
    console.log(usage);
    return 0;
  }
  let path = ".";
  if (args[0] === "--repo") {
    args.shift();
    path = args.shift() ?? "";
  } else if (args[0]?.startsWith("--repo=")) {
    path = args[0].slice("--repo=".length);
    args.shift();
  }
  const repo = resolve(path);
  const command = args.shift();
  let run: () => string;
  try {
    if (!path) throw Error("--repo needs a directory");
    const string = { type: "string" } as const;
    if (command === "sign") {
      const { values, positionals, tokens } = parseArgs({
        tokens: true,
        args,
        allowPositionals: true,
        options: {
          base: string,
          "qualified-commit": string,
          key: string,
          out: string,
          "linux-x64": string,
          "linux-arm64": string,
          "macos-arm64": string,
        },
      });
      const reports: ReportFiles = {};
      for (const platform of PLATFORMS) {
        if (tokens.filter((t) => t.kind === "option" && t.name === platform).length > 1)
          throw Error(`Duplicate --${platform}`);
        if (values[platform] !== undefined) reports[platform] = values[platform];
      }
      const [tier] = positionals;
      if (positionals.length !== 1 || (tier !== "join" && tier !== "release")) throw Error("sign needs a tier");
      run = () => {
        const receipt = sign(repo, {
          tier,
          base: values.base,
          qualifiedCommit: values["qualified-commit"],
          key: values.key,
          out: values.out,
          reports,
        });
        return `signed: tier ${tier}, tree ${receipt.tree}, commit ${receipt.commit}`;
      };
    } else if (command === "verify") {
      const { values } = parseArgs({
        args,
        options: {
          "min-tier": string,
          "require-platforms": { type: "boolean" },
          commit: string,
          receipt: string,
          "join-base": string,
          "allowed-signers": string,
          "signers-from": string,
        },
      });
      const minTier = values["min-tier"];
      if (minTier !== "join" && minTier !== "release") throw Error("verify needs --min-tier join|release");
      // Passing this flag also makes a pre-v2 trusted verifier reject the packaging request.
      if (values["require-platforms"] && minTier !== "release")
        throw Error("--require-platforms requires --min-tier release");
      if (values["allowed-signers"] !== undefined && values["signers-from"] !== undefined) {
        throw Error("--allowed-signers and --signers-from are mutually exclusive");
      }
      run = () =>
        verify(repo, {
          minTier,
          commit: values.commit,
          receipt: values.receipt,
          joinBase: values["join-base"],
          allowedSigners: values["allowed-signers"],
          signersFrom: values["signers-from"],
        });
    } else {
      throw Error("expected sign or verify");
    }
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    console.error(usage);
    return 2;
  }
  try {
    console.log(run());
    return 0;
  } catch (error) {
    console.log(
      `${command === "sign" ? "not signed" : "not valid"}: ${error instanceof Error ? error.message : error}`,
    );
    return 1;
  }
}

if (import.meta.main) process.exitCode = main(Bun.argv.slice(2));
