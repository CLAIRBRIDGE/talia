import { createHash } from "node:crypto";
import { appendFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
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
export const SCOPED_RELEASE_SCHEMA = "talia-provenance-v3";
export const PLATFORMS = ["linux-x64", "linux-arm64", "macos-arm64"] as const;
export type Platform = (typeof PLATFORMS)[number];
export const SUBSYSTEMS = ["cli", "lsp", "tla-import", "wasm", "workbench"] as const;
export type Subsystem = (typeof SUBSYSTEMS)[number];
const SUBSYSTEM_FILTERS: Record<Subsystem, string> = {
  cli: "test(/^cli::/) | test(/^tooling::/)",
  lsp: "test(/^lsp::/)",
  "tla-import": "test(/^tla_input::/)",
  wasm: "test(/^wasm::/)",
  workbench: "test(/^mcp::/) | test(/^serve::/) | test(/^graph_file::/)",
};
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
type ScopedHostedEvidence = {
  run: string;
  releaseArchive: string;
  releaseTests: string;
};
type ScopedLocalEvidence = {
  releaseTests: string;
  wasmChecked?: boolean;
};
type ScopedEvidence = ScopedHostedEvidence | ScopedLocalEvidence;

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

export function scopedReport(
  platform: Platform,
  source: Source,
  base: Source,
  subsystems: readonly Subsystem[],
  filter: string,
  evidence: ScopedEvidence,
) {
  return {
    platform,
    target: TARGETS[platform],
    ...source,
    scope: "scoped" as const,
    baseCommit: base.commit,
    baseTree: base.tree,
    subsystems: [...subsystems],
    filter,
    status: "success" as const,
    evidence,
  };
}
export type ScopedReport = ReturnType<typeof scopedReport>;

export function normalizeSubsystems(values: readonly string[]): Subsystem[] {
  const seen = new Set<Subsystem>();
  for (const value of values) {
    if (!(SUBSYSTEMS as readonly string[]).includes(value)) throw Error(`Unknown release subsystem: ${value}`);
    seen.add(value as Subsystem);
  }
  return SUBSYSTEMS.filter((name) => seen.has(name));
}

export function subsystemFilter(subsystems: readonly Subsystem[]): string {
  const sorted = normalizeSubsystems(subsystems);
  if (sorted.length === 0) throw Error("Scoped qualification needs at least one subsystem");
  return sorted.map((name) => SUBSYSTEM_FILTERS[name]).join(" | ");
}

export function checkScopedReports(
  value: unknown,
  tree: string,
  base: Source,
  subsystems: readonly Subsystem[],
  filter: string,
): asserts value is ScopedReport[] {
  if (!Array.isArray(value) || value.length !== PLATFORMS.length) throw Error("Expected all three platforms");
  const artifacts = new Set<string>();
  for (const [index, platform] of PLATFORMS.entries()) {
    checkScopedReport(value[index], platform, tree, base, subsystems, filter, artifacts);
  }
}

export function checkScopedReport(
  item: ScopedReport,
  platform: Platform,
  tree: string,
  base: Source,
  subsystems: readonly Subsystem[],
  filter: string,
  artifacts = new Set<string>(),
) {
  if (!isHash(item?.commit) || !item.evidence) throw Error(`Missing ${platform} scoped evidence`);
  const sorted = normalizeSubsystems(subsystems);
  if (filter !== subsystemFilter(sorted)) throw Error(`Unexpected scoped filter: ${filter}`);
  const expected = scopedReport(platform, { tree, commit: item.commit }, base, sorted, filter, item.evidence);
  if (!isDeepStrictEqual(item, expected))
    throw Error(`Wrong ${platform} scoped target, tree, base, subsystems or status`);
  if (platform === "linux-x64") {
    const ev = item.evidence as ScopedLocalEvidence;
    const needsWasm = sorted.includes("wasm");
    const allowed = needsWasm
      ? { releaseTests: ev.releaseTests, wasmChecked: true }
      : { releaseTests: ev.releaseTests };
    if (!isDeepStrictEqual(ev, allowed) || typeof ev.releaseTests !== "string" || !/^[1-9]\d*$/.test(ev.releaseTests)) {
      throw Error("Invalid local scoped qualification evidence");
    }
    return;
  }
  const { run, releaseArchive, releaseTests } = item.evidence as ScopedHostedEvidence;
  if (
    !isDeepStrictEqual(item.evidence, { run, releaseArchive, releaseTests }) ||
    typeof run !== "string" ||
    !/^https:\/\/github\.com\/CLAIRBRIDGE\/talia\/actions\/runs\/[1-9]\d*\/attempts\/[1-9]\d*$/.test(run) ||
    ![releaseArchive, releaseTests].every((id) => typeof id === "string" && /^[1-9]\d*$/.test(id))
  ) {
    throw Error(`Invalid ${platform} scoped qualification evidence`);
  }
  if (artifacts.has(releaseArchive)) throw Error("Reused qualification artifact");
  artifacts.add(releaseArchive);
}

function scopedReleaseReports(
  files: ReportFiles,
  tree: string,
  base: Source,
  subsystems: readonly Subsystem[],
  filter: string,
) {
  const reports: unknown = PLATFORMS.map((name) => {
    const file = files[name];
    if (!file) throw Error(`sign release --base-commit needs --${name} FILE`);
    return JSON.parse(readFileSync(file, "utf8"));
  });
  checkScopedReports(reports, tree, base, subsystems, filter);
  return reports;
}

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
type BaseAnchor = {
  commit: string;
  tree: string;
  platforms: Report[];
};
type ScopedDelta = {
  paths: string[];
  subsystems: Subsystem[];
  filter: string;
  platforms: ScopedReport[];
};
type Body = {
  schema: string;
  tier: Tier;
  tree: string;
  commit: string;
  base?: string | BaseAnchor;
  delta?: ScopedDelta;
  qualifiedCommit?: string;
  carriedOverPaths?: string[];
  commands?: readonly string[];
  platforms?: Report[];
  date: string;
};
type Receipt = Body & { signature: string };
type SignOptions = {
  tier: Tier;
  key?: string;
  base?: string;
  baseCommit?: string;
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

export type ReleasePathClass = "carry-forward" | Subsystem | "core";

export function classifyReleasePath(path: string): ReleasePathClass {
  if (isCarryForwardAllowed(path)) return "carry-forward";
  if (
    /^src\/(serve|mcp|graph_file)\//.test(path) ||
    path === "src/graph_file.rs" ||
    /^tests\/it\/(serve|mcp)(\/|\.rs$)/.test(path)
  ) {
    return "workbench";
  }
  if (/^src\/cli\//.test(path) || path === "src/main.rs" || /^tests\/it\/cli\//.test(path)) {
    return "cli";
  }
  if ((/^src\/lsp\//.test(path) && path !== "src/lsp/json.rs") || /^tests\/it\/lsp(\/|\.rs$)/.test(path)) {
    return "lsp";
  }
  if (
    /^src\/wasm\//.test(path) ||
    path === "src/wasm.rs" ||
    path === "tests/it/wasm.rs" ||
    path === "scripts/build/wasm_smoke.mjs"
  ) {
    return "wasm";
  }
  if (/^(src|tests\/it)\/tla_input\//.test(path) || /^tests\/fixtures\/tla-input\//.test(path)) {
    return "tla-import";
  }
  return "core";
}

export type ScopedDeltaPlan =
  | { kind: "carry-forward"; baseCommit: string; baseTree: string; paths: string[] }
  | {
      kind: "scoped";
      baseCommit: string;
      baseTree: string;
      paths: string[];
      subsystems: Subsystem[];
      filter: string;
    }
  | {
      kind: "full";
      baseCommit: string;
      baseTree: string;
      paths: string[];
      corePaths: string[];
      subsystems: Subsystem[];
    };

export function planScopedDelta(repo: string, baseRev: string, targetRev = "HEAD"): ScopedDeltaPlan {
  const baseCommit = commitOf(repo, baseRev);
  const commit = commitOf(repo, targetRev);
  if (baseCommit === commit) {
    throw Error("base commit matches the target commit; sign without --base-commit");
  }
  if (!Bun.spawnSync(["git", "-C", repo, "merge-base", "--is-ancestor", baseCommit, commit]).success) {
    throw Error(`base commit ${baseCommit} is not an ancestor of ${commit}`);
  }
  const paths = diffPaths(repo, baseCommit, commit);
  if (paths.length === 0) {
    throw Error(`no non-receipt paths changed since ${baseCommit}`);
  }
  const baseTree = treeHash(repo, baseCommit);
  const corePaths: string[] = [];
  const subSet = new Set<Subsystem>();
  for (const path of paths) {
    const cls = classifyReleasePath(path);
    if (cls === "core") corePaths.push(path);
    else if (cls !== "carry-forward") subSet.add(cls);
  }
  const subsystems = SUBSYSTEMS.filter((name) => subSet.has(name));
  if (corePaths.length > 0) {
    return { kind: "full", baseCommit, baseTree, paths, corePaths, subsystems };
  }
  if (subsystems.length === 0) {
    return { kind: "carry-forward", baseCommit, baseTree, paths };
  }
  return { kind: "scoped", baseCommit, baseTree, paths, subsystems, filter: subsystemFilter(subsystems) };
}

export function resolveBaseAnchor(repo: string, baseRev: string): BaseAnchor {
  const commit = commitOf(repo, baseRev);
  const receipt = readReceipt(repo, commit, undefined, "release");
  if (receipt.schema === SCOPED_RELEASE_SCHEMA) {
    const anchor = receipt.base as BaseAnchor;
    const expectedTree = treeHash(repo, anchor.commit);
    if (anchor.tree !== expectedTree) throw Error(`base anchor tree ${anchor.tree} differs from ${anchor.commit}`);
    checkReports(anchor.platforms, anchor.tree);
    return anchor;
  }
  const anchorCommit = receipt.qualifiedCommit ?? receipt.commit;
  const anchorTree = treeHash(repo, anchorCommit);
  checkReports(receipt.platforms, anchorTree);
  return { commit: anchorCommit, tree: anchorTree, platforms: receipt.platforms };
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
  { tier, base, baseCommit, qualifiedCommit, key, out = join(repo, RECEIPT), reports = {} }: SignOptions,
): Receipt {
  const { commit, tree } = source(repo);
  const scoped = tier === "release" && baseCommit !== undefined;
  if (baseCommit !== undefined && tier !== "release") throw Error("join takes no --base-commit");
  if (baseCommit !== undefined && qualifiedCommit !== undefined) {
    throw Error("--base-commit and --qualified-commit are mutually exclusive");
  }
  const body: Body = scoped
    ? {
        schema: SCOPED_RELEASE_SCHEMA,
        tier,
        tree,
        commit,
        date: new Date().toISOString().slice(0, 10),
      }
    : {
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
  } else if (scoped) {
    const anchor = resolveBaseAnchor(repo, baseCommit);
    const plan = planScopedDelta(repo, anchor.commit, commit);
    if (plan.kind === "full") {
      throw Error(`cannot sign scoped release across core changes: ${plan.corePaths.join(", ")}`);
    }
    if (plan.kind === "carry-forward") {
      throw Error(
        `only carry-forward paths changed since ${anchor.commit}; sign with --qualified-commit ${anchor.commit}`,
      );
    }
    body.base = anchor;
    body.delta = {
      paths: plan.paths,
      subsystems: plan.subsystems,
      filter: plan.filter,
      platforms: scopedReleaseReports(
        reports,
        tree,
        { commit: anchor.commit, tree: anchor.tree },
        plan.subsystems,
        plan.filter,
      ),
    };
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
  if (tier === "join" && minTier === "release") throw Error("tier join, but release is required");
  if (tier === "release" && receipt.schema === SCOPED_RELEASE_SCHEMA) {
    const expected = ["base", "commit", "date", "delta", "schema", "signature", "tier", "tree"];
    const fields = Object.keys(receipt).sort();
    if (!isDeepStrictEqual(fields, expected)) {
      throw Error(`fields [${fields.join(", ")}], expected [${expected.join(", ")}]`);
    }
    if (!isHash(receipt.tree) || !isHash(receipt.commit)) {
      throw Error("tree and commit must be full hashes");
    }
    if (typeof receipt.date !== "string" || typeof receipt.signature !== "string") {
      throw Error("date and signature must be strings");
    }
    const base = receipt.base as Record<string, unknown> | null;
    if (
      !base ||
      typeof base !== "object" ||
      Array.isArray(base) ||
      !isDeepStrictEqual(Object.keys(base).sort(), ["commit", "platforms", "tree"]) ||
      !isHash(base.commit) ||
      !isHash(base.tree)
    ) {
      throw Error("Invalid scoped base anchor");
    }
    checkReports(base.platforms, base.tree);
    const delta = receipt.delta as Record<string, unknown> | null;
    if (
      !delta ||
      typeof delta !== "object" ||
      Array.isArray(delta) ||
      !isDeepStrictEqual(Object.keys(delta).sort(), ["filter", "paths", "platforms", "subsystems"])
    ) {
      throw Error("Invalid scoped delta block");
    }
    const paths = delta.paths;
    if (
      !Array.isArray(paths) ||
      paths.length === 0 ||
      !paths.every((p): p is string => typeof p === "string" && classifyReleasePath(p) !== "core") ||
      !isDeepStrictEqual(paths, [...new Set(paths)].sort())
    ) {
      throw Error("delta.paths must be a sorted non-empty list of non-core paths");
    }
    const subsystems = delta.subsystems;
    if (
      !Array.isArray(subsystems) ||
      subsystems.length === 0 ||
      !subsystems.every(
        (s): s is Subsystem => typeof s === "string" && (SUBSYSTEMS as readonly string[]).includes(s),
      ) ||
      !isDeepStrictEqual(subsystems, normalizeSubsystems(subsystems))
    ) {
      throw Error("delta.subsystems must be a sorted non-empty list of valid subsystems");
    }
    const expectedFilter = subsystemFilter(subsystems);
    if (delta.filter !== expectedFilter) {
      throw Error(`delta.filter '${String(delta.filter)}' differs from '${expectedFilter}'`);
    }
    checkScopedReports(
      delta.platforms,
      receipt.tree,
      { commit: base.commit, tree: base.tree },
      subsystems,
      expectedFilter,
    );
    return;
  }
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
    if (receipt.tier === "release" && receipt.schema === SCOPED_RELEASE_SCHEMA) {
      const anchor = receipt.base as BaseAnchor;
      const delta = receipt.delta as ScopedDelta;
      const expectedBaseTree = treeHash(repo, anchor.commit);
      if (anchor.tree !== expectedBaseTree) {
        throw Error(`base tree ${anchor.tree} is not the tree of ${anchor.commit} (${expectedBaseTree})`);
      }
      checkReports(anchor.platforms, expectedBaseTree);
      const plan = planScopedDelta(repo, anchor.commit, commit);
      if (plan.kind === "full") {
        throw Error(`scoped release receipt cannot cover core changes: ${plan.corePaths.join(", ")}`);
      }
      if (plan.kind !== "scoped") {
        throw Error(`expected scoped subsystem diff since ${anchor.commit}, got ${plan.kind}`);
      }
      if (!isDeepStrictEqual(delta.paths, plan.paths)) {
        throw Error(`delta.paths [${delta.paths.join(", ")}] differs from actual diff [${plan.paths.join(", ")}]`);
      }
      if (!isDeepStrictEqual(delta.subsystems, plan.subsystems)) {
        throw Error(
          `delta.subsystems [${delta.subsystems.join(", ")}] differs from required [${plan.subsystems.join(", ")}]`,
        );
      }
      if (delta.filter !== plan.filter) {
        throw Error(`delta.filter '${delta.filter}' differs from required '${plan.filter}'`);
      }
      checkScopedReports(
        delta.platforms,
        actual,
        { commit: anchor.commit, tree: expectedBaseTree },
        plan.subsystems,
        plan.filter,
      );
      carriedNote = `, scoped [${plan.subsystems.join(", ")}] on base ${anchor.commit} (${plan.paths.length} paths)`;
    } else if (receipt.tier === "release" && receipt.qualifiedCommit !== undefined) {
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
bun provenance.ts [--repo DIR] sign release --linux-x64 FILE --linux-arm64 FILE --macos-arm64 FILE [--qualified-commit REV | --base-commit REV] [--key FILE] [--out FILE]
bun provenance.ts [--repo DIR] plan --base REV [--commit REV] [--json]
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
          "base-commit": string,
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
          baseCommit: values["base-commit"],
          qualifiedCommit: values["qualified-commit"],
          key: values.key,
          out: values.out,
          reports,
        });
        return `signed: tier ${tier}, tree ${receipt.tree}, commit ${receipt.commit}`;
      };
    } else if (command === "plan") {
      const { values } = parseArgs({
        args,
        options: {
          base: string,
          commit: string,
          json: { type: "boolean" },
          "require-scoped": { type: "boolean" },
          "github-output": { type: "boolean" },
        },
      });
      if (!values.base) throw Error("plan needs --base REV");
      const base = values.base;
      run = () => {
        const anchor = resolveBaseAnchor(repo, base);
        const plan = planScopedDelta(repo, anchor.commit, values.commit ?? "HEAD");
        if (values["require-scoped"] && plan.kind !== "scoped") {
          throw Error(
            plan.kind === "full"
              ? `scoped qualification refused: core paths changed (${plan.corePaths.join(", ")})`
              : `only carry-forward paths changed since ${plan.baseCommit}; no scoped qualification run needed`,
          );
        }
        if (values["github-output"]) {
          if (plan.kind !== "scoped") throw Error("--github-output requires a scoped plan");
          const out = process.env.GITHUB_OUTPUT;
          if (!out) throw Error("Missing GITHUB_OUTPUT");
          appendFileSync(
            out,
            `base_commit=${plan.baseCommit}\nbase_tree=${plan.baseTree}\nsubsystems=${plan.subsystems.join(",")}\nfilter=${plan.filter}\n`,
          );
        }
        if (values.json) return JSON.stringify(plan);
        if (plan.kind === "scoped") {
          return `scoped: [${plan.subsystems.join(", ")}] (${plan.paths.length} paths) filter=${plan.filter}`;
        }
        if (plan.kind === "carry-forward") {
          return `carry-forward: ${plan.paths.length} non-binary paths since ${plan.baseCommit}`;
        }
        return `full: core paths changed (${plan.corePaths.join(", ")})`;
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
