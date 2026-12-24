#!/usr/bin/env bun
import {
  chmodSync,
  copyFileSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  realpathSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { homedir, tmpdir } from "node:os";
import { basename, dirname, join, relative, resolve } from "node:path";
import { parseArgs } from "node:util";
import { checkBinary } from "../ci/check_test_hooks.ts";
import { createTar, createZip, sha256 } from "./archive.ts";
import { buildCommand, check, hostTarget, isLinuxGnu } from "./glibc_floor.ts";
import { type CargoPackage, readNotice, thirdPartyNotices, Z3_VERSION } from "./notices.ts";

export const ROOT = join(import.meta.dir, "../..");
export const RELEASE_DOCUMENTS = ["CHANGELOG.md", "docs/reference/known-limits.md"];
const TLC_VERSION = "1.7.4";
const TLC_JAR_SHA256 = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88";
const APALACHE_VERSION = "0.62.3";
const MANIFEST_FORMAT = "talia-release-manifest-v1";
const MACOS_TARGET = "13.3";

interface CargoMetadata {
  workspace_members: string[];
  packages: CargoPackage[];
}

type Environment = Record<string, string | undefined>;

function run(command: string[], { capture = false, env = process.env }: { capture?: boolean; env?: Environment } = {}) {
  const stdio = capture ? "pipe" : "inherit";
  const result = Bun.spawnSync(command, {
    cwd: ROOT,
    env,
    stdout: stdio,
    stderr: stdio,
  });
  if (!result.success) throw new Error(result.stderr?.toString().trim() || `${command.join(" ")} failed`);
  return result.stdout?.toString().trim() ?? "";
}

export function cargoMetadata(): CargoMetadata {
  return JSON.parse(run(["cargo", "metadata", "--locked", "--offline", "--format-version", "1"], { capture: true }));
}

export function rootPackage(metadata: CargoMetadata) {
  const members = new Set(metadata.workspace_members);
  const packages = metadata.packages.filter((pkg) => members.has(pkg.id) && pkg.name === "talia");
  if (packages.length !== 1) throw new Error(`expected one talia workspace package, found ${packages.length}`);
  return packages[0];
}

function canonicalPath(path: string) {
  let parent = path;
  while (!existsSync(parent) && parent !== dirname(parent)) parent = dirname(parent);
  return join(realpathSync(parent), relative(parent, path));
}

export function releaseBuildEnvironment(environment: Environment, workspace: string, sysroot: string) {
  const env = { ...environment };
  delete env.TALIA_PREBUILT_Z3_DIR;
  delete env.CMAKE;
  const cargoHome = resolve(workspace, env.CARGO_HOME ?? join(homedir(), ".cargo"));
  const prefixes = [
    [resolve(workspace), "/talia"],
    [join(cargoHome, "registry/src"), "/cargo/registry/src"],
    [join(cargoHome, "git"), "/cargo/git"],
    [resolve(sysroot), "/rust-toolchain"],
  ];
  if (env.CARGO_TARGET_DIR) prefixes.push([resolve(workspace, env.CARGO_TARGET_DIR), "/talia/target"]);
  const separator = "\x1f";
  const encoded = env.CARGO_ENCODED_RUSTFLAGS;
  const flags = encoded === undefined ? (env.RUSTFLAGS?.match(/\S+/g) ?? []) : encoded ? encoded.split(separator) : [];
  for (const [source, destination] of prefixes) {
    for (const path of new Set([source, canonicalPath(source)]))
      flags.push(`--remap-path-prefix=${path}=${destination}`);
  }
  env.CARGO_ENCODED_RUSTFLAGS = flags.join(separator);
  return env;
}

const firstModel = `state n

init {
  n = 0
}

action tick {
  require n < 3
  next {
    n' = n + 1
  }
}

step {
  tick
}

invariant small {
  n <= 3
}

spec main {
  allow Deadlock
}
`;

const links = /\[!\[[^\]]*\]\([^)]+\)\]\([^)]+\)|!?\[[^\]]*\]\([^)]+\)/g;
const mediaLine = /^(?:https?:\/\/|\/)\S+$/;

function finishExcerptBlock(lines: string[]) {
  return lines.every((line) => line.trimStart().startsWith("- ")) ? lines.join("\n") : lines.join(" ");
}

export function readmeExcerpt(version: string, readme = readFileSync(join(ROOT, "README.md"), "utf8")) {
  const paragraphs: string[] = [];
  let current: string[] = [];
  let htmlDepth = 0;
  for (const line of readme.split(/\r\n?|\n/)) {
    if (line.startsWith("```")) break;
    const trimmed = line.trim();
    if (htmlDepth > 0 || /^<(?:div|picture)\b/i.test(trimmed)) {
      if (current.length) {
        paragraphs.push(finishExcerptBlock(current));
        current = [];
        if (paragraphs.length === 2) break;
      }
      htmlDepth += (trimmed.match(/<(?:div|picture)\b/gi) ?? []).length;
      htmlDepth -= (trimmed.match(/<\/(?:div|picture)>/gi) ?? []).length;
      if (htmlDepth < 0) htmlDepth = 0;
      continue;
    }
    if (
      trimmed.startsWith("#") ||
      trimmed.startsWith(">") ||
      mediaLine.test(trimmed) ||
      !/[^ /|·•-]/.test(trimmed.replace(links, ""))
    ) {
      if (current.length) paragraphs.push(finishExcerptBlock(current));
      current = [];
      if (paragraphs.length === 2) break;
    } else current.push(line);
  }
  if (current.length && paragraphs.length < 2) paragraphs.push(finishExcerptBlock(current));
  return [
    `Talia ${version}`,
    paragraphs.join("\n\n"),
    "Place the `talia` executable on PATH. Z3 is linked into Talia. To use TLC, run `talia setup`.",
    "First check: save this model as `counter.tal`, then run `talia check counter.tal`. It reports that the invariant `small` holds in 4 states.",
    firstModel.replace(/^(?=.)/gm, "    "),
  ].join("\n\n");
}

export function copyReleaseDocuments(root: string, staging: string) {
  for (const name of RELEASE_DOCUMENTS) {
    const source = join(root, name);
    if (!statSync(source, { throwIfNoEntry: false })?.isFile()) throw new Error(`release document ${name} is missing`);
    const destination = join(staging, name);
    mkdirSync(dirname(destination), { recursive: true });
    copyFileSync(source, destination);
  }
}

function gitSource() {
  try {
    const revision = run(["git", "rev-parse", "HEAD"], { capture: true });
    const status = run(["git", "status", "--porcelain", "--untracked-files=no"], { capture: true });
    return { revision, tracked_changes: Boolean(status) };
  } catch {
    return { revision: null, tracked_changes: null };
  }
}

function binaryName(target: string) {
  return target.includes("-windows-") ? "talia.exe" : "talia";
}

interface BuildOptions {
  environment?: Environment;
  runCommand?: typeof run;
  checkGlibc?: typeof check;
}

export function stageBinary(
  target: string,
  destination: string,
  { environment = process.env, runCommand = run, checkGlibc = check }: BuildOptions = {},
) {
  const fresh = mkdtempSync(join(dirname(dirname(destination)), "talia-package-target-"));
  try {
    const sysroot = runCommand(["rustc", "--print", "sysroot"], {
      capture: true,
    });
    const env = releaseBuildEnvironment({ ...environment, CARGO_TARGET_DIR: fresh }, ROOT, sysroot);
    delete env.CARGO_BUILD_BUILD_DIR;
    // CMake initializes its target from MACOSX_DEPLOYMENT_TARGET in a fresh build.
    delete env.CMAKE_OSX_DEPLOYMENT_TARGET;
    const mac = target === "aarch64-apple-darwin";
    if (mac) env.MACOSX_DEPLOYMENT_TARGET = MACOS_TARGET;
    else delete env.MACOSX_DEPLOYMENT_TARGET;
    runCommand(buildCommand(target), { env });
    const binary = join(fresh, target, "release", binaryName(target));
    const errors = checkBinary(binary);
    if (errors.length) throw new Error(`test-hooks: ${errors.join("\n")}`);
    if (isLinuxGnu(target)) checkGlibc(binary);
    if (mac) {
      const headers = runCommand(["otool", "-arch", "arm64", "-l", binary], { capture: true });
      const builds = headers.split(/^Load command \d+$/m).filter((block) => /^\s*cmd LC_BUILD_VERSION$/m.test(block));
      const minimum = builds[0]?.match(/^\s*minos\s+(\S+)/m)?.[1];
      if (builds.length !== 1 || !/^\s*platform\s+(1|macos)$/im.test(builds[0]) || minimum !== MACOS_TARGET) {
        throw new Error(
          `Expected one macOS ${MACOS_TARGET} LC_BUILD_VERSION, found ${builds.length} with minos ${minimum ?? "missing"}`,
        );
      }
    }
    copyFileSync(binary, destination);
    chmodSync(destination, 0o755);
  } finally {
    rmSync(fresh, { recursive: true, force: true });
  }
}

function releaseTools() {
  const toolchain = readFileSync(join(ROOT, "proofs/lean-toolchain"), "utf8").trim();
  const version = toolchain.includes(":v") ? toolchain.slice(toolchain.indexOf(":v") + 2) : toolchain;
  return {
    apalache: { role: "compatibility baseline", version: APALACHE_VERSION },
    lean: { toolchain, version },
    tlc: {
      jar: `tla2tools-${TLC_VERSION}.jar`,
      sha256: TLC_JAR_SHA256,
      version: TLC_VERSION,
    },
    z3: { license: "MIT", linked: true, version: Z3_VERSION },
  };
}

function stagingMembers(staging: string, binary: string) {
  const files = new Bun.Glob("**/*").scanSync({
    cwd: staging,
    dot: true,
    onlyFiles: true,
  });
  return Array.from(files, (file) => file.replaceAll("\\", "/"))
    .sort()
    .map((path) => {
      const file = join(staging, path);
      const executable = path === binary;
      return {
        executable,
        path,
        role: executable ? "talia" : undefined,
        sha256: sha256(file),
        size_bytes: statSync(file).size,
      };
    });
}

export async function buildRelease(output: string) {
  const out = resolve(output);
  mkdirSync(dirname(out), { recursive: true });
  mkdirSync(out);
  const target = hostTarget();
  const metadata = cargoMetadata();
  const pkg = rootPackage(metadata);
  const rootName = `talia-${pkg.version}-${target}`;
  const format = target.includes("-windows-") ? "zip" : "tar.gz";
  const archive = join(out, `${rootName}.${format}`);
  const manifestPath = join(out, `${rootName}.manifest.json`);
  const tools = releaseTools();
  const temporary = mkdtempSync(join(tmpdir(), "talia-release-"));
  let members: ReturnType<typeof stagingMembers>;
  let thirdPartyPackages: number;
  try {
    const staging = join(temporary, rootName);
    mkdirSync(staging);
    const binary = binaryName(target);
    stageBinary(target, join(staging, binary));
    const { text, packages } = thirdPartyNotices(
      metadata,
      pkg.id,
      readNotice(join(ROOT, "vendor/z3/LICENSE.txt")),
      readNotice(join(ROOT, "serve-ui/THIRD-PARTY.txt")),
      readNotice(join(ROOT, "libraries/LICENSE.CommunityModules")),
      readNotice(join(ROOT, "libraries/tla/standard/LICENSE")),
    );
    thirdPartyPackages = packages.length + 1;
    for (const name of ["LICENSE-APACHE", "LICENSE-MIT"]) copyFileSync(join(ROOT, name), join(staging, name));
    writeFileSync(join(staging, "THIRD-PARTY-NOTICES.txt"), text);
    writeFileSync(join(staging, "TOOLCHAIN.json"), `${JSON.stringify(tools, null, 2)}\n`);
    writeFileSync(join(staging, "README.txt"), readmeExcerpt(pkg.version));
    copyReleaseDocuments(ROOT, staging);
    members = stagingMembers(staging, binary);
    if (format === "zip") await createZip(archive, staging, rootName, new Set([binary]));
    else await createTar(archive, staging, rootName);
  } finally {
    rmSync(temporary, { recursive: true, force: true });
  }
  const manifest = {
    archive: {
      file: basename(archive),
      format,
      sha256: sha256(archive),
      size_bytes: statSync(archive).size,
    },
    format: MANIFEST_FORMAT,
    generated_at: new Date().toISOString().replace("Z", "000+00:00"),
    members,
    package: { name: pkg.name, version: pkg.version },
    source: gitSource(),
    target,
    third_party_packages: thirdPartyPackages,
    tools,
    unfinished: ["Native release qualification is required separately on every target."],
  };
  writeFileSync(manifestPath, `${JSON.stringify(manifest, null, 2)}\n`);
  const sums = join(out, "SHA256SUMS");
  writeFileSync(
    sums,
    `${manifest.archive.sha256}  ${basename(archive)}\n${sha256(manifestPath)}  ${basename(manifestPath)}\n`,
  );
  console.log(`Built ${archive}`);
  console.log(`Manifest ${manifestPath}`);
  console.log(`Checksums ${sums}`);
  return manifest;
}

async function main(args: string[]) {
  let values: { out?: string; help?: boolean };
  try {
    values = parseArgs({
      args,
      options: {
        out: { type: "string" },
        help: { type: "boolean", short: "h" },
      },
    }).values;
    if (values.help) {
      console.log(
        "build_release.ts --out DIR\nBuild a host-native release archive, manifest and SHA256SUMS in a new directory. Cargo runs locked and offline.",
      );
      return 0;
    }
    if (!values.out) throw new Error("the following arguments are required: --out");
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    return 2;
  }
  try {
    await buildRelease(values.out);
    return 0;
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    return 1;
  }
}

if (import.meta.main) process.exitCode = await main(Bun.argv.slice(2));
