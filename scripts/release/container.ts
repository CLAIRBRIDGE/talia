#!/usr/bin/env bun
import {
  chmodSync,
  copyFileSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { sha256, unpack } from "./archive.ts";
import { Z3_VERSION } from "./notices.ts";

type Inputs = { platform: string; tag: string; sha: string; assets: string; out: string };
type Member = { path: string; sha256: string; size_bytes: number; role?: string; executable: boolean };
const model = `state value: Int
init { value = 0 }
step { next { value' = 1 } }
invariant nonnegative { value >= 0 }
spec main {}
`;

// SHA256SUMS covers all targets and the site. This job downloads only one native pair.
function verifyPair(assets: string, files: string[]) {
  const sums = new Map<string, string>();
  const lines = readFileSync(join(assets, "SHA256SUMS"), "utf8")
    .replace(/\r?\n$/, "")
    .split(/\r?\n/);
  for (const line of lines) {
    const match = /^([a-f0-9]{64}) {2}([a-zA-Z0-9_.+-]+)$/.exec(line);
    if (!match || sums.has(match[2])) throw new Error("Invalid or duplicate SHA256SUMS entry");
    sums.set(match[2], match[1]);
  }
  for (const file of files) {
    if (sums.get(file) !== sha256(join(assets, file))) throw new Error(`Checksum mismatch for ${file}`);
  }
}

async function prepare(inputs: Inputs, temp: string) {
  const { platform, tag, sha, assets } = inputs;
  if (platform !== "linux-amd64" && platform !== "linux-arm64") throw new Error("Unsupported image platform");
  if (!/^v(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/.test(tag) || !/^[0-9a-f]{40}$/.test(sha))
    throw new Error("Invalid tag or revision");
  const version = tag.slice(1);
  const amd64 = platform === "linux-amd64";
  const target = amd64 ? "x86_64-unknown-linux-gnu" : "aarch64-unknown-linux-gnu";
  const stem = `talia-${version}-${target}`;
  const tar = `${stem}.tar.gz`;
  const manifest = `${stem}.manifest.json`;
  verifyPair(assets, [tar, manifest]);
  const archive = join(assets, tar);
  const m = JSON.parse(readFileSync(join(assets, manifest), "utf8"));
  if (
    m?.format !== "talia-release-manifest-v1" ||
    m.target !== target ||
    m.package?.name !== "talia" ||
    m.package.version !== version ||
    m.source?.revision !== sha ||
    m.source.tracked_changes !== false ||
    m.archive?.file !== tar ||
    m.archive.format !== "tar.gz" ||
    m.archive.sha256 !== sha256(archive) ||
    m.archive.size_bytes !== statSync(archive).size ||
    m.tools?.z3?.linked !== true ||
    m.tools.z3.version !== Z3_VERSION ||
    !Array.isArray(m.members)
  )
    throw new Error("Release manifest does not match the requested binary");
  const members: Member[] = m.members;
  if (members.filter((member) => member.role === "talia" || member.executable).length !== 1)
    throw new Error("Expected one Talia executable");
  const unpacked = join(temp, "unpacked");
  const context = join(temp, "context");
  mkdirSync(unpacked);
  mkdirSync(context);
  await unpack(archive, unpacked);
  // Never pass the archive itself, the source checkout or credentials to Docker.
  for (const name of ["talia", "LICENSE-APACHE", "LICENSE-MIT", "THIRD-PARTY-NOTICES.txt"]) {
    const files = members.filter((member) => member.path === name);
    const file = join(unpacked, stem, name);
    const stat = statSync(file);
    const binary = name === "talia";
    if (
      files.length !== 1 ||
      files[0].executable !== binary ||
      (binary && files[0].role !== "talia") ||
      !stat.isFile() ||
      !stat.size ||
      files[0].size_bytes !== stat.size ||
      files[0].sha256 !== sha256(file)
    )
      throw new Error(`Invalid image member ${name}`);
    copyFileSync(file, join(context, name));
  }
  const elf = Buffer.from(await Bun.file(join(context, "talia")).slice(0, 20).bytes());
  if (
    elf.length !== 20 ||
    !elf.subarray(0, 6).equals(Buffer.from([127, 69, 76, 70, 2, 1])) ||
    elf.readUInt16LE(18) !== (amd64 ? 62 : 183)
  )
    throw new Error("Wrong ELF architecture");
  for (const dir of ["work", "home/nonroot/.cache"]) {
    mkdirSync(join(context, "dirs", dir), { recursive: true });
  }
  copyFileSync(join(import.meta.dir, "../../Dockerfile"), join(context, "Dockerfile"));
  return { context, version };
}

function docker(args: string[], expected = 0) {
  const result = Bun.spawnSync(["docker", ...args], { timeout: 300_000 });
  const output = result.stdout.toString().trim();
  if (result.exitCode !== expected || result.exitedDueToTimeout)
    throw new Error(
      `docker ${args.join(" ")} returned ${result.exitCode}, expected ${expected}\n${output}\n${result.stderr}`,
    );
  return output;
}

function smoke(image: string, version: string, temp: string, run: typeof docker) {
  const mount = join(temp, "models");
  mkdirSync(mount);
  chmodSync(mount, 0o755);
  for (const [name, source] of [
    ["model.tal", model],
    ["broken.tal", model.replace(">=", "==")],
  ]) {
    const file = join(mount, name);
    writeFileSync(file, source);
    chmodSync(file, 0o644);
  }
  const cli = (args: string[], status = 0, target = "/work") =>
    run(
      [
        "run",
        "--rm",
        "--network",
        "none",
        "--mount",
        `type=bind,source=${mount},target=${target},readonly`,
        image,
        ...args,
      ],
      status,
    );
  if (run(["image", "inspect", "--format", "{{.Config.User}}", image]) !== "65532:65532")
    throw new Error("Expected the nonroot user");
  if (!cli(["--version"]).startsWith(`Talia ${version} `)) throw new Error("Wrong Talia version");
  cli(["compile", "/models/model.tal", "--out", "compiled"], 0, "/models");
  for (const [engine, name, actual, status] of [
    ["native", "model.tal", "Holds", 0],
    ["symbolic", "model.tal", "BoundedHolds", 0],
    ["native", "broken.tal", "Counterexample", 1],
  ] as const) {
    const output = cli(
      [
        "check",
        name,
        "--engine",
        engine,
        "--json",
        "--profile",
        "/tmp/profile",
        "--engine-log",
        "/home/nonroot/.cache/engine.log",
        "--engine-log-counters",
        ...(engine === "symbolic" ? ["--length", "10"] : []),
      ],
      status,
    );
    const report = JSON.parse(output);
    if (
      report.format !== "talia-check-v1" ||
      !report.jobs.some(
        (job: { property: string; engine: string; actual: string; bound: number }) =>
          job.property === "nonnegative" &&
          job.engine === engine &&
          job.actual === actual &&
          (engine !== "symbolic" || job.bound === 10),
      )
    )
      throw new Error(`Missing ${engine} ${actual} result\n${output}`);
    console.log(`${image} ${engine} ${name} returned ${actual} (exit ${status})`);
  }
}

export async function build(inputs: Inputs, run = docker) {
  const temp = mkdtempSync(join(tmpdir(), "talia-container-"));
  try {
    const { context, version } = await prepare(inputs, temp);
    const { platform, sha, out } = inputs;
    const image = `localhost/talia:${platform}`;
    if (run(["image", "ls", "--filter", `reference=${image}`, "--format", "{{.ID}}"]))
      throw new Error(`Image tag already exists: ${image}`);
    mkdirSync(out);
    run([
      "build",
      "--platform",
      platform.replace("-", "/"),
      "--network",
      "none",
      "--tag",
      image,
      "--label",
      `org.opencontainers.image.version=${version}`,
      "--label",
      `org.opencontainers.image.revision=${sha}`,
      "--label",
      "org.opencontainers.image.source=https://github.com/CLAIRBRIDGE/talia",
      context,
    ]);
    smoke(image, version, temp, run);
    run(["save", "--output", join(out, `${platform}.tar`), image]);
  } finally {
    rmSync(temp, { recursive: true, force: true });
  }
}

if (import.meta.main) {
  const string = { type: "string" } as const;
  const { positionals, values } = parseArgs({
    allowPositionals: true,
    options: { platform: string, tag: string, sha: string, assets: string, out: string },
  });
  const { platform, tag, sha, assets, out } = values;
  if (positionals.length !== 1 || positionals[0] !== "build" || !platform || !tag || !sha || !assets || !out)
    throw new Error("Expected build --platform PLATFORM --tag TAG --sha SHA --assets DIR --out DIR");
  await build({ platform, tag, sha, assets: resolve(assets), out: resolve(out) });
}
