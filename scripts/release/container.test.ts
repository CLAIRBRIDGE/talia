import { afterEach, expect, test } from "bun:test";
import {
  appendFileSync,
  chmodSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { createTar, sha256 } from "./archive.ts";
import { build } from "./container.ts";
import { Z3_VERSION } from "./notices.ts";

const dirs: string[] = [];
afterEach(() => {
  for (const dir of dirs.splice(0)) rmSync(dir, { recursive: true, force: true });
});

async function fixture(platform = "linux-amd64", machine = platform === "linux-amd64" ? 62 : 183) {
  const assets = mkdtempSync(join(tmpdir(), "talia-image-test-"));
  dirs.push(assets);
  const src = join(assets, "src");
  mkdirSync(src);
  const target = platform === "linux-amd64" ? "x86_64-unknown-linux-gnu" : "aarch64-unknown-linux-gnu";
  const stem = `talia-0.7.0-${target}`;
  const tar = `${stem}.tar.gz`;
  const json = `${stem}.manifest.json`;
  const binary = Buffer.alloc(20);
  binary.set([127, 69, 76, 70, 2, 1]);
  binary.writeUInt16LE(machine, 18);
  writeFileSync(join(src, "talia"), binary);
  chmodSync(join(src, "talia"), 0o755);
  for (const file of ["LICENSE-APACHE", "LICENSE-MIT", "THIRD-PARTY-NOTICES.txt", "extra.txt"])
    writeFileSync(join(src, file), file);
  await createTar(join(assets, tar), src, stem);
  const describe = (file: string) => ({ sha256: sha256(file), size_bytes: statSync(file).size });
  const sha = "f".repeat(40);
  const manifest = {
    format: "talia-release-manifest-v1",
    package: { name: "talia", version: "0.7.0" },
    source: { revision: sha, tracked_changes: false },
    target,
    archive: { file: tar, format: "tar.gz", ...describe(join(assets, tar)) },
    tools: { z3: { linked: true, version: Z3_VERSION } },
    members: readdirSync(src).map((path) => ({
      path,
      ...describe(join(src, path)),
      executable: path === "talia",
      role: path === "talia" ? "talia" : undefined,
    })),
  };
  const sums = join(assets, "SHA256SUMS");
  function write() {
    writeFileSync(join(assets, json), JSON.stringify(manifest));
    writeFileSync(
      sums,
      `${[tar, json].map((file) => `${sha256(join(assets, file))}  ${file}\n`).join("")}${"e".repeat(64)}  talia-site-0.7.0.tar.gz\n`,
    );
  }
  write();
  return {
    inputs: { platform, tag: "v0.7.0", sha, assets, out: join(assets, "out") },
    manifest,
    write,
    sums,
    archive: join(assets, tar),
    metadata: join(assets, json),
  };
}

function fakeDocker(commands: string[][]) {
  return (args: string[], expected = 0) => {
    commands.push(args);
    if (args[0] === "build") {
      const context = args.at(-1) ?? "";
      expect(readdirSync(context).sort()).toEqual([
        "Dockerfile",
        "LICENSE-APACHE",
        "LICENSE-MIT",
        "THIRD-PARTY-NOTICES.txt",
        "dirs",
        "talia",
      ]);
      const file = readFileSync(join(context, "Dockerfile"), "utf8");
      expect(file).toMatch(/^FROM gcr\.io\/distroless\/cc-debian13:nonroot@sha256:[a-f0-9]{64}$/m);
      expect(file).toContain('ENTRYPOINT ["/usr/local/bin/talia"]');
    }
    if (args[1] === "inspect") return "65532:65532";
    if (args[0] !== "run") return "";
    expect(args).toContain("none");
    expect(args).toContain("--rm");
    expect(args.join(" ")).toContain("readonly");
    if (args.includes("--version")) return "Talia 0.7.0 (Rust/Pest)";
    if (args.includes("compile")) return "";
    const engine = args[args.indexOf("--engine") + 1];
    const broken = args.includes("broken.tal");
    expect(expected).toBe(broken ? 1 : 0);
    const actual = broken ? "Counterexample" : engine === "symbolic" ? "BoundedHolds" : "Holds";
    const bound = engine === "symbolic" ? Number(args[args.indexOf("--length") + 1]) : null;
    return JSON.stringify({ format: "talia-check-v1", jobs: [{ property: "nonnegative", actual, engine, bound }] });
  };
}

for (const arch of ["amd64", "arm64"]) {
  test(`builds only the checked Linux ${arch} files and saves after the smoke checks`, async () => {
    const { inputs } = await fixture(`linux-${arch}`);
    const commands: string[][] = [];
    await build(inputs, fakeDocker(commands));
    expect(commands[1]).toContain(`linux/${arch}`);
    expect(commands[1]).toContain("org.opencontainers.image.version=0.7.0");
    expect(commands[1]).toContain(`org.opencontainers.image.revision=${inputs.sha}`);
    expect(existsSync(commands[1].at(-1) ?? "")).toBe(false);
    expect(commands.filter((args) => args.includes("check"))).toHaveLength(3);
    expect(commands.at(-1)).toEqual([
      "save",
      "--output",
      join(inputs.out, `linux-${arch}.tar`),
      `localhost/talia:linux-${arch}`,
    ]);
  });
}

function unexpected(): never {
  throw Error("Docker called before validation");
}

test("rejects a malformed tag, revision, platform or release", async () => {
  const { inputs, manifest, write } = await fixture();
  for (const change of [{ tag: "v01.2.3" }, { tag: "v0.7.0-rc.1" }, { sha: "1234567" }, { platform: "linux-x64" }]) {
    await expect(build({ ...inputs, ...change }, unexpected)).rejects.toThrow(/Invalid tag|Unsupported/);
  }
  const original = structuredClone(manifest);
  for (const change of [
    { target: "aarch64-unknown-linux-gnu" },
    { package: { name: "talia", version: "0.6.0" } },
    { source: { revision: "e".repeat(40), tracked_changes: false } },
    { source: { revision: inputs.sha, tracked_changes: true } },
    { tools: { z3: { linked: false, version: Z3_VERSION } } },
    { archive: { ...manifest.archive, sha256: "a".repeat(64) } },
    { archive: { ...manifest.archive, size_bytes: 0 } },
  ]) {
    Object.assign(manifest, original, change);
    write();
    await expect(build(inputs, unexpected)).rejects.toThrow("Release manifest");
  }
});

test("rejects stale archive or manifest, duplicate, missing or invalid sums", async () => {
  const { inputs, archive, metadata, sums, write } = await fixture();
  appendFileSync(sums, "malformed\n");
  await expect(build(inputs, unexpected)).rejects.toThrow("SHA256SUMS");
  write();
  appendFileSync(sums, readFileSync(sums));
  await expect(build(inputs, unexpected)).rejects.toThrow("duplicate");
  writeFileSync(sums, `${"f".repeat(64)}  other.tar.gz\n`);
  await expect(build(inputs, unexpected)).rejects.toThrow("Checksum mismatch");
  write();
  appendFileSync(metadata, " ");
  await expect(build(inputs, unexpected)).rejects.toThrow("Checksum mismatch");
  write();
  appendFileSync(archive, "trailing");
  await expect(build(inputs, unexpected)).rejects.toThrow("Checksum mismatch");
});

test("rejects mismatched ELF even when its hashes agree", async () => {
  const { inputs } = await fixture("linux-arm64", 62);
  await expect(build(inputs, unexpected)).rejects.toThrow("ELF");
});

test("rejects missing notices and incorrect file digests even under a fresh manifest", async () => {
  const { inputs, manifest, write } = await fixture();
  const keep = manifest.members;
  manifest.members = keep.filter((file) => file.path !== "THIRD-PARTY-NOTICES.txt");
  write();
  await expect(build(inputs, unexpected)).rejects.toThrow("THIRD-PARTY-NOTICES");
  manifest.members = keep.map((file) => (file.path === "talia" ? { ...file, sha256: "0".repeat(64) } : file));
  write();
  await expect(build(inputs, unexpected)).rejects.toThrow("Invalid image member talia");
});

test("a bad image or missing Z3 result is never saved", async () => {
  for (const fail of ["existing", "root", "loader", "wrong-version", "symbolic"]) {
    const { inputs } = await fixture();
    const commands: string[][] = [];
    const run = fakeDocker(commands);
    await expect(
      build(inputs, (args, expected) => {
        if (fail === "existing" && args[1] === "ls") return "abc";
        if (fail === "root" && args[1] === "inspect") return "0";
        if (fail === "loader" && args.includes("--version")) throw Error("loader error");
        if (fail === "wrong-version" && args.includes("--version")) return "Talia 0.7.1";
        if (fail === "symbolic" && args.includes("symbolic")) return '{"format":"talia-check-v1","jobs":[]}';
        return run(args, expected);
      }),
    ).rejects.toThrow(/exists|nonroot|loader error|Wrong Talia|Missing symbolic/);
    expect(commands.some((args) => args[0] === "save")).toBe(false);
  }
});
