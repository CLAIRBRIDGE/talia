import { afterEach, beforeEach, expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, statSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { zipSync } from "fflate";
import { createTar, createZip, safeDestination, sha256, unpack } from "./archive.ts";

let dir: string, stage: string, out: string;
beforeEach(() => {
  dir = mkdtempSync(join(tmpdir(), "talia-archive-"));
  stage = join(dir, "stage");
  out = join(dir, "out");
  mkdirSync(out);
  mkdirSync(join(stage, "bin"), { recursive: true });
  writeFileSync(join(stage, "bin/talia"), "abc", { mode: 0o755 });
  writeFileSync(join(stage, ".notice"), "license");
});
afterEach(() => rmSync(dir, { recursive: true, force: true }));

for (const format of ["tar.gz", "zip"]) {
  test("round trip preserves names, nested files and contents in " + format, async () => {
    const archive = join(dir, "talia." + format);
    if (format === "zip") await createZip(archive, stage, "talia", new Set(["bin/talia"]));
    else await createTar(archive, stage, "talia");
    await unpack(archive, out);
    const binary = join(out, "talia/bin/talia");
    expect(sha256(binary)).toBe("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    expect(readFileSync(join(out, "talia/.notice"), "utf8")).toBe("license");
    if (format === "tar.gz") expect(statSync(binary).mode & 0o100).toBeTruthy();
    await expect(unpack(archive, out)).rejects.toThrow("empty directory");
  });
}

test("reject ambiguous paths and archive types", async () => {
  for (const path of ["", "/", "C:/talia", "a\\b", "/abs", "a/../../b", "a/..", "a//b", ".", "a\0b"])
    expect(() => safeDestination(out, path)).toThrow("unsafe");
  await expect(unpack("archive.rar", out)).rejects.toThrow("unsupported");
});

test("zip members cannot escape", async () => {
  const path = join(dir, "bad.zip");
  writeFileSync(path, zipSync({ "../outside": Buffer.from("bad") }));
  await expect(unpack(path, out)).rejects.toThrow("unsafe");
});

test("tar members cannot introduce symlinks", async () => {
  const path = join(dir, "bad.tar.gz");
  symlinkSync("../../outside", join(stage, "link"));
  await createTar(path, stage, "fixture");
  await expect(unpack(path, out)).rejects.toThrow("unsafe");
});
