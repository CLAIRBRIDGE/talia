import { expect, test } from "bun:test";
import { mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { packRuntime, runtimeFiles } from "./runtime_archive.ts";

test("only Nextest metadata, native test executables and dynamic runtime files can be transferred", async () => {
  const dir = mkdtempSync(join(tmpdir(), "runtime-"));
  try {
    const put = (name: string) => {
      const path = join(dir, name);
      mkdirSync(dirname(path), { recursive: true });
      writeFileSync(path, name);
    };
    for (const name of [
      "target/test-fast/build/z3-sys-123/out/lib/libz3.a",
      "target/test-fast/build/z3-sys-123/out/include/z3.h",
      "target/test-fast/deps/libtalia.rlib",
      "target/nextest/libdirs/host/z3.so",
      "target/test-fast/deps/other-abc",
      ".env",
      "target/test-fast/deps/.secret",
      "target/test-fast/deps/it-abc.bak",
    ])
      put(name);
    expect(() => runtimeFiles(dir)).toThrow();
    symlinkSync(join(dir, ".env"), join(dir, "target/test-fast/deps/it-abc"));
    const wanted = [
      "target/nextest/cargo-metadata.json",
      "target/nextest/binaries-metadata.json",
      "target/nextest/libdirs/host/libstd-abc.dylib",
      "target/nextest/libdirs/host/libtest-abcd.so",
      "target/new-profile/deps/second_suite-abc",
      "target/test-fast/talia",
      "target/test-fast/deps/talia-abc",
      "target/test-fast/deps/it-def",
      "target/test-fast/deps/libtalia.so",
    ];
    for (const file of wanted) put(file);
    const metadata = (extra: string) =>
      writeFileSync(
        join(dir, "target/nextest/binaries-metadata.json"),
        JSON.stringify({
          "rust-build-meta": {
            "target-directory": "/fixture/target",
            "non-test-binaries": {
              talia: [
                { kind: "bin-exe", path: "test-fast/talia" },
                { kind: "dylib", path: "test-fast/deps/libtalia.rlib" },
                { kind: "dylib", path: "test-fast/deps/libtalia.so" },
              ],
            },
          },
          "rust-binaries": {
            it: { "binary-path": "/fixture/target/test-fast/deps/it-def" },
            talia: { "binary-path": "/fixture/target/test-fast/deps/talia-abc" },
            another: { "binary-path": extra },
          },
        }),
      );
    for (const file of [
      "test-fast/deps/it-abc",
      "test-fast/deps/missing",
      "test-fast/build/z3-sys-123/out/lib/libz3.a",
      "../outside",
      "test-fast/deps/.secret",
    ]) {
      metadata("/fixture/target/" + file);
      expect(() => runtimeFiles(dir)).toThrow();
    }
    metadata("/fixture/target/new-profile/deps/second_suite-abc");
    expect(runtimeFiles(dir)).toEqual(wanted.sort());
    const out = join(dir, "tests.tar.zst");
    expect(await packRuntime(dir, out)).toBeGreaterThan(0);
    const archive = new Bun.Archive(Bun.zstdDecompressSync(await Bun.file(out).arrayBuffer()));
    expect([...(await archive.files()).keys()].sort()).toEqual(wanted);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
