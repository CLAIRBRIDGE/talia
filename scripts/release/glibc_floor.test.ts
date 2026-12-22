import { expect, test } from "bun:test";
import { buildArgs, buildCommand, check, FLOOR, highestVersion, requiredVersions } from "./glibc_floor.ts";

const output = [
  "Dynamic Section:",
  "  NEEDED     libc.so.6",
  "Version References:",
  "  required from libm.so.6:",
  "    0x09691a75 0x00 09 GLIBC_2.2.5",
  "    0x06969189 0x00 07 GLIBC_2.29",
  "  required from libc.so.6:",
  "    0x09691a75 0x00 02 GLIBC_2.2.5",
  "    0x06969190 0x00 14 GLIBC_2.10",
  "    0x06969188 0x00 17 GLIBC_2.28",
].join("\n");

test("only GLIBC references count, including weak ones", () => {
  expect(requiredVersions(output)).toEqual(new Set(["2.2.5", "2.29", "2.10", "2.28"]));
  expect(highestVersion(output + "\nSymbols:\n    GLIBC_2.39")).toBe("2.29");
  expect(highestVersion(output + "\n    GLIBC_2.31")).toBe(FLOOR);
  expect(() => highestVersion(output + "\n    GLIBC_2.39\n    WEAK GLIBC_2.32")).toThrow(
    "needs GLIBC_2.32, GLIBC_2.39",
  );
});

test("compare all components numerically", () => {
  expect(highestVersion("Version References:\n  GLIBC_2.2.5 GLIBC_2.9 GLIBC_2.10")).toBe("2.10");
  expect(() => highestVersion(output + "\n  GLIBC_2.31.1")).toThrow("above the floor 2.31");
  expect(() => highestVersion(output, "2.28")).toThrow("GLIBC_2.29");
});

test("missing binaries and missing or invalid versions fail closed", () => {
  expect(() => check("/missing/talia")).toThrow("no such file");
  expect(() => highestVersion("Version References:\n GLIBCXX_3.4 GLIBC_PRIVATE")).toThrow("no GLIBC");
  expect(() => highestVersion(output, "2.y")).toThrow("invalid");
});

for (const triple of ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"]) {
  test(triple + " uses Zig to link against glibc 2.31", () => {
    const expected = [
      "cargo",
      "zigbuild",
      "--release",
      "--locked",
      "--offline",
      "--target",
      triple + ".2.31",
      "--bin",
      "talia",
    ];
    expect(buildArgs(["--bin", "talia"], () => triple)).toEqual(expected);
    expect(buildArgs(["--target", triple, "--bin", "talia"])).toEqual(expected);
    expect(buildArgs(["--bin", "talia", "--target=" + triple])).toEqual(expected);
  });
}
test("native Cargo for non-GNU targets", () => {
  for (const target of ["aarch64-apple-darwin", "x86_64-unknown-linux-musl"])
    expect(buildCommand(target)).toEqual(["cargo", "build", "--release", "--locked", "--offline", "--target", target]);
});
test("missing or competing targets fail before Cargo runs", () => {
  for (const args of [["--target"], ["--target", "--bin"], ["--target=a", "--target", "b"]])
    expect(() => buildArgs(args)).toThrow("target");
});
