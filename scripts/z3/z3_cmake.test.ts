import { expect, test } from "bun:test";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const wrapper = join(import.meta.dir, "z3_cmake.py");

test.skipIf(process.platform === "win32")("the CMake build inherits both Cargo jobserver descriptors", () => {
  const build = mkdtempSync(join(tmpdir(), "talia-jobserver-"));
  try {
    // Stand in for Cargo with a token on fd 3. The CMake stand-in must return it on fd 4.
    const result = Bun.spawnSync(
      [
        "sh",
        "-c",
        'exec 3<&0 4>&1; exec "$@"',
        "cargo",
        "python3",
        "-B",
        wrapper,
        "-c",
        'IFS= read -r token <&3 && printf "%s" "$token" >&4',
        "cmake",
        "--build",
        build,
      ],
      {
        env: { ...process.env, MAKEFLAGS: "-j --jobserver-auth=3,4", TALIA_REAL_CMAKE: "sh" },
        stdin: Buffer.from("+\n"),
        timeout: 5000,
      },
    );
    expect(result.exitCode, result.stderr.toString()).toBe(0);
    expect(result.stdout.toString()).toBe("+");
  } finally {
    rmSync(build, { recursive: true, force: true });
  }
});
