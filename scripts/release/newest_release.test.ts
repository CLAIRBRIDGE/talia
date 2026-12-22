import { expect, test } from "bun:test";
import { newest } from "./newest_release.ts";

test("a late patch on an older branch cannot replace the newer site", () => {
  expect(newest(["v0.7.0"])).toBe("v0.7.0");
  expect(newest(["v0.7.0", "v0.7.1", "v0.6.9"])).toBe("v0.7.1");
  expect(newest(["v0.7.0", "v0.7.0-beta.1"])).toBe("v0.7.0");
  expect(newest(["v1.1.0", "v0.9.7", "v1.0.3"])).toBe("v1.1.0");
  expect(newest(["v1.2.3", "v1.10.0", "v1.3.10"])).toBe("v1.10.0");
  expect(newest(["nightly", "v1", "v1.2.3"])).toBe("v1.2.3");
  expect(newest(["nightly", "", "1.2.3", "v3.0.1+build"])).toBeUndefined();
});

test("only canonical stable releases compete for the production site", () => {
  const invalid = [
    "v1.0.0-beta.10",
    "v1.0.0-rc.1",
    "v0.8.0+build",
    "v01.0.0",
    "v1.01.0",
    "v1.0.00",
    " v1.0.0",
    "v1.0.0 ",
  ];
  expect(newest(invalid)).toBeUndefined();
  expect(newest(["v0.7.0", ...invalid])).toBe("v0.7.0");
});

test("missing release pages cannot select a deployment", () => {
  const result = Bun.spawnSync([process.execPath, import.meta.dir + "/newest_release.ts"], {
    stdin: Buffer.from("[]"),
    env: { TAG: "v0.7.0", EVENT: "release", GITHUB_REF: "refs/tags/v0.7.0" },
  });
  expect(result.exitCode).toBe(1);
  expect(result.stderr.toString()).toContain("not a published stable release");
});
