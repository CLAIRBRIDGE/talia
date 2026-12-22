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

test("prerelease labels follow semantic version precedence", () => {
  expect(newest(["v1.0.0-beta.1", "v1.0.0-beta.2", "v1.0.0-beta.10"])).toBe("v1.0.0-beta.10");
  expect(newest(["v1.0.0", "v1.0.0-beta.2", "v1.0.0-rc.1"])).toBe("v1.0.0");
  expect(newest(["v1.0.0-beta.2", "v1.0.0-beta", "v1.0.0-alpha.9"])).toBe("v1.0.0-beta.2");
  expect(newest(["v1.0.0-beta.a", "v1.0.0-beta.42"])).toBe("v1.0.0-beta.a");
});

test("no release on stdin fails the deployment step", () => {
  const result = Bun.spawnSync([process.execPath, import.meta.dir + "/newest_release.ts"], {
    stdin: Buffer.from("nightly\n"),
  });
  expect(result.exitCode).toBe(1);
  expect(result.stderr.toString()).toContain("no release tag");
});
