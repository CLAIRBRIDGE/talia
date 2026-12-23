import { expect, test } from "bun:test";
import { gateMatrix, provider } from "./runners.ts";

test("Release qualification keeps the native platform order, cost class and pinned nextest artifacts", () => {
  const platforms = gateMatrix("all").include;
  expect(platforms.map(({ platform, hosted, burst }) => [platform, hosted, burst])).toEqual([
    ["linux-x64", "ubuntu-24.04", "blacksmith-32vcpu-ubuntu-2404"],
    ["linux-arm64", "ubuntu-24.04-arm", "blacksmith-32vcpu-ubuntu-2404-arm"],
    ["macos-arm64", "macos-15", "blacksmith-12vcpu-macos-15"],
  ]);
  expect(platforms.map(({ single }) => single)).toEqual([
    "blacksmith-4vcpu-ubuntu-2404",
    "blacksmith-4vcpu-ubuntu-2404-arm",
    "blacksmith-6vcpu-macos-15",
  ]);
  expect(platforms.map(({ shard }) => shard)).toEqual([
    "blacksmith-8vcpu-ubuntu-2404",
    "blacksmith-8vcpu-ubuntu-2404-arm",
    "blacksmith-6vcpu-macos-15",
  ]);
  expect(gateMatrix("non-local").include).toEqual(platforms.slice(1));
  for (const item of platforms) {
    expect(gateMatrix(item.platform).include).toEqual([item]);
    expect(item["nextest-asset"]).toStartWith("cargo-nextest-0.9.150-");
    expect(item["nextest-sha256"]).toMatch(/^[a-f0-9]{64}$/);
  }
  for (const invalid of [undefined, "", "all\nmode=vm", "macOS", "linux-*", "linux-arm64,linux-x64"]) {
    expect(() => gateMatrix(invalid)).toThrow("platform");
  }
});

test("only ordinary PR CI can request Blacksmith, never the private VM", () => {
  const env = { GITHUB_EVENT_NAME: "pull_request", DEFAULT_MODE: "blacksmith" };
  expect(provider(env)).toBe("blacksmith");
  expect(provider(env, "gate")).toBe("github");
  expect(provider({ ...env, GITHUB_EVENT_NAME: "pull_request_target" })).toBe("github");
  expect(
    provider({
      ...env,
      DEFAULT_MODE: "vm",
      PRIVATE: "true",
      PROTECTED: "true",
      GITHUB_REF: "refs/heads/main",
      VM_REPO: "org/repo",
      GITHUB_REPOSITORY: "org/repo",
    }),
  ).toBe("github");
});
