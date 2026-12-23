import { expect, test } from "bun:test";
import { gateMatrix, provider, trustedPR } from "./runners.ts";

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

test("only CI may elect a maintainer's PR for the alternate provider", () => {
  const env = {
    REQUEST: "blacksmith",
    GITHUB_EVENT_NAME: "pull_request",
    SAME_REPOSITORY: "true",
    MAINTAINERS: "1",
    PR_AUTHOR_ID: "1",
    GITHUB_ACTOR_ID: "1",
    GITHUB_ACTOR: "a",
    GITHUB_TRIGGERING_ACTOR: "a",
  };
  expect(trustedPR(env)).toBe(true);
  for (const change of [
    { SAME_REPOSITORY: "false" },
    { PR_AUTHOR_ID: "2" },
    { GITHUB_ACTOR_ID: "2" },
    { GITHUB_TRIGGERING_ACTOR: "other" },
    { GITHUB_EVENT_NAME: "pull_request_target" },
    { MAINTAINERS: "" },
  ])
    expect(trustedPR({ ...env, ...change })).toBe(false);
  expect(provider(env)).toBe("blacksmith");
  expect(provider(env, "gate")).toBe("github");
});
