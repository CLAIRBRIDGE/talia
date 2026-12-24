import { expect, test } from "bun:test";
import { resolve } from "node:path";
import { checks } from "./checks.ts";

const wasm = { cmd: ["rustup", "target", "add", "wasm32-unknown-unknown"] };

test("workbench preflight requires Java and a TLC file even if another job installed them", () => {
  const env = { TALIA_JAVA: process.execPath, TALIA_TLC_JAR: import.meta.path };
  expect(checks("ui-tlc", env)).toEqual([{ cmd: [process.execPath, "-version"] }]);
  for (const invalid of [undefined, "", import.meta.dir, import.meta.path + ".missing"]) {
    expect(() => checks("ui-tlc", { ...env, TALIA_JAVA: invalid })).toThrow("TALIA_JAVA");
    expect(() => checks("ui-tlc", { ...env, TALIA_TLC_JAR: invalid })).toThrow("TALIA_TLC_JAR");
  }
});

test("manual previews and remaining checks use the same base without running the preview", () => {
  const BASE = "b".repeat(40);
  const TALIA_BIN = "target/ci-release/talia";
  const binary = resolve(TALIA_BIN);
  const selector = ["bun", "scripts/testing/select_tests.ts"];
  const changed = [...selector, "--changed", BASE + "..HEAD", "--ci"];
  expect(checks("preview", { BASE: "" })).toEqual([{ cmd: [...selector, "--unit", "all"] }]);
  expect(checks("preview", { BASE })).toEqual([{ cmd: changed }]);
  expect(checks("remaining", { BASE: "", LANE: "local", TALIA_BIN })).toEqual([
    wasm,
    { cmd: ["just", "test-unit", "all"], binary, fuzzBinary: binary },
  ]);
  for (const LANE of ["local", "extras"]) {
    expect(checks("remaining", { BASE, LANE, TALIA_BIN })).toEqual([
      wasm,
      { cmd: [...changed, "--lane", LANE, "--run"], binary, fuzzBinary: binary },
    ]);
    expect(checks("remaining", { BASE, LANE, TALIA_BIN, CHECK_WASM: "false" })).toEqual([
      { cmd: [...changed, "--lane", LANE, "--run"], binary, fuzzBinary: binary },
    ]);
  }
  expect(checks("remaining", { BASE, LANE: "extras", TALIA_BIN: "/path with spaces/talia" })).toEqual([
    wasm,
    {
      cmd: [...changed, "--lane", "extras", "--run"],
      binary: resolve("/path with spaces/talia"),
      fuzzBinary: resolve("/path with spaces/talia"),
    },
  ]);
  expect(checks("remaining", { BASE, LANE: "extras", TALIA_BIN, TALIA_FUZZ_BIN: "custom/talia" })).toEqual([
    wasm,
    {
      cmd: [...changed, "--lane", "extras", "--run"],
      binary,
      fuzzBinary: resolve("custom/talia"),
    },
  ]);
  for (const base of [undefined, "--unit=all", BASE + "\n", "0", "HEAD"])
    expect(() => checks("preview", { BASE: base })).toThrow("BASE");
  for (const LANE of [undefined, "tools", "local\n"])
    expect(() => checks("remaining", { BASE, LANE, TALIA_BIN })).toThrow("LANE");
  expect(() => checks("remaining", { BASE, LANE: "extras" })).toThrow("TALIA_BIN");
  expect(() => checks("unknown", {})).toThrow("Expected");
});

test("record checks reuse the built CLI from the site directory and leave full site checks intact", () => {
  for (const TALIA_BIN of ["target/ci-release/talia", "/path with spaces/talia"]) {
    expect(checks("records", { CHECK_SITE: "true", TALIA_BIN })).toEqual([wasm, { cmd: ["just", "site-check"] }]);
    const options = { cwd: "site", binary: resolve(TALIA_BIN) };
    expect(checks("records", { CHECK_SITE: "false", TALIA_BIN })).toEqual([
      { ...options, cmd: ["bun", "install", "--frozen-lockfile"] },
      { ...options, cmd: ["bun", "run", "talia:verify"] },
      { ...options, cmd: ["bun", "run", "check-doc-reports"] },
    ]);
  }
  for (const value of [undefined, "", "yes"])
    expect(() => checks("records", { CHECK_SITE: value, TALIA_BIN: "binary" })).toThrow("CHECK_SITE");
  expect(() => checks("records", { CHECK_SITE: "false" })).toThrow("TALIA_BIN");
});
