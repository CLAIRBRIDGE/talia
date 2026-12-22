import { expect, test } from "bun:test";
import { failureFilter, failures, parseFocused, verifyFailures } from "./gate_failures.ts";
import { key, schedule } from "./matrix.ts";

const a = { binary: "talia", name: "explore::tests::a" };
const b = { binary: "talia::it", name: "explore::tests::a" };
const tool = { binary: "talia::it", name: "solver::tool_apalache::case_b" };
const row = { platform: "linux-arm64", lane: "release" as const, ...a };
const json = (...tests: unknown[]) => JSON.stringify({ version: 1, tests });

test("a selection is local to a platform and profile, including hooks-only platforms", () => {
  const tests = [
    { ...row, ...b },
    { ...row, ...tool },
    row,
    { ...row, platform: "macos-arm64", lane: "hooks" as const },
    { ...row, platform: "linux-x64" },
  ];
  const input = JSON.stringify({ version: 1, tests }, null, 2);
  expect(parseFocused(input)).toEqual({ version: 1, tests });
  expect(failures("linux-arm64", "release", input)).toEqual([b, tool, a]);
  expect(failures("linux-arm64", "hooks", input)).toEqual([]);
  expect(failures("macos-arm64", "release", input)).toEqual([]);
  expect(failures("macos-arm64", "hooks", input)).toEqual([a]);
  expect(failures("linux-x64", "release", input)).toEqual([a]);
  expect(() => failures("linux-x64", "release", json(row))).toThrow();
});

test("the expression binds each complete name to its own binary and preserves JVM isolation", () => {
  expect(failureFilter([b, a])).toBe(
    "(binary_id(=talia) & test(=explore::tests::a)) | (binary_id(=talia::it) & test(=explore::tests::a))",
  );
  expect(failureFilter([a, b])).toBe(failureFilter([b, a]));
  const tasks = schedule("release", failureFilter([tool, a]), [tool, a], new Set([key(tool)]));
  expect(tasks.map(({ row }) => [row.count, row.single, row.jvm])).toEqual([
    [1, false, false],
    [1, true, true],
  ]);
  expect(`(${tasks[1].filter})`).toBe(failureFilter([tool]));
});

test("ignored, stale, extra, cross-binary and duplicate matches fail even with an unchanged count", () => {
  verifyFailures([a, b], [b, a]);
  verifyFailures([], []);
  for (const actual of [[], [a], [b, b], [a, b, tool], [a, tool], [a, { ...b, name: `${b.name}_slow` }]])
    expect(() => verifyFailures([a, b], actual)).toThrow();
  expect(() => verifyFailures([a, a], [a, b])).toThrow();
  expect(() => verifyFailures([], [a])).toThrow();
  expect(() => failureFilter([])).toThrow();
  expect(() => failureFilter([a, a])).toThrow();
});

test("malformed documents and duplicate fields fail before any selection", () => {
  for (const text of [
    "",
    "{}",
    "null",
    "[",
    json(),
    json(null),
    json(row, row),
    json({ ...row, extra: 1 }),
    json({ ...row, platform: "linux" }),
    json({ ...row, lane: "debug" }),
    json({ ...row, name: undefined }),
    json({ ...row, binary: "other" }),
    json(row).replace('"version":1', '"version":2'),
    json(row).replace('"version":1', '"version":1,"version":1'),
    json(row).replace('"lane":', '"lane":"hooks","lane":'),
    json(row).replace('"tests":', '"filter":"all()","tests":'),
    " ".repeat(65_535) + json(row),
  ])
    expect(() => parseFocused(text)).toThrow();
  const tests = Array.from({ length: 256 }, (_, i) => ({ ...row, name: `fixture::a${i}` }));
  expect(parseFocused(json(...tests)).tests).toHaveLength(256);
  expect(() => parseFocused(json(...tests, row))).toThrow();
});

test("a bad case fails even on a platform the caller did not ask for", () => {
  for (const name of [
    "",
    "a:",
    "a:::b",
    "a b",
    "a\nb",
    "a) | all()",
    "a::tool_lean::omitted",
    "tool_lean::plain",
    "a::tool_lean_ref::hidden",
    "tool_lean_ref::plain",
    "a.*",
    "$(id)",
  ]) {
    expect(() => failures("linux-arm64", "release", json(row, { ...row, platform: "macos-arm64", name }))).toThrow();
    expect(() => failureFilter([{ ...a, name }])).toThrow();
  }
  expect(() => failureFilter([{ ...a, binary: "talia) | all()" }])).toThrow();
});
