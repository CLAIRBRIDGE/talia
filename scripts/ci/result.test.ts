import { expect, test } from "bun:test";
import { type Jobs, verify } from "./result.ts";

test("CI result rejects missing, failed, cancelled and unexpected jobs for each route", () => {
  for (const [kind, pages, receipt, parallel, jobs] of [
    ["text", false, false, false, []],
    ["docs", true, false, false, ["site"]],
    ["engine", false, false, false, ["fast", "selected", "proofs"]],
    ["engine", false, false, true, ["fast", "partition"]],
    ["docs", false, true, false, ["linux-checked"]],
    ["workflow", false, true, false, ["linux-checked", "platforms", "glibc-floor"]],
  ] satisfies [string, boolean, boolean, boolean, string[]][]) {
    const expected = ["classify", "provenance", ...jobs];
    const needs: Jobs = Object.fromEntries(expected.map((name) => [name, { result: "success" }]));
    needs.classify.outputs = {
      class: kind,
      serve_ui: String(receipt),
      mode: "github",
      base: "b".repeat(40),
      records: "false",
      wasm: "false",
      site: "false",
      tools: "false",
      lean: "false",
      emitter: "false",
      rust: "false",
      recursion: "false",
      ui_only: "false",
      isolate: String(!pages),
      static: String(pages),
      pages: String(pages),
      proofs: String(expected.includes("proofs") || receipt),
      lanes: JSON.stringify(expected.includes("selected") || receipt ? ["default", "tools"] : []),
    };
    needs.provenance.outputs = { valid: String(receipt) };

    if (needs.fast && (parallel || expected.includes("selected"))) {
      const rows = (parallel ? ["default", "default"] : ["default", "tools"]).map((lane, i) => ({
        lane,
        id: lane + i,
        name: lane + i,
        single: false,
        count: 1,
        shard: parallel ? i + 1 : 0,
        lean: false,
        jvm: false,
      }));
      needs.fast.outputs = { suite: "123", matrix: JSON.stringify(rows), total: String(rows.length) };
    }
    expect(verify(needs, parallel).sort()).toEqual(expected.sort());
    for (const name of expected) {
      for (const result of ["skipped", "cancelled", "failure"]) {
        expect(() => verify({ ...needs, [name]: { ...needs[name], result } }, parallel)).toThrow();
      }
      const incomplete = { ...needs };
      delete incomplete[name];
      expect(() => verify(incomplete, parallel)).toThrow();
    }
    expect(() => verify({ ...needs, unexpected: { result: "success" } }, parallel)).toThrow();
  }
});

test("split checks require every selected lane and distinct runtime and model artifact IDs", () => {
  const lanes = ["default", "reports"];
  const rows = lanes.map((lane) => ({
    lane,
    id: lane,
    name: lane,
    single: false,
    count: 1,
    shard: 0,
    lean: false,
    jvm: false,
  }));
  const outputs = { suite: "345", models: "346", matrix: JSON.stringify(rows), total: "2" };
  const jobs: Jobs = {
    classify: {
      result: "success",
      outputs: {
        class: "engine",
        serve_ui: "false",
        static: "false",
        pages: "false",
        proofs: "false",
        lanes: JSON.stringify(lanes),
        isolate: "true",
      },
    },
    provenance: { result: "success", outputs: { valid: "false" } },
    fast: { result: "success", outputs },
    selected: { result: "success" },
  };
  expect(verify(jobs, false)).toContain("selected");
  for (const invalid of [
    { models: "" },
    { models: outputs.suite },
    { suite: undefined },
    { matrix: JSON.stringify([rows[0]]), total: "1" },
    { matrix: "[]" },
    { total: "3" },
  ])
    expect(() =>
      verify({ ...jobs, fast: { result: "success", outputs: { ...outputs, ...invalid } } }, false),
    ).toThrow();
});
