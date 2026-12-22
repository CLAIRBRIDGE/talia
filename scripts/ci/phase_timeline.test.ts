import { afterEach, beforeEach, expect, test } from "bun:test";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import type { timeline } from "./phase_timeline.ts";

type Summary = Awaited<ReturnType<typeof timeline>>["summary"];
const script = join(import.meta.dir, "./phase_timeline.ts");
let dir: string;
beforeEach(() => {
  dir = mkdtempSync(join(tmpdir(), "talia-timeline-"));
});
afterEach(() => {
  if (dir) rmSync(dir, { recursive: true, force: true });
});

function run(events: readonly unknown[], ...args: string[]) {
  const log = join(dir, "engine.jsonl");
  writeFileSync(log, events.map((event) => JSON.stringify(event)).join("\n"));
  return Bun.spawnSync([process.execPath, script, log, dir, ...args]);
}

const read = (file: string) => readFileSync(join(dir, file), "utf8");
const spans = (...rows: number[][]) => ({ event: "phase_spans", rows });
const span = (kind: number, who: number, a: number, b: number, level = 0) => [kind, who, a * 1e6, b * 1e6, level];

test("out-of-order worker events split dispatch, expansion and join, integrating overlapping parks", () => {
  const result = run(
    [
      { event: "search", ms: 1 },
      spans(span(34, 2, 700, 1000), span(30, 2, 300, 700), span(34, 2, 0, 300)),
      spans(
        span(5, 0, 0, 1000),
        span(1, 0, 0, 1000, 7),
        span(30, 1, 200, 800),
        span(34, 1, 0, 200),
        span(34, 1, 800, 1000),
      ),
      { event: "search", ms: 999 },
    ],
    "--strict",
  );
  expect(result.exitCode).toBe(0);
  const report: Summary = JSON.parse(read("summary.json"));
  expect(report).toMatchObject({
    search_ms: 999,
    spans: 8,
    workers: 2,
    window_s: 1,
    remainder_ok: true,
    parked_worker_s: 1,
    expand_worker_s: 1,
    all_parked_wall_s: 0.4,
    worker_s_available: 2,
  });
  expect(report.by_phase.map((p) => [p.part, p.wall_s, p.parked_worker_s])).toEqual([
    ["expansion", 0.6, 0.2],
    ["dispatch", 0.2, 0.4],
    ["join", 0.2, 0.4],
  ]);
  expect(read("level-phases.csv")).toContain("\r\n7,1,1.000000,1.000000,1.000,0.400000");
  expect(read("workers.csv")).toContain("\r\n0,2,0.4,1,0.6,100.0\r\n1,2,0.6,1,0.4,100.0\r\n");
  expect(read("phase-totals.csv")).toContain("expansion,0.6,60.0,0.2,0.33,0.0");
  expect(result.stdout.toString()).toBe(`${read("phase-table.md")}\n`);
});

test("nested spans are exclusive and strict threshold is inclusive at five percent", () => {
  const events = (other: number) => [
    spans(span(1, 0, 0, 1000), span(3, 0, 0, 1000 - other), span(18, 0, 200, 300), span(34, 1, 0, 1000)),
  ];
  expect(run(events(50), "--strict").exitCode).toBe(0);
  const report: Summary = JSON.parse(read("summary.json"));
  expect(report.remainder_pct).toBe(5);
  expect(report.by_part.map((p) => [p.part, p.wall_s])).toEqual([
    ["read", 0.85],
    ["gc", 0.1],
    ["level", 0.05],
  ]);
  expect(run(events(51)).exitCode).toBe(0);
  expect(run(events(51), "--strict").exitCode).toBe(1);
  expect(read("phase-table.md")).toContain("OVER 5%");
});

test("a run without worker expansion counts as dispatch and rounds ties to even", () => {
  expect(run([spans(span(1, 0, 0, 1250), span(5, 0, 0, 1250), span(34, 1, 0, 1250))]).exitCode).toBe(0);
  expect(read("phase-table.md")).toContain("parked 1.2, expanding 0.0, available 1.2.");
  expect(JSON.parse(read("summary.json")).by_phase[0].part).toBe("dispatch");
});

test("invalid logs and missing worker data fail explicitly", () => {
  for (const [input, error] of [
    [[], "no phase_spans"],
    [[spans([1, 2, 3])], "Invalid phase_spans row"],
    [[spans(span(34, 1, 20, 10))], "Invalid phase_spans row"],
    [[spans(span(34, 1, 0, 100))], "No positive level window"],
    [[spans(span(1, 0, 0, 100))], "No worker spans"],
  ] as const) {
    const result = run(input);
    expect(result.exitCode).toBe(1);
    expect(result.stderr.toString()).toContain(error);
  }
  expect(run([], "--unknown").exitCode).toBe(1);
});
