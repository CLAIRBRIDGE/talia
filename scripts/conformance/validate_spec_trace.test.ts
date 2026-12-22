import { expect, test } from "bun:test";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

const root = join(import.meta.dir, "../..");
const insert = "claim_fingerprint_until_insert";
const fixture = test.skipIf(process.platform === "win32");

type Marker = { action: string; [key: string]: unknown };

function generate(rows: Marker[], mode: "search" | "ordered") {
  const dir = mkdtempSync(join(tmpdir(), "talia-claim-log-"));
  const path = join(dir, "input.jsonl");
  const out = join(dir, "model.tal");
  try {
    writeFileSync(path, rows.map((row, seq) => JSON.stringify({ thread: -1, seq, ...row })).join("\n"));
    // Inspect only generation. The checker is deliberately unavailable after the model is written.
    const result = Bun.spawnSync(
      [
        "python3",
        "-B",
        "scripts/conformance/validate_spec_trace.py",
        "--map",
        `tests/self/parallel_search/trace/${mode}_map.json`,
        "--log",
        path,
        "--out",
        out,
        "--talia",
        "/usr/bin/false",
      ],
      { cwd: root },
    );
    expect(result.exitCode, result.stderr.toString()).toBe(2);
    return { model: existsSync(out) ? readFileSync(out, "utf8") : null, message: result.stdout.toString() };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function generated(events: Marker[], entryLookup = true) {
  return generate(
    [
      { action: "#run", workers: 1, entry_lookup: Number(entryLookup) },
      { action: "worker_search_run_fetch", source: 404, id: 0, index: 0 },
      ...events,
      { action: "worker_search_run_return", stopped: 0 },
    ],
    "search",
  );
}

fixture("direct replay uses observed ID timing independently of entry lookup", () => {
  const early = generated([{ action: insert, id: 1 }]);
  expect(early.model).toContain("const claim_id = True");
  expect(early.model).toContain("entry_id'[target[w]] == log_e.id");
  const late = generated([
    { action: insert, id: -1 },
    { action: "seen_entry_assign", id: 1 },
  ]);
  expect(late.model).toContain("const claim_id = False");
  expect(late.model).toContain("entry_lookup = True");
  const ordinary = generated([{ action: insert }, { action: "seen_entry_assign", id: 1 }], false);
  expect(ordinary.model).toContain("const claim_id = False");
  expect(ordinary.model).toContain("entry_lookup = False");
  expect(generated([]).model).toContain("const claim_id = False");
});

fixture("ambiguous and malformed insert IDs never produce an apparently checked model", () => {
  const bad = [
    [{ action: insert }],
    [{ action: insert, id: 1 }, { action: insert }],
    [
      { action: insert, id: -1 },
      { action: insert, id: 1 },
    ],
    ...[-2, "1", null, true, 0.5, 4294967295].map((id) => [{ action: insert, id }]),
  ];
  for (const events of bad) {
    const result = generated(events);
    expect(result.model).toBeNull();
    expect(result.message).toContain("UNDECIDED");
    expect(result.message).toContain("insert ID");
  }
  expect(generated([{ action: insert }], false).model).toBeNull();
});

const header = {
  action: "#run",
  ordered: 1,
  workers: 1,
  worker_pool: 1,
  dynamic: 1,
  arrival_order: 1,
  entry_lookup: 1,
};
const fetch = (index: number, source: number, id = index): Marker => ({
  action: "worker_search_run_fetch",
  source,
  id,
  index,
});
const complete = { action: "worker_search_run_return", stopped: 0 };
const end = { action: "worker_search_expand", target: -1, exit: 1 };
const publish = [
  { action: "worker_store_merge_states" },
  { action: "search_level_candidates" },
  { action: "parallel_publication_prepare" },
  { action: "ordered_search_run_published" },
];

function level(groups: [number, boolean][], stopped = false) {
  const rows: Marker[] = [header];
  let pos = 0;
  for (const [count, merged] of groups) {
    for (let i = 0; i < count; i++, pos++) rows.push(fetch(pos, pos + 500), end);
    rows.push(fetch(pos, -1));
    if (merged) rows.push(...publish);
  }
  if (!stopped) rows.push({ action: "search_lifecycle_next_frontier", count: 0 });
  rows.push({ ...complete, stopped: Number(stopped) });
  return generate(rows, "ordered");
}

fixture("ordered replay accepts either whole-level or per-batch publication at the real width", () => {
  for (const stopped of [false, true]) {
    const full = level(
      [
        [256, false],
        [1, true],
      ],
      stopped,
    );
    const split = level(
      [
        [256, true],
        [1, true],
      ],
      stopped,
    );
    expect(full.model).toContain("const publish_batches = False");
    expect(split.model).toContain("const publish_batches = True");
    expect(split.model).toContain("batch_states = 256");
  }
  for (const value of [
    level([
      [2, true],
      [1, true],
    ]),
    level([
      [256, false],
      [256, true],
      [1, true],
    ]),
  ]) {
    expect(value.model).toBeNull();
    expect(value.message).toContain("UNDECIDED");
  }
});

fixture("ordered IDs come from serial successor order even when a log publishes the second target first", () => {
  const rows = [
    header,
    fetch(0, 404),
    { action: "worker_search_expand", exit: 0, target: 80 },
    { action: "worker_search_expand", exit: 0, target: 10 },
    end,
    fetch(1, -1),
    ...publish.slice(0, -1),
    { action: "ordered_search_run_id", target: 10, id: 1 },
    { action: "worker_search_run_return", stopped: 1 },
  ];
  const { model } = generate(rows, "ordered");
  expect(model).toContain("const graph = {0: [1, 2], 1: [], 2: []}");
  expect(model).toMatch(/act: "ordered_search_run_id".*id: 1,.*target: 2/);
  expect(model).toContain("claim[log_e.source] == log_e.id");
  const reduced = [
    { ...header, workers: 2 },
    fetch(0, 404),
    end,
    fetch(1, 405),
    end,
    fetch(2, -1),
    ...publish,
    complete,
  ];
  expect(generate(reduced, "ordered").message).toContain("reduced ordered worker pool");
});
