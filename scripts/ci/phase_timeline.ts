#!/usr/bin/env bun
import { createReadStream, writeFileSync } from "node:fs";
import { join } from "node:path";
import { createInterface } from "node:readline";

type Span = [kind: number, worker: number, start: number, end: number, level: number];
type Segment = [start: number, end: number, kind: number, level: number];
type Worker = {
  first: number;
  last: number;
  parks: number;
  parked: number;
  expansions: number;
  expanded: number;
};
type Totals = {
  wall: number;
  parked: number;
  all: number;
  runs: number;
  phases: Map<string, Totals>;
};

const LEVEL = 1,
  RUN = 5,
  EXPAND = 30,
  PARK = 34;
const DISPATCH = 40,
  EXPANSION = 41,
  JOIN_TAIL = 42;
const parts: Record<number, string> = {
  1: "level",
  2: "chunk",
  3: "read",
  4: "prep_filter",
  5: "run",
  8: "publish_pending",
  9: "merge_chunk",
  10: "seen_join",
  11: "sweep",
  12: "seen_move",
  13: "join_cand",
  14: "join_trim",
  15: "confirm",
  16: "confirm_a",
  18: "gc",
  19: "level_end",
  20: "writer_finish",
  21: "ram_merge",
  22: "fit",
  23: "to_disk",
  30: "inline_expand",
  40: "dispatch",
  41: "expansion",
  42: "join_tail",
};
const phases = {
  dispatch: ["dispatch"],
  expansion: ["expansion", "inline_expand"],
  join: ["join_tail", "publish_pending", "ram_merge", "fit", "join_cand", "join_trim", "seen_join"],
  confirm: ["confirm", "confirm_a"],
  sweep: ["sweep"],
  move: ["seen_move", "to_disk"],
  level_read: ["read"],
  level_write: ["merge_chunk", "writer_finish"],
  gc: ["gc"],
  prep_filter: ["prep_filter"],
  other: ["chunk", "level", "level_end", "run"],
};
const phaseOf = new Map(Object.entries(phases).flatMap(([phase, names]) => names.map((name) => [name, phase])));
function fixed(value: number, digits: number) {
  const tie = value * 2 ** (digits + 1);
  if (Number.isSafeInteger(tie) && tie % 4 === 1) {
    const scale = 10 ** digits;
    return (Math.floor(value * scale) / scale).toFixed(digits);
  }
  return value.toFixed(digits);
}
const round = (x: number, digits: number) => Number(fixed(x, digits));
const decimal = (n: number) => (Number.isInteger(n) ? n.toFixed(1) : String(n));

function lowerBound<T>(values: T[], matches: (value: T) => boolean) {
  let low = 0,
    high = values.length;
  while (low < high) {
    const middle = Math.floor((low + high) / 2);
    if (matches(values[middle])) high = middle;
    else low = middle + 1;
  }
  return low;
}

function splitRuns(main: Span[], expansions: Span[]) {
  expansions.sort((a, b) => a[2] - b[2]);
  for (const [, , start, end] of main.filter((row) => row[0] === RUN)) {
    let first = Infinity,
      last = -Infinity;
    let i = lowerBound(expansions, (row) => row[2] >= start);
    for (; i < expansions.length && expansions[i][2] <= end; i++) {
      const [, , a, b] = expansions[i];
      if (b > end) continue;
      first = Math.min(a, first);
      last = Math.max(b, last);
    }
    main.push([DISPATCH, 0, start, Math.min(end, first), 0]);
    if (first !== Infinity) main.push([EXPANSION, 0, first, last, 0], [JOIN_TAIL, 0, last, end, 0]);
  }
}

function* exclusiveSegments(main: Span[]): Generator<Segment> {
  main.sort((a, b) => a[2] - b[2] || b[3] - a[3]);
  const stack: Span[] = [];
  let cursor = 0;
  function* emit(end: number): Generator<Segment> {
    if (end > cursor) yield [cursor, end, stack[stack.length - 1][0], stack.find((row) => row[0] === LEVEL)?.[4] ?? -1];
    cursor = end;
  }
  for (const span of main) {
    while (stack.length && stack[stack.length - 1][3] <= span[2]) {
      yield* emit(stack[stack.length - 1][3]);
      stack.pop();
    }
    if (stack.length) yield* emit(span[2]);
    cursor = span[2];
    stack.push(span);
  }
  while (stack.length) {
    yield* emit(stack[stack.length - 1][3]);
    stack.pop();
  }
}

function parkedTime(changes: Map<number, number>, workerCount: number) {
  const samples: { time: number; total: number; all: number; count: number }[] = [];
  let count = 0,
    total = 0,
    all = 0,
    previous = 0;
  for (const [time, delta] of [...changes].sort(([a], [b]) => a - b)) {
    total += count * (time - previous);
    if (count >= workerCount) all += time - previous;
    count += delta;
    samples.push({ time, total, all, count });
    previous = time;
  }
  function at(time: number): [number, number] {
    const index = lowerBound(samples, (sample) => sample.time > time) - 1;
    if (index < 0) return [0, 0];
    const sample = samples[index];
    const elapsed = time - sample.time;
    return [sample.total + elapsed * sample.count, sample.all + (sample.count >= workerCount ? elapsed : 0)];
  }
  return (start: number, end: number): [number, number] => {
    const [a, b] = at(start),
      [c, d] = at(end);
    return [(c - a) / 1e9, (d - b) / 1e9];
  };
}

function validSpan(row: unknown): row is Span {
  return (
    Array.isArray(row) && row.length === 5 && row.every((n) => Number.isSafeInteger(n) && n >= 0) && row[3] >= row[2]
  );
}

async function readTrace(path: string) {
  const main: Span[] = [],
    expansions: Span[] = [],
    workers = new Map<number, Worker>(),
    changes = new Map<number, number>();
  let searchMs: number | null = null,
    spans = 0,
    start = Infinity,
    end = -Infinity;
  const lines = createInterface({
    input: createReadStream(path),
    crlfDelay: Infinity,
  });
  for await (const line of lines) {
    const event: { event: string; ms?: number; rows?: unknown[] } = JSON.parse(line);
    if (event.event === "search") searchMs = event.ms ?? null;
    if (event.event !== "phase_spans") continue;
    if (!Array.isArray(event.rows)) throw new Error("Invalid phase_spans rows");
    for (const row of event.rows) {
      if (!validSpan(row)) {
        throw new Error("Invalid phase_spans row");
      }
      spans++;
      const [kind, who, a, b] = row;
      if (kind === PARK && b > a) {
        changes.set(a, (changes.get(a) ?? 0) + 1);
        changes.set(b, (changes.get(b) ?? 0) - 1);
      }
      if (who === 0) {
        if (kind !== PARK) main.push(row);
        if (kind === LEVEL) {
          start = Math.min(start, a);
          end = Math.max(end, b);
        }
        continue;
      }
      const worker = workers.get(who) ?? {
        first: a,
        last: b,
        parks: 0,
        parked: 0,
        expansions: 0,
        expanded: 0,
      };
      worker.first = Math.min(worker.first, a);
      worker.last = Math.max(worker.last, b);
      if (kind === PARK) {
        worker.parks++;
        worker.parked += (b - a) / 1e9;
      } else if (kind === EXPAND) {
        expansions.push(row);
        worker.expansions++;
        worker.expanded += (b - a) / 1e9;
      }
      workers.set(who, worker);
    }
  }
  if (!spans) throw new Error("no phase_spans in the log: run with --engine-log LOG --engine-log-counters");
  if (!(end > start)) throw new Error("No positive level window in phase_spans");
  if (!workers.size) throw new Error("No worker spans in phase_spans");
  splitRuns(main, expansions);
  return {
    main,
    start,
    end,
    searchMs,
    spans,
    workers,
    parked: parkedTime(changes, workers.size),
  };
}

function csv(path: string, columns: string[], rows: (number | string)[][]) {
  writeFileSync(path, [columns, ...rows].map((row) => `${row.join(",")}\r\n`).join(""));
}

function record<K>(map: Map<K, Totals>, key: K): Totals {
  const existing = map.get(key);
  if (existing) return existing;
  const row: Totals = {
    wall: 0,
    parked: 0,
    all: 0,
    runs: 0,
    phases: new Map(),
  };
  map.set(key, row);
  return row;
}

export async function timeline(log: string, out: string) {
  const { main, start, end, searchMs, spans, workers, parked } = await readTrace(log);
  const window = (end - start) / 1e9;
  const levels = new Map<number, Totals>(),
    byPhase = new Map<string, Totals>(),
    byPart = new Map<string, Totals>();
  for (const [a, b, kind, level] of exclusiveSegments(main)) {
    if (a < start || b > end) continue;
    const part = parts[kind] ?? "other";
    const phase = phaseOf.get(part) ?? "other";
    const row = record(levels, level);
    const [workerTime, all] = parked(a, b);
    for (const item of [row, record(row.phases, phase), record(byPhase, phase), record(byPart, part)]) {
      item.wall += (b - a) / 1e9;
      item.parked += workerTime;
      item.all += all;
    }
    if (kind === DISPATCH) row.runs++;
  }

  function table(map: Map<string, Totals>) {
    return [...map]
      .sort((a, b) => b[1].wall - a[1].wall)
      .map(([part, d]) => ({
        part,
        wall_s: round(d.wall, 3),
        pct_wall: round((100 * d.wall) / window, 2),
        parked_worker_s: round(d.parked, 3),
        avg_parked_workers: round(d.parked / d.wall, 2),
        all_parked_wall_s: round(d.all, 3),
      }));
  }

  const workerRows = [...workers]
    .sort(([a], [b]) => a - b)
    .map(([id, w]) => {
      const life = (w.last - w.first) / 1e9;
      if (!life) throw new Error("Zero-length worker lifetime");
      return {
        worker: id - 1,
        park_count: w.parks,
        park_s: round(w.parked, 3),
        expand_count: w.expansions,
        expand_s: round(w.expanded, 3),
        covered_pct_of_life: round((100 * (w.parked + w.expanded)) / life, 2),
      };
    });
  const remainder = byPhase.get("other")?.wall ?? 0;
  const totalParked = workerRows.reduce((total, row) => total + row.park_s, 0);
  const totalExpanded = workerRows.reduce((total, row) => total + row.expand_s, 0);
  const summary = {
    window_s: round(window, 3),
    search_ms: searchMs,
    workers: workers.size,
    spans,
    remainder_s: round(remainder, 3),
    remainder_pct: round((100 * remainder) / window, 2),
    remainder_ok: remainder / window <= 0.05,
    all_parked_wall_s: round(parked(start, end)[1], 3),
    parked_worker_s: round(totalParked, 3),
    expand_worker_s: round(totalExpanded, 3),
    worker_s_available: round(workers.size * window, 3),
    by_phase: table(byPhase),
    by_part: table(byPart),
  };

  const columns = Object.keys(phases);
  const totals = summary.by_phase.map(({ part, ...times }) => [part, ...Object.values(times).map(decimal)]);
  csv(join(out, "phase-totals.csv"), Object.keys(summary.by_phase[0]), totals);
  csv(
    join(out, "workers.csv"),
    Object.keys(workerRows[0]),
    workerRows.map((row) => [
      row.worker,
      row.park_count,
      decimal(row.park_s),
      row.expand_count,
      decimal(row.expand_s),
      decimal(row.covered_pct_of_life),
    ]),
  );
  csv(
    join(out, "level-phases.csv"),
    [
      "level",
      "runs",
      "wall_s",
      "parked_worker_s",
      "avg_parked_workers",
      "all_parked_wall_s",
      ...columns.flatMap((p) => [`wall_${p}`, `parked_ws_${p}`, `all12_${p}`]),
    ],
    [...levels]
      .sort(([a], [b]) => a - b)
      .map(([level, d]) => {
        return [
          level,
          d.runs,
          fixed(d.wall, 6),
          fixed(d.parked, 6),
          fixed(d.parked / d.wall, 3),
          fixed(d.all, 6),
          ...columns.flatMap((p) => {
            const row = record(d.phases, p);
            return [row.wall, row.parked, row.all].map((value) => fixed(value, 6));
          }),
        ];
      }),
  );
  writeFileSync(join(out, "summary.json"), JSON.stringify(summary, null, 1));

  const lines = [
    "| Part | Wall s | % wall | Parked worker-s | Avg parked | All-parked wall s |",
    "|---|---:|---:|---:|---:|---:|",
    ...totals.map((row) => `| ${row.join(" | ")} |`),
    `| **total** | ${fixed(window, 3)} | 100 | ${fixed(totalParked, 3)} | ${fixed(totalParked / window, 2)} | ${decimal(summary.all_parked_wall_s)} |`,
    "",
    `Remainder (part \`other\`): ${decimal(summary.remainder_s)} s = ${decimal(summary.remainder_pct)}% of wall` +
      ` (${summary.remainder_ok ? "ok" : "OVER 5%: add spans for it"}). ` +
      `Worker-seconds: parked ${fixed(totalParked, 1)}, expanding ${fixed(totalExpanded, 1)}, available ${fixed(workers.size * window, 1)}.`,
  ];
  const text = `${lines.join("\n")}\n`;
  writeFileSync(join(out, "phase-table.md"), text);
  return { text, summary };
}

if (import.meta.main) {
  const args = Bun.argv.slice(2);
  const paths = args.filter((arg) => arg !== "--strict");
  try {
    if (paths.length !== 2 || paths.some((path) => path.startsWith("--")))
      throw new Error("Usage: phase_timeline.ts LOG OUT_DIR [--strict]");
    const { text, summary } = await timeline(paths[0], paths[1]);
    console.log(text);
    if (args.includes("--strict") && !summary.remainder_ok) process.exitCode = 1;
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  }
}
