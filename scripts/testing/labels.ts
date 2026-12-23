import { exclusiveFilter, type Row } from "./matrix.ts";

const topics: Record<string, string> = {
  every_view_of: "Refinement · View sweep",
  stub_checker: "Checker · Outcomes",
  timed_out_checker: "Checker · Timeout",
  cli_and_wasm: "CLI · Wasm parity",
  stop_by_max_millis: "Clock · Millis note",
  stop_by_timeout: "Clock · Timeout note",
  tlc_parity_stop: "Clock · TLC stop",
  engine_parity_with_max: "Clock · Parity limit",
  text_report_shows: "Clock · Text report",
  report_json_matches: "JSON · Goldens",
  timeout_after_a_deadlock: "Verdict · Deadlock",
  tlc_parity_ignores: "Verdict · TLC parity",
  apalache_timeout: "Apalache · Cleanup",
  apalache_stops: "Apalache · Stop",
  eligible_heavy_body: "Search · Timeout",
  native_stops: "Native · Stop",
  scan_cut_by: "Scan · Deadline",
  long_encoding_ends_at_sigterm: "Z3 · SIGTERM",
  long_encoding_ends_at_the_memory: "Z3 · Memory cap",
  linked_queries: "Z3 · Signals",
  liveness_job_keeps: "Liveness · Verdict",
  violation_found_before_max: "Verdict · Millis cap",
  violation_found_before_the_timeout: "Verdict · Timeout",
  stop_inside_the_parallel: "Atoms · Stop",
  native_cli_honors: "CLI · Timeout",
  timeout_on_disk: "Disk · Timeout",
  default_run_whose_sweep: "Disk · Sweep move",
  hub_at_a_real_memory_limit: "Disk · Large hub",
  computed_fair_argument_survives: "Fairness · Collection",
  with_the_switch_off: "Disk · Ceiling",
  counterexample_found_before: "Disk · Replay",
  stop_in_a_later_search: "Disk · Later stop",
  stop_in_the_finish: "Disk · Finish stop",
  stop_in_the_last_level: "Disk · Level stop",
  stop_in_the_middle: "Disk · Mid-run stop",
  timeout_in_a_later_search: "Disk · Later timeout",
  timeout_inside_a_phase: "Disk · Phase limit",
  deadline_ends_the_run: "Disk · ID deadline",
  timeout_inside_a_chunk: "Disk · Chunk limit",
  every_ending_but: "Spill · Cleanup",
  recursive_call_that_changes: "Apalache · Recursive call",
  sample_of_the_three_level: "Apalache · Mapped asserts",
};

function leaf(name: string) {
  return (
    name
      .split("::")
      .at(-1)
      ?.replace(/^(?:a|an|the)_/, "") ?? ""
  );
}

function inventory() {
  const names = new Map<string, string>([
    [
      "talia explore::liveness::tool_z3::cost_replay::cost_symbolic_counterexamples_replay_on_native",
      "Z3 · Native replay",
    ],
  ]);
  let selectors: string;
  try {
    selectors = exclusiveFilter();
  } catch {
    return names;
  }
  let binary = "";
  for (const [, suite, name] of selectors.matchAll(/binary_id\(=?([\w:]+)\)|test\(=([\w:]+)\)/g)) {
    if (suite) {
      binary = suite;
      continue;
    }
    const test = leaf(name);
    for (const [prefix, title] of Object.entries(topics)) {
      if (test === prefix || test.startsWith(`${prefix}_`)) names.set(`${binary} ${name}`, title);
    }
  }
  return names;
}

let known: Map<string, string> | undefined;

function fallback(name: string) {
  const words = leaf(name)
    .split(/[^a-zA-Z0-9]+/)
    .filter((word) => word.length > 1 && word.length <= 9)
    .slice(0, 2);
  const hint = words.join(" ") || "Test";
  const suffix = Bun.SHA256.hash(name, "hex").slice(0, 8);
  return `${hint[0].toUpperCase() + hint.slice(1)} · ${suffix}`;
}

type DisplayRow = Row & { parts?: number };

export function label(row: DisplayRow): string {
  if (row.lane === "seeds") return "Symbolic seeds";
  if (row.lane === "reports") return "Report checks";
  const profile = row.lane[0].toUpperCase() + row.lane.slice(1);
  let description = row.count.toLocaleString("en-US") + (row.count === 1 ? " test" : " tests");
  if (row.single) {
    if (row.count === 1) {
      known ??= inventory();
      description = known.get(row.name) ?? fallback(row.name);
    } else {
      const tools = row.jvm ? " · JVM" : "";
      description = `Exclusive${tools} · ${row.count.toLocaleString("en-US")} tests`;
    }
  } else if (row.shard) description = `${row.shard}/${row.parts ?? 2}`;
  return `${profile} · ${description}`;
}

export function withLabels<T extends Row>(rows: T[], ordinary?: string): (T & { label: string })[] {
  const names = rows.map((row) =>
    ordinary && !row.single && row.count === 1 ? { ...row, single: true, name: ordinary } : row,
  );
  const titles = names.map(label);
  const seen = new Set<string>();
  const duplicates = new Set<string>();
  for (const title of titles) {
    if (seen.has(title)) duplicates.add(title);
    seen.add(title);
  }
  return rows.map((row, index) => {
    const title = titles[index];
    if (!duplicates.has(title)) return { ...row, label: title };
    const profile = title.split(" · ")[0];
    const name = names[index].name;
    let display = `${profile} · ${fallback(name)}`;
    let serial = 1;
    while (seen.has(display)) {
      display = `${profile} · Test · ${Bun.SHA256.hash(name, "hex").slice(0, 8)} · ${++serial}`;
    }
    seen.add(display);
    return { ...row, label: display };
  });
}
