import { expect, test } from "bun:test";
import { label, withLabels } from "./labels.ts";
import { exclusiveFilter, type Row } from "./matrix.ts";
import { replayId } from "./suite.ts";

const row: Row = {
  lane: "release",
  id: `release-${"ab".repeat(32)}`,
  name: "release",
  count: 6,
  single: false,
  jvm: false,
  lean: false,
  shard: 0,
};

function isolated(name: string) {
  return { ...row, name, count: 1, single: true };
}

test("all isolated Nextest overrides have unique compact titles and retain their full identities", () => {
  const names = [...exclusiveFilter().matchAll(/test\(=([\w:]+)\)/g)].map(([, name]) => name);
  expect(names.length).toBeGreaterThanOrEqual(42);
  const rows = names.map((name) => isolated((name.startsWith("serve::") ? "talia " : "talia::it ") + name));
  const titled = withLabels(rows);
  expect(titled.map(({ label: _, ...item }) => item)).toEqual(rows);
  expect(rows[0]).not.toHaveProperty("label");
  const labels = titled.map((item) => item.label);
  expect(labels).toContain("Release · Clock · Timeout note");
  expect(labels).toContain("Release · Apalache · Recursive call");
  expect(labels).toContain("Release · Disk · Sweep move");
  expect(labels).toContain("Release · Disk · Large hub");
  expect(labels).toContain("Release · Fairness · Collection");
  expect(labels).toContain("Release · Disk · Ceiling");
  for (const title of labels) {
    expect(title.length).toBeLessThanOrEqual(40);
    expect(title).not.toMatch(/::|_|[a-f0-9]{8}$/);
  }
});

test("ordinary shard labels, test counts and model checks distinguish CI and release qualification lanes", () => {
  expect(label({ ...row, lane: "default", shard: 1 })).toBe("Default · 1/2");
  expect(label({ ...row, lane: "tools", shard: 2 })).toBe("Tools · 2/2");
  expect(label({ ...row, shard: 2, parts: 4 })).toBe("Release · 2/4");
  expect(label(row)).toBe("Release · 6 tests");
  expect(label({ ...row, count: 3610 })).toBe("Release · 3,610 tests");
  expect(label({ ...row, single: true, count: 17, name: "release exclusive", jvm: false })).toBe(
    "Release · Exclusive · 17 tests",
  );
  expect(label({ ...row, single: true, count: 6, name: "release exclusive jvm", jvm: true })).toBe(
    "Release · Exclusive · JVM · 6 tests",
  );
  expect(label({ ...row, lane: "hooks", count: 1 })).toBe("Hooks · 1 test");
  expect(label({ ...row, lane: "seeds" })).toBe("Symbolic seeds");
  expect(label({ ...row, lane: "reports" })).toBe("Report checks");
});

test("fallback names disambiguate shared prefixes and binaries independent of replay digest and shard", () => {
  const name = "suite::new_check_with_a_very_long_common_prefix";
  const first = isolated(`talia ${name}`);
  const other = isolated(`talia::it ${name}`);
  const third = isolated(`${first.name}_again`);
  const labels = withLabels([first, other, third]).map((item) => item.label);
  expect(new Set(labels).size).toBe(3);
  expect(labels[0]).toMatch(/^Release · New check · [a-f0-9]{8}$/);
  expect(label({ ...first, shard: 2, id: `release-${"cd".repeat(32)}` })).toBe(labels[0]);
  const repeated = withLabels([first, { ...first, id: "different" }, { ...first, id: "again" }]);
  expect(new Set(repeated.map((item) => item.label)).size).toBe(3);
  const known = isolated("talia::it cli::stops::native_stops_never_pass");
  const near = isolated(`${known.name}_again`);
  const otherBinary = isolated(known.name.replace("talia::it ", "talia "));
  const related = withLabels([known, near, otherBinary]);
  expect(related[0].label).toBe("Release · Native · Stop");
  expect(related[1].label).toMatch(/^Release · Native stops · [a-f0-9]{8}$/);
  expect(new Set(related.map((item) => item.label)).size).toBe(3);
  expect(withLabels([near, known])[0].label).toBe(related[1].label);
  expect(label({ ...known, lane: "hooks" })).toBe("Hooks · Native · Stop");
  expect(label(isolated("talia::it other::1234567890_1234567890_longertext")).length).toBeLessThanOrEqual(40);
  const max = label(isolated("talia::it other::123456789_123456789_other"));
  expect(max.length).toBeLessThanOrEqual(40);
  const [ordinary] = withLabels(
    [{ ...row, count: 1 }],
    "talia explore::liveness::tool_z3::cost_replay::cost_symbolic_counterexamples_replay_on_native",
  );
  expect(ordinary.label).toBe("Release · Z3 · Native replay");
  expect(ordinary.single).toBeFalse();
});

test("a label decorates the matrix after the replay digest is fixed", () => {
  const task = { row: { ...row, id: "" }, filter: "all()" };
  const digest = "aa".repeat(32);
  task.row.id = replayId(task, digest);
  const [display] = withLabels([task.row]);
  expect(display.id).toBe(task.row.id);
  expect(replayId(task, digest)).toBe(display.id);
  expect(task.row).not.toHaveProperty("label");
});
