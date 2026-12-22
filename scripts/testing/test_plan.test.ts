import { expect, test } from "bun:test";
import type { Row } from "./matrix.ts";
import { planLines, priority } from "./test_plan.ts";

const release: Row = {
  lane: "release",
  name: "release",
  id: "release",
  count: 3610,
  single: false,
  jvm: true,
  lean: false,
  shard: 0,
};
const one: Row = { ...release, single: true, jvm: false, count: 1, name: "talia::it cli::clock" };
test("the job plan separates tests and model checks and reports pre-compression estimates", () => {
  const jobs = [
    { ...release, label: "Release · 3610 tests" },
    ...Array.from({ length: 23 }, (_, i) => ({ ...one, name: one.name + i, label: "Release · Clock " + i })),
  ];
  const plan = planLines("release", jobs, 8, 125686674, 83721320, 209175857, 0).join("\n");
  expect(plan).toContain("**3,633 tests across 24 jobs** · up to 8 at once");
  const [visible, details] = plan.split("<details>");
  expect(visible).toContain("3,610 tests in one job and 23 isolated cases.");
  expect(visible).not.toContain("shard");
  expect(visible).not.toContain("MiB");
  expect(details).toContain("119.86 MiB → 79.84 MiB");
  expect(details).toContain("199.49 MiB × 24 Nextest jobs");
  expect(plan).toContain("Estimated downloads before upload compression · **4.68 GiB**");
  expect(plan).not.toContain("model job");
  expect(plan).not.toContain("5020220568");
  expect(plan).toContain("<details>\n<summary>Jobs and archive sizes</summary>");
  expect(plan).toContain("Release · Clock 0 · `talia::it cli::clock0`");
  expect(plan).toEndWith("</details>");
  const model = { ...one, single: false, lane: "reports" as const, name: "reports" };
  const ci = planLines("ci", [release, model], 8, 100, 60, 2 ** 25, 2 ** 24).join("\n");
  expect(ci).toContain("**3,610 tests and 1 model check across 2 jobs** · up to 2 at once");
  expect(ci).toContain("48.00 MiB");
  expect(ci).toContain("16.00 MiB × 1 model job");
  expect(planLines("ci", [model], 1, 0, 0, 0, 2 ** 24).join("\n")).not.toContain("Nextest");
  expect(planLines("hooks", [], 8, 0, 0, 0, 0).at(-1)).toBe("No tests selected for this profile.");
});
test("show the partition count only for a split, and keep model checks out of the test total", () => {
  const parts = [1, 2].map((shard) => ({
    ...release,
    shard,
    parts: 2,
    count: 1600,
    label: "Release · " + shard + "/2",
  }));
  const plan = planLines("release", [...parts, one], 8, 300, 200, 250, 0).join("\n");
  expect(plan).toContain("**3,201 tests across 3 jobs** · up to 3 at once");
  expect(plan).toContain("3,200 tests across 2 shards and 1 isolated case.");
  expect(plan).toContain("Release · 1/2 · 1,600 tests");
  const single = planLines("hooks", [one], 8, 300, 200, 250, 0).join("\n");
  expect(single).toContain("**1 test in one job**");
  expect(single).not.toContain("at once");
  expect(single).not.toContain("shard");
  const rows: Row[] = [
    { ...release, lane: "default", count: 2959 },
    ...parts.map((row) => ({ ...row, lane: "tools" as const, count: row.shard === 1 ? 282 : 283 })),
    { ...one, lane: "tools" },
  ];
  const [visible] = planLines("ci", rows, 8, 300, 200, 250, 0).join("\n").split("<details>");
  expect(visible).toContain("3,525 tests across 4 jobs");
  expect(visible).toContain("- Default · 2,959 tests in one job");
  expect(visible).toContain("- Tools · 565 tests across 2 shards");
  expect(visible).toContain("- 1 isolated case");
});

test("ordinary jobs run first, followed by JVM, Lean and sweep cases", () => {
  const sweep = { ...one, name: "talia serve::refinement::sweep_tests::every_view" };
  for (const costly of [sweep, { ...one, jvm: true }, { ...one, lean: true }]) {
    expect(priority(costly)).toBeGreaterThan(priority(release));
    expect(priority(costly)).toBeLessThan(priority(one));
  }
});
