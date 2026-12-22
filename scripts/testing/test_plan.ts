import type { Row } from "./matrix.ts";

type Display = Row & { label?: string };

export function priority(row: Row) {
  if (!row.single) return 0;
  if (row.jvm || row.lean || row.name.includes("::sweep_tests::")) return 1;
  return 2;
}

function size(bytes: number) {
  const gib = bytes >= 2 ** 30;
  return (bytes / (gib ? 2 ** 30 : 2 ** 20)).toFixed(2) + (gib ? " GiB" : " MiB");
}

function count(n: number, unit: string) {
  return n.toLocaleString("en-US") + " " + unit + (n === 1 ? "" : "s");
}

export function planLines(
  mode: string,
  matrix: Display[],
  cap: number,
  original: number,
  transfer: number,
  runtimeBytes: number,
  modelBytes: number,
) {
  const title = mode === "ci" ? "CI" : mode === "hooks" ? "Hooks" : "Release";
  const lines = ["### " + title + " test plan", ""];
  if (!matrix.length) return [...lines, "No tests selected for this profile."];
  const runtime = matrix.filter(({ lane }) => lane !== "seeds" && lane !== "reports");
  const models = matrix.length - runtime.length;
  const tests = runtime.reduce((n, row) => n + row.count, 0);
  const isolated = runtime.filter(({ single }) => single).length;
  const ordinary = runtime.filter(({ single }) => !single);
  const selected = [tests && count(tests, "test"), models && count(models, "model check")]
    .filter(Boolean)
    .join(" and ");
  const jobs = matrix.length === 1 ? " in one job" : " across " + count(matrix.length, "job");
  const limit = matrix.length === 1 ? "" : " · up to " + Math.min(matrix.length, cap) + " at once";
  lines.push("**" + selected + jobs + "**" + limit, "");
  const lanes = new Set(ordinary.map(({ lane }) => lane));
  const divided = ordinary.some(({ shard }) => shard);
  if (divided && lanes.size > 1) {
    for (const lane of lanes) {
      const group = ordinary.filter((row) => row.lane === lane);
      const label = lane.charAt(0).toUpperCase() + lane.slice(1);
      const total = group.reduce((n, row) => n + row.count, 0);
      const spread = group.length === 1 ? " in one job" : " across " + count(group.length, "shard");
      lines.push("- " + label + " · " + count(total, "test") + spread);
    }
    if (isolated) lines.push("- " + count(isolated, "isolated case"));
    lines.push("");
  } else if (isolated || divided) {
    const spread =
      ordinary.length === 1 ? " in one job" : " across " + count(ordinary.length, divided ? "shard" : "job");
    const parts = [
      ordinary.length && count(tests - isolated, "test") + spread,
      isolated && count(isolated, "isolated case"),
    ];
    lines.push(parts.filter(Boolean).join(" and ") + ".", "");
  }
  const total = runtimeBytes * runtime.length + modelBytes * models;
  lines.push(
    "Estimated downloads before upload compression · **" + size(total) + "**",
    "",
    "<details>",
    "<summary>Jobs and archive sizes</summary>",
    "",
  );
  if (runtime.length)
    lines.push(
      "Nextest archive before and after removing build files · " + size(original) + " → " + size(transfer),
      "",
    );
  const downloads = [
    runtime.length && size(runtimeBytes) + " × " + count(runtime.length, "Nextest job"),
    models && size(modelBytes) + " × " + count(models, "model job"),
  ];
  lines.push(downloads.filter(Boolean).join(" + ") + " ≈ " + size(total) + " before upload compression", "");
  for (const row of matrix) {
    const name = row.label || row.name;
    const detail = row.single && name !== row.name ? " · `" + row.name + "`" : "";
    const quantity =
      row.single || (row.label && !row.shard) || row.lane === "seeds" || row.lane === "reports"
        ? ""
        : " · " + count(row.count, "test");
    lines.push("- " + name + quantity + detail);
  }
  return [...lines, "", "</details>"];
}
