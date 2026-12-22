import { expect, test } from "bun:test";
import { existsSync } from "node:fs";
import { join } from "node:path";
import { JOIN_SKIP, joinUnits, PREFIXES, ROOT } from "./select_tests.ts";
import { cli, excludes, includes, joined, read, selected, toolFilter } from "./support/helpers.ts";

test("the tree checks appear in the plan", () => {
  includes(
    cli(["--unit", "docs"]).stdout.toString(),
    "The tree checks (every gate runs them; not run by --run): just check",
  );
});

test("join expands each area without selecting storage", () => {
  const units = selected("src/check/builtins.rs"),
    all = joinUnits(units);
  expect(units.some((u) => u.includes(":tool_"))).toBe(false);
  for (const area of ["apalache", "modules", "native", "cli", "check"])
    for (const tool of ["tlc", "apalache", "z3", "lean"]) includes(all, area + ":tool_" + tool);
  includes(all, ...units);
  excludes(units, "native_storage");
  excludes(all, "native_storage");
  includes(joinUnits(selected("src/explore/search.rs")), "native_storage");
  includes(toolFilter(all), "test(/::tool_apalache(_[a-z_]+)?::/)");
  expect(joinUnits(["ci_scripts"])).toEqual(["ci_scripts"]);
  includes(joinUnits(["all", "symbolic_seeds"]), ...Object.keys(PREFIXES).map((u) => u + ":tool_tlc"));
  includes(cli(["--unit", "symbolic", "--join"]).stdout.toString(), "symbolic:tool_z3");
});

const census = "tla_input::corpus::tool_tlc::tool_tlc_census_models_agree_with_tlc";
test("check joins select trace and input readers without the census", () => {
  const path = "src/check/builtins.rs",
    units = joined(path);
  expect(selected(path).some((u) => /^(join|trace|tla_input):/.test(u))).toBe(false);
  includes(
    units,
    "trace:tool_tlc",
    "trace:tool_apalache",
    "tla_input:tool_tlc",
    "parser:tool_tlc",
    "check:tool_tlc",
    "native:tool_tlc",
  );
  excludes(units, "native_storage");
  includes(toolFilter(units), " - test(/^(?:" + census + ")$/)");
  const input = "src/tla_input/judge_tlc.rs";
  excludes(joined(input, path), "join:tla_input:tool_tlc");
  excludes(toolFilter(joined(input, path)), census);
  includes(selected(input), "tla_input:tool_tlc");
});

test("emitter joins select consumers of its text", () => {
  for (const file of ["src/backend/lower.rs", "src/emit.rs", "src/backend/print/module.rs"]) {
    expect(selected(file).some((u) => /^(join|cli|trace):/.test(u))).toBe(false);
    const units = joined(file);
    for (const area of ["cli", "check", "trace", "parser"])
      includes(units, area + ":tool_tlc", area + ":tool_apalache");
    includes(units, "generated:tool_tlc", "tla_input:tool_tlc");
    excludes(units, "native_storage");
    includes(toolFilter(units), " - test(/^(?:" + census + ")$/)");
    expect(selected(file)).toEqual(selected("src/backend/lower.rs"));
  }
});

test("native engine joins include every TLC comparison area", () => {
  for (const file of ["src/explore/search.rs", "src/memory.rs", "src/memory/arena.rs"]) {
    const units = joined(file);
    expect(selected(file).some((u) => u.startsWith("join:"))).toBe(false);
    excludes(selected(file), "modules:tool_tlc");
    for (const area of [
      "apalache",
      "backend_tla",
      "check",
      "cli",
      "generated",
      "modules",
      "native",
      "parser",
      "tla_input",
      "trace",
    ])
      includes(units, area + ":tool_tlc");
    excludes(units, "apalache:tool_apalache", "symbolic:tool_z3", "modules:tool_lean");
    includes(toolFilter(units), " - test(/^(?:" + census + ")$/)");
  }
});

test("every join exclusion has a real test", () => {
  expect(Object.keys(JOIN_SKIP).length).toBeGreaterThan(0);
  for (const [unit, names] of Object.entries(JOIN_SKIP))
    for (const name of names) {
      const parts = name.split("::"),
        [area, tool] = unit.split(":");
      includes(PREFIXES[area], parts[0]);
      includes(name, "::" + tool + "::");
      let found = false;
      for (let k = parts.length - 1; k > 0; k--) {
        const base = join("tests/it", ...parts.slice(0, k));
        for (const file of [base + ".rs", base + "/mod.rs"]) {
          if (!existsSync(join(ROOT, file))) continue;
          const text = read(file);
          if (
            parts.slice(k, -1).every((m) => text.includes("mod " + m + " {")) &&
            new RegExp("#\\[test\\][^{]*?\\bfn " + parts.at(-1) + "\\(").test(text)
          )
            found = true;
        }
      }
      expect(found).toBe(true);
    }
});

test("only joins show the shipped release gate", () => {
  for (const args of [[], ["--join"]]) {
    const gate = cli(["--unit", "docs", ...args])
      .stdout.toString()
      .split("\n")
      .find((row) => row.startsWith("Release gate"));
    expect(Boolean(gate)).toBe(Boolean(args.length));
    if (gate) {
      includes(gate, "cargo nextest run --release --locked --no-fail-fast --profile full");
      excludes(gate, "test-hooks");
    }
  }
});
