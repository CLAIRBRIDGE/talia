import { expect, test } from "bun:test";
import { join } from "node:path";
import { PREFIXES, ROOT } from "./select_tests.ts";
import { scanCrate, toolReaders } from "./selector_tool_readers.ts";
import { RUST_SAMPLE, TOOL_CASES } from "./support/fixtures.ts";
import { includes, selected, toolFilter } from "./support/helpers.ts";

test("tool reader follows imports and function values, ignoring comments and strings", () => {
  const [found] = scanCrate(join(ROOT, "sample.rs"), () => RUST_SAMPLE);
  expect(Object.fromEntries(found)).toEqual({ "area::fake_solver": ["z3"], "area::mixed": ["apalache", "tlc"] });
});

test("every discovered tool reader matches its unit", () => {
  const [readers] = toolReaders(ROOT);
  const areas = new Map(Object.entries(PREFIXES).flatMap(([area, names]) => names.map((name) => [name, area])));
  const filters = new Map<string, string[]>();
  for (const [name, tools] of readers)
    for (const tool of tools) {
      const unit = areas.get(name.split("::")[0]) + ":tool_" + tool;
      if (!filters.has(unit)) filters.set(unit, toolFilter([unit]).split(" | test(/"));
      const [clause, exact] = filters.get(unit) ?? [];
      if (new RegExp("::tool_" + tool + "(_[a-z_]+)?::").test(name))
        includes(clause, "test(/::tool_" + tool + "(_[a-z_]+)?::/)");
      else expect(new RegExp(exact.slice(0, -2)).test(name)).toBe(true);
    }
  for (const [path, [tool, prefix, names]] of Object.entries(TOOL_CASES)) {
    const units = selected(path);
    for (const suffix of names) {
      const name = prefix + suffix;
      includes(readers.get(name), tool);
      includes(units, areas.get(name.split("::")[0]) + ":tool_" + tool);
      const full = toolFilter(units),
        module = name.match(/::(tool_[a-z]+)::/)?.[1];
      if (!module) throw Error("Unrecognized tool path: " + name);
      expect(full.includes(name) || full.includes("test(/::" + module + "(_[a-z_]+)?::/)")).toBe(true);
    }
  }
  for (const fn of [
    "a_stopped_talia_ends_its_z3_child_and_nothing_is_left",
    "a_killed_talia_ends_its_z3_child_on_linux",
  ]) {
    const name = "cli::stops::leftovers::" + fn;
    includes(readers.get(name), "z3");
    includes(toolFilter(["cli:tool_z3"]), name);
  }
});
