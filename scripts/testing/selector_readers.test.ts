import { expect, test } from "bun:test";
import { existsSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import {
  FORMAT_SKIP_PATHS,
  formatterReads,
  PRIVATE_LINES,
  PRIVATE_RULES,
  PYTHON_ROOTS,
  pathUnits,
  ROOT,
  readRules,
  testCommands,
  trackedPaths,
} from "./select_tests.ts";
import { READER_EXCEPTIONS } from "./support/fixtures.ts";
import { fixture, rules } from "./support/helpers.ts";
import { readerGaps } from "./support/readers.ts";

const tracked = existsSync(join(ROOT, ".git"))
  ? trackedPaths()
  : [...new Bun.Glob("**/*").scanSync({ cwd: ROOT, dot: true, onlyFiles: true })]
      .filter((path) => !path.split("/").includes("node_modules"))
      .sort();
test("every tracked file has a rule", () => {
  expect(tracked.length).toBeGreaterThan(0);
  expect(tracked.filter((path) => !pathUnits(path, rules))).toEqual([]);
});

test("tracked inputs select their readers", () => {
  const gaps = [],
    report = [];
  for (const [kind, source, line, unit, reference, paths] of readerGaps(tracked, rules)) {
    const reason =
      source === "tests/it/format.rs" && FORMAT_SKIP_PATHS.has(reference)
        ? "Formatter exclusion"
        : READER_EXCEPTIONS[source + "::" + reference];
    const row = [kind, source + ":" + line, unit, reference, paths.length, reason].join("\t");
    report.push(row);
    if (!reason) gaps.push(row + "\t" + paths.slice(0, 4).join(", "));
  }
  if (process.env.TALIA_SELECTOR_AUDIT) writeFileSync(process.env.TALIA_SELECTOR_AUDIT, report.join("\n") + "\n");
  expect(gaps).toEqual([]);
}, 30000);

test("formatter accounts for the walk exclusions", () => {
  for (const file of tracked.filter(formatterReads))
    expect(pathUnits(file, rules)?.some((u) => ["all", "format"].includes(u))).toBe(true);
  expect(pathUnits("editor/textmate/example.tal", rules)).toEqual(["format"]);
  expect(formatterReads("tests/generated/corpus/case/model.tal")).toBe(false);
  expect(formatterReads("some/target/model.tal")).toBe(false);
});

test("readers match files, suffixes and folder references", () => {
  const source = "tests/it/parser.rs";
  fixture(
    {
      [source]: '"models/group/a.tla"\n"group/b.dot"\n"models"\n',
      rules: "models/group/a.tla cli\nmodels/group/b.dot none\n",
    },
    (root) => {
      const gaps = [
        ...readerGaps([source, "models/group/a.tla", "models/group/b.dot"], readRules(join(root, "rules")), root),
      ];
      expect(gaps.map(([kind, , line, , ref, paths]) => [kind, line, ref, paths])).toEqual([
        ["unit", 1, "models/group/a.tla", ["models/group/a.tla"]],
        ["none", 2, "group/b.dot", ["models/group/b.dot"]],
        ["none", 3, "models", ["models/group/b.dot"]],
        ["unit", 3, "models", ["models/group/a.tla"]],
      ]);
    },
  );
});

test("reader audit follows imported helpers, shared readers and inline emitter tests", () => {
  const files = {
    "tests/python/test_jugs_graph.py": "from scripts.testing import helper\n",
    "scripts/testing/helper.py": 'def load():\n    return Path("models/graph.dot").read_bytes()\n',
    "tests/support/mod.rs": 'read_folder("docs");\n',
    "experiments/emitter/src/lib.rs": '#[cfg(test)] mod tests { fn read() { open("models/emit.tla"); } }\n',
  };
  const config =
    "scripts/testing/helper.py python:test_jugs_graph\nmodels/graph.dot view\ndocs/guide.md docs\nmodels/emit.tla cli\n";
  fixture({ ...files, rules: config }, (root) => {
    const paths = [...Object.keys(files), "models/graph.dot", "docs/guide.md", "models/emit.tla"];
    const gaps = [...readerGaps(paths, readRules(join(root, "rules")), root)];
    expect(gaps.map(([, name, , unit, , missing]) => [name, unit, missing])).toEqual([
      ["scripts/testing/helper.py", "python:test_jugs_graph", ["models/graph.dot"]],
      ["tests/support/mod.rs", "format", ["docs/guide.md"]],
      ["experiments/emitter/src/lib.rs", "emitter", ["models/emit.tla"]],
    ]);
  });
});

test.skipIf(!existsSync(PRIVATE_RULES))("private rules and settings", () => {
  const [privateRules] = readRules(PRIVATE_RULES),
    matched = new Set();
  expect(privateRules.length).toBeGreaterThan(0);
  for (const file of tracked)
    for (const [pattern, units] of privateRules) {
      if (!pattern.test(file)) continue;
      matched.add(pattern);
      expect(pathUnits(file, rules)).toEqual(units);
      break;
    }
  expect(matched.size).toBe(privateRules.length);
  for (const [, [directive, name, folder]] of PRIVATE_LINES) {
    if (directive === "@format-skip") expect(formatterReads(name + "/example/model.tal")).toBe(false);
    if (directive === "@python-root") {
      expect(PYTHON_ROOTS.get(name)).toBe(folder);
      expect(existsSync(join(ROOT, folder, name + ".py"))).toBe(true);
      expect(testCommands(["python:" + name])[0][1].slice(-4)).toEqual(["-s", folder, "-p", name + ".py"]);
    }
  }
});
