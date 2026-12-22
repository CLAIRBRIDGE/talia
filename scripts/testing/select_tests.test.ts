import { expect, test } from "bun:test";
import { dirname, join } from "node:path";
import {
  clockTests,
  DEFAULT_TESTS,
  glob,
  joinUnits,
  nextestFilter,
  pathUnits,
  readRules,
  select,
  storageFilter,
  TOOL_TESTS,
  testCommands,
} from "./select_tests.ts";
import { SAMPLE_PATHS } from "./support/fixtures.ts";
import { commands, excludes, fixture, includes, read, rules, selected, toolFilter } from "./support/helpers.ts";

test("extra rules cannot make an unmapped file valid", () => {
  const file = "unmapped-area/model.tal";
  expect(pathUnits(file, rules)).toBeNull();
  expect(() => select([file], rules)).toThrow(file);
  fixture({ rules: "+unmapped-area/*.tal native\n" }, (root) =>
    expect(pathUnits(file, readRules(join(root, "rules")))).toBeNull(),
  );
});

test.each(Object.entries(SAMPLE_PATHS))("%s selects the expected units", (path, expected) => {
  expect(pathUnits(path, rules)?.filter((u) => !u.startsWith("join:"))).toEqual(expected.split(" "));
});
test("combining changed paths keeps tool tests and rejects unknown paths", () => {
  expect(selected("SECURITY.md")).toEqual(["none"]);
  expect(selected()).toEqual(["none"]);
  expect(selected("Cargo.lock", "SECURITY.md")).toEqual(["all", "symbolic_seeds"]);
  const units = selected("tests/it/parser/grammar.rs", "editor/lazyvim/sample.vim", "src/symbolic/engine.rs");
  expect(units).toEqual([
    "backend_tla:tool_z3",
    "check:tool_z3",
    "ci_scripts",
    "cli:tool_z3",
    "modules:tool_z3",
    "native:tool_z3",
    "parser",
    "parser:tool_z3",
    "symbolic",
    "symbolic_seeds",
  ]);
  expect(nextestFilter(units)).toBe("test(/^(parser|symbolic)::/)");
  expect(() => selected("Cargo.lock", "src/unknown.rs")).toThrow("src/unknown.rs");
});

test("storage tests follow storage code and clock tests", () => {
  expect(clockTests()).toHaveLength(36);
  for (const path of ["src/check/builtins.rs", "src/backend/lower.rs", "src/symbolic/encode.rs", "src/emit.rs"]) {
    const units = selected(path);
    excludes(units, "native_storage");
    if (units.includes("native") || units.includes("cli"))
      expect(nextestFilter(units).endsWith(" - (" + storageFilter() + ")")).toBe(true);
  }
  for (const path of [
    "src/explore/search.rs",
    "src/memory/arena.rs",
    "src/cli/args.rs",
    "tests/it/native/seen_disk.rs",
    "src/clock.rs",
  ]) {
    const units = selected(path);
    if (!units.includes("all")) {
      includes(units, "native_storage");
      includes(nextestFilter(units), storageFilter());
    }
  }
  includes(selected("src/check/builtins.rs", "src/explore/search.rs"), "native_storage");
  includes(
    storageFilter(),
    ...clockTests(),
    "native::(seen_disk|level_disk|value_gc",
    "cli::(stops|stop_verdict|clock_note)",
  );
});

test("layout changes select only layout readers and their dependencies", () => {
  const path = "src/view/diagram_layout/route.rs";
  for (const file of [
    path,
    "src/view/diagram_layout.rs",
    "tests/it/view/layout_route.rs",
    "tests/it/certificate/reference/tool_lean/layout.rs",
    "tests/fixtures/layout/inputs.txt",
    "proofs/Talia/Ref/LayoutRead.lean",
  ]) {
    includes(selected(file), "view_layout");
    excludes(selected(file), "cli", "native_storage", "certificate", "view");
  }
  for (const file of [path, "tests/fixtures/layout/inputs.txt"])
    excludes(joinUnits(selected(file)), "cli", "native_storage", "certificate", "certificate:tool_lean");
  const units = selected(path);
  includes(units, "wasm", "serve_ui", "site_check");
  const cmd = commands(units),
    filter = cmd[DEFAULT_TESTS].at(-1);
  includes(filter, "test(/^view::(layout_|diagram_layout)/)", "test(/^serve::tests::layout_route/)");
  excludes(filter, "cli", storageFilter());
  expect(cmd[TOOL_TESTS].at(-1)).toBe("test(/^certificate::reference::tool_lean::layout::/)");
});

test("view changes include CLI readers without storage", () => {
  const units = selected("src/view/json.rs");
  includes(units, "view", "view_cli", "serve", "wasm", "site_check");
  excludes(units, "cli", "native_storage");
  const expr = nextestFilter(units);
  expect(expr.startsWith("(test(/^(graph_file|serve|view|wasm)::/)) | ")).toBe(true);
  includes(
    expr,
    "cli::experimental::the_other_commands_keep_their_text_on_a_tla_entry",
    "cli::robust_cli::compile_check_and_view_accept_arbitrary_crlf_source_names",
    "modules::refinement_jobs::mapped_frame::a_mapped_step_invariant_has_its_frame_in_the_state_graph",
    "generated::corpus_native_cases",
  );
  for (const file of ["src/view.rs", "src/view/graph_json.rs"]) includes(selected(file), "view_cli");
  includes(selected("src/view.rs"), "cli");
});

test("workbench files imported by the site", () => {
  for (const file of ["sequence", "format", "types", "walk", "grid", "output-lines"])
    includes(selected("serve-ui/src/" + file + ".ts"), "serve_ui", "site_check");
  excludes(selected("serve-ui/src/a-file-the-site-does-not-import.ts"), "site_check");
});

test("tutorial page runs its model tests", () => {
  const units = selected("docs/learn/tutorial.md");
  expect(units).toEqual(["docs", "format", "site_check", "tutorial_models"]);
  includes(
    commands(joinUnits(units))[DEFAULT_TESTS].at(-1),
    "native::liveness::tutorial_orders_progress_depends_on_warehouse_fairness",
  );
  includes(
    toolFilter(joinUnits(units)),
    "certificate::certify::tool_lean::tutorial::",
    "symbolic::symbolic_liveness::tool_z3::z3_lasso_search_agrees_with_native_liveness_on_the_fixtures",
    "apalache::apalache::tool_apalache::live_snowcat_accepts_public_tutorial_and_valid_corpus",
  );
});

test("CLI documentation selects both row readers", () => {
  const units = selected("docs/reference/cli.md");
  includes(units, "cli_page_readers");
  excludes(units, "native");
  includes(
    nextestFilter(units),
    "native::seen_disk::error_stops::the_cli_page_says_a_run_time_error_can_take_as_long_as_one_worker",
    "native::worker_panic::the_exit_code_table_names_the_internal_error_codes",
  );
});

test("broad selection requires a reason", () => {
  fixture({ rules: "Cargo.lock all\n" }, (root) => expect(() => readRules(join(root, "rules"))).toThrow("explain why"));
});

test("symbolic fixtures run only selected tool groups", () => {
  const units = selected("tests/fixtures/symbolic/records-tuples-holds.tal");
  includes(units, "symbolic", "symbolic:tool_z3", "symbolic_seeds");
  const plan = commands(units);
  excludes(plan[DEFAULT_TESTS], "--profile");
  includes(plan[DEFAULT_TESTS].at(-1), "symbolic");
  expect(plan[TOOL_TESTS].slice(-4, -1)).toEqual(["--profile", "full", "-E"]);
  expect(
    plan[TOOL_TESTS]
      .at(-1)
      ?.startsWith(
        "(test(/^(apalache)::/) & test(/::tool_apalache(_[a-z_]+)?::/)) | (test(/^(chain_cost_tests|explore|memory|native|observe|symbolic)::/) & test(/::tool_z3(_[a-z_]+)?::/))",
      ),
  ).toBe(true);
});

test("linked Z3 sources and fixtures select their consumers", () => {
  const linked = pathUnits(".gitmodules", rules);
  includes(
    linked,
    "cli",
    "native",
    "symbolic",
    "symbolic_seeds",
    "parser:tool_z3",
    "symbolic:tool_z3",
    "certificate:tool_lean",
  );
  for (const path of [
    "vendor/z3",
    "vendor/z3-build/CMakeLists.txt",
    "src/symbolic/solver/linked/tests.rs",
    ".cargo/config.toml",
  ]) {
    const expected = new Set(linked);
    if (path.endsWith(".rs")) {
      expected.delete("native_storage");
      expected.add("ci_scripts");
    }
    if (path.startsWith("vendor/")) expected.add("python:test_z3_cmake");
    if (path.includes(".cargo")) expected.add("ci_scripts");
    expect(new Set(pathUnits(path, rules))).toEqual(expected);
  }
  for (const file of ["filtered_set_equality/m1", "filtered_set_equality/m2", "pigeonhole_timeout"])
    includes(pathUnits("tests/fixtures/contracts/" + file + ".tal", rules), "symbolic:tool_z3");
  for (const file of ["main", "cell"])
    includes(pathUnits("tests/fixtures/stops/constraint_watch/" + file + ".tal", rules), "cli:tool_z3");
});

test("report models and mutations reuse the test profile", () => {
  includes(selected("tests/self/stops/init_lifecycle.tal"), "native");
  const paths = [
    "tests/self/result_logic/result.tal",
    "tests/self/stops/mutations.py",
    "tests/self/stops/run_mutations.sh",
    "tests/self/check_reports.sh",
    "src/explore/result_order.rs",
  ];
  for (const path of paths) includes(selected(path), "report_models");
  excludes(selected("tests/self/view/example.tal"), "report_models");
  const scripts = testCommands(selected(...paths))
    .map(([, cmd]) => cmd)
    .filter((cmd) => cmd.includes("tests/self/check_reports.sh"));
  expect(scripts).toEqual([["bash", "tests/self/check_reports.sh", "test-fast"]]);
});

test("seed replay is separate from all", () => {
  for (const path of ["src/symbolic/encode/temporal/jobs.rs", "vendor/z3"]) includes(selected(path), "symbolic_seeds");
  excludes(selected("proofs/Talia/Probe.lean"), "symbolic_seeds");
  expect(selected("Cargo.toml")).toEqual(["all", "python:test_install", "symbolic_seeds"]);
  for (const path of ["tests/symbolic-seeds/probe.tsv", "tests/symbolic-seeds/run.py"]) {
    expect(selected(path)).toEqual(["python:test_symbolic_seeds", "symbolic_seeds"]);
    expect(nextestFilter(selected(path))).toBe("none()");
  }
  expect(testCommands(["symbolic_seeds"])).toEqual([
    [
      "Symbolic seeds",
      ["python3", "-B", "tests/symbolic-seeds/run.py", "--cargo-profile", "test-fast", "--features", "test-hooks"],
    ],
  ]);
  expect(commands(["all"])["Symbolic seeds"]).toBeUndefined();
  expect(selected("tests/python/test_symbolic_seeds.py")).toEqual(["python:test_symbolic_seeds"]);
});

test("correctness and timing profiles preserve test hooks", () => {
  for (const profile of [undefined, "release"]) {
    const plan = Object.fromEntries(testCommands(["symbolic", "symbolic:tool_z3", "symbolic_seeds"], { profile }));
    const flags = ["--cargo-profile", profile ? "release-hooks" : "test-fast", "--features", "test-hooks"];
    for (const name of [DEFAULT_TESTS, TOOL_TESTS]) {
      expect(plan[name].slice(3, 7)).toEqual(flags);
      excludes(plan[name], "--release");
    }
    expect(plan["Symbolic seeds"].slice(-4)).toEqual(flags);
  }
});

test("every seed model and its imports select replay", () => {
  const todo = read("tests/symbolic-seeds/models.tsv")
    .trimEnd()
    .split("\n")
    .slice(1)
    .map((row) => row.split("\t")[0]);
  expect(todo.length).toBeGreaterThan(0);
  const used = new Set<string>();
  while (todo.length) {
    const model = todo.pop();
    if (!model) throw Error("Empty seed path");
    if (used.has(model)) continue;
    used.add(model);
    includes(pathUnits(model, rules), "symbolic_seeds");
    for (const [, name] of read(model).matchAll(/^\s*use\s+([A-Za-z_]\w*)/gm))
      todo.push(join(dirname(model), name + ".tal"));
  }
  const named = rules[1].filter(([, units]) => units.includes("symbolic_seeds")).map(([pattern]) => pattern.source);
  expect(new Set(named)).toEqual(new Set([...used, "Cargo.toml", "Cargo.lock"].map((path) => glob(path).source)));
  includes(pathUnits("tests/symbolic-seeds/models.tsv", rules), "ci_scripts");
});

test("all keeps Python and tool tests", () => {
  const units = selected(
    "Cargo.lock",
    "tests/fixtures/graphs/jugs-reference.dot",
    "tests/fixtures/symbolic/records-tuples-holds.tal",
  );
  includes(units, "python:test_jugs_graph", "symbolic:tool_z3");
  expect(nextestFilter(units)).toBe("all()");
});

test("local WASM, workbench, site and CI script triggers", () => {
  for (const path of ["src/wasm/checking.rs", "scripts/build/wasm_smoke.mjs"]) includes(selected(path), "wasm");
  for (const [unit, recipe, negative] of [
    ["wasm", "wasm-check", "parser"],
    ["serve_ui", "test-serve-ui", "serve"],
    ["site_check", "site-check", "serve_ui"],
    ["ci_scripts", "test-ci-scripts", "serve"],
  ]) {
    expect(testCommands([unit]).some(([, cmd]) => cmd[1] === recipe)).toBe(true);
    expect(testCommands([negative]).some(([, cmd]) => cmd[1] === recipe)).toBe(false);
  }
});

test("CI runs WASM Rust tests without repeating separate checks", () => {
  for (const units of [["wasm"], ["wasm", "view", "site_check", "ci_scripts"]]) {
    const ci = testCommands(units, { ci: true });
    includes(Object.fromEntries(ci)[DEFAULT_TESTS].at(-1), "wasm");
    expect(ci).toEqual(testCommands(units).filter(([, cmd]) => cmd[0] !== "just"));
  }
});

test("CI fetches standalone workspace crates, reuses the CI CLI for fuzz, and avoids Debug Z3 in emitter", () => {
  const localEmitter = testCommands(["emitter"]);
  expect(localEmitter).toEqual([
    ["Emitter Rust tests", ["cargo", "test", "--locked", "--manifest-path", "experiments/emitter/Cargo.toml"]],
  ]);
  excludes(localEmitter[0][1], "--release", "--offline");

  const ciEmitter = testCommands(["emitter"], { ci: true });
  expect(ciEmitter).toEqual([
    ["Emitter Rust dependencies", ["cargo", "fetch", "--locked", "--manifest-path", "experiments/emitter/Cargo.toml"]],
    [
      "Emitter Rust tests",
      ["cargo", "test", "--release", "--locked", "--offline", "--manifest-path", "experiments/emitter/Cargo.toml"],
    ],
  ]);

  const localFuzz = testCommands(["fuzz"]);
  expect(localFuzz).toEqual([
    ["Fuzz harness (talia binary)", ["cargo", "build", "--release", "--locked", "--offline", "--bin", "talia"]],
    [
      "Fuzz harness tests",
      [
        "cargo",
        "nextest",
        "run",
        "--release",
        "--locked",
        "--offline",
        "--manifest-path",
        "tools/talia-fuzz/Cargo.toml",
        "--target-dir",
        "target/talia-fuzz",
        "--no-fail-fast",
      ],
    ],
  ]);

  const ciFuzz = testCommands(["fuzz"], { ci: true });
  expect(ciFuzz).toEqual([
    ["Fuzz harness dependencies", ["cargo", "fetch", "--locked", "--manifest-path", "tools/talia-fuzz/Cargo.toml"]],
    [
      "Fuzz harness tests",
      [
        "cargo",
        "nextest",
        "run",
        "--release",
        "--locked",
        "--offline",
        "--manifest-path",
        "tools/talia-fuzz/Cargo.toml",
        "--target-dir",
        "target/talia-fuzz",
        "--no-fail-fast",
      ],
    ],
  ]);
  expect(ciFuzz.some(([, cmd]) => cmd[1] === "build" && cmd.includes("--bin"))).toBe(false);
});

test("fuzz builds use their own target directory", () => {
  for (const ci of [false, true]) {
    const fuzz = testCommands(["fuzz"], { ci })
      .map(([, cmd]) => cmd)
      .filter((cmd) => cmd[1] !== "fetch" && cmd.some((arg) => arg.includes("talia-fuzz")));
    expect(fuzz.length).toBeGreaterThan(0);
    for (const cmd of fuzz) {
      includes(cmd, "--target-dir");
      expect(cmd[cmd.indexOf("--target-dir") + 1].startsWith("target/talia-fuzz")).toBe(true);
    }
  }
  const dirs = [];
  for (const line of read("justfile").split("\n")) {
    if (line.trimStart().startsWith("#")) continue;
    for (const [, folder] of line.matchAll(/--target-dir\s+(\S+)/g)) dirs.push(folder);
    if (line.includes("cargo ") && (line.includes("--manifest-path") || line.includes("$" + "{crate[@]}")))
      expect(line.includes("--target-dir target/talia-fuzz") || line.includes("$" + "{bolero[@]}")).toBe(true);
  }
  expect(dirs.length).toBeGreaterThanOrEqual(3);
  for (const dir of dirs) expect(dir).toMatch(/^target\/talia-fuzz(?:\/|$)/);
});

test("selector and justfile dependencies", () => {
  expect(selected("justfile")).toEqual(["ci_scripts"]);
  expect(selected("scripts/testing/select_tests.ts")).toEqual(["ci_scripts"]);
});

test("mirrored skill docs, skill files and internal READMEs drop storage without dropping real readers", () => {
  expect(selected("skills/talia/references/docs/reference/release-procedure.md")).toEqual(["docs", "format"]);
  expect(selected("skills/talia/references/docs/learn/check-in-ci-and-with-agents.md")).toEqual(["docs", "format"]);

  for (const path of [
    "skills/talia/SKILL.md",
    "skills/talia/references/patterns.md",
    "skills/talia/references/tuning.md",
    "skills/talia-audit/SKILL.md",
    "skills/talia-import/SKILL.md",
  ]) {
    const units = selected(path);
    includes(units, "cli", "docs", "format");
    excludes(units, "native_storage");
  }
  const skillModel = selected("skills/talia/models/orders-run.tal");
  includes(skillModel, "certificate", "cli", "format");
  excludes(skillModel, "native_storage");

  expect(selected("libraries/tla/README.md")).toEqual(["none"]);
  expect(selected("libraries/LICENSE.CommunityModules")).toEqual(["ci_scripts"]);
  expect(selected("libraries/tla/standard/LICENSE")).toEqual(["ci_scripts"]);
  includes(
    selected("libraries/bags.tal"),
    "check",
    "cli",
    "format",
    "generated",
    "modules",
    "native",
    "native_storage",
  );
  includes(selected("libraries/tla/community/BagsExt.tla"), "backend_tla", "tla_input");

  for (const path of [
    "grammar/README.md",
    "grammar/semantics.md",
    "src/backend/README.md",
    "src/parser/README.md",
    "src/serve/PROTOCOL.md",
  ])
    expect(selected(path), path).toEqual(["none"]);
  includes(selected("grammar/talia.pest"), "parser", "native_storage");
  includes(selected("src/serve/http.rs"), "serve", "serve_ui");
});
