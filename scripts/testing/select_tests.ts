import { existsSync, readdirSync, readFileSync } from "node:fs";
import { basename, extname, join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { type Command, leanCommands, runPlan } from "./selector_runtime.ts";
import { toolReaders } from "./selector_tool_readers.ts";

export type Rule = [pattern: RegExp, units: string[]];
export type Rules = [base: Rule[], extra: Rule[]];
type RuleLine = [line: number, words: string[], reason: string];

export const ROOT = resolve(import.meta.dir, "../..");
const RULES = join(ROOT, "tests/test-units.conf");
export const PRIVATE_RULES = join(ROOT, "tests/test-units.private.conf");
export const PREFIXES: Record<string, string[]> = {
  apalache: ["apalache"],
  backend_tla: ["backend_tla", "backend"],
  certificate: ["certificate"],
  check: ["check", "plan", "legacy", "hash", "source_edits", "source_record", "artifact"],
  cli: ["cli", "tooling"],
  docs: ["docs"],
  format: ["format"],
  generated: ["generated"],
  lsp: ["lsp"],
  mcp: ["mcp"],
  modules: ["modules", "dependencies", "community"],
  native: ["native", "explore", "memory", "chain_cost_tests", "observe"],
  parser: ["parser"],
  process: ["process"],
  serve: ["serve"],
  symbolic: ["symbolic"],
  tla_input: ["tla_input"],
  trace: ["trace"],
  view: ["view", "graph_file"],
  wasm: ["wasm"],
};
export const NAMED_UNITS: Record<string, [string, string | null]> = {
  view_layout: [
    "test(/^view::(layout_|diagram_layout)/) | test(/^serve::tests::layout_route/)",
    "test(/^certificate::reference::tool_lean::layout::/)",
  ],
  tutorial_models: [
    "test(/^native::liveness::tutorial_orders_progress_depends_on_warehouse_fairness$/)",
    "test(/^certificate::certify::tool_lean::tutorial::/) | test(/^symbolic::symbolic_liveness::tool_z3::z3_lasso_search_agrees_with_native_liveness_on_the_fixtures$/) | test(/^apalache::apalache::tool_apalache::live_snowcat_accepts_public_tutorial_and_valid_corpus$/)",
  ],
  cli_page_readers: [
    "test(/^native::seen_disk::error_stops::the_cli_page_says_a_run_time_error_can_take_as_long_as_one_worker$/) | test(/^native::worker_panic::the_exit_code_table_names_the_internal_error_codes$/)",
    null,
  ],
  view_cli: [
    "test(/^cli::experimental::the_other_commands_keep_their_text_on_a_tla_entry$/) | test(/^cli::robust_cli::compile_check_and_view_accept_arbitrary_crlf_source_names$/) | test(/^modules::refinement_jobs::mapped_frame::a_mapped_step_invariant_has_its_frame_in_the_state_graph$/) | test(/^generated::corpus_native_cases$/)",
    null,
  ],
};
export const JOIN_SKIP: Record<string, string[]> = {
  "tla_input:tool_tlc": ["tla_input::corpus::tool_tlc::tool_tlc_census_models_agree_with_tlc"],
};
export const STORAGE_MODULES = [
  "^native::(seen_disk|level_disk|value_gc\\w*|spill_left)::",
  "^cli::(stops|stop_verdict|clock_note)::",
];
export const EMITTER_RULES = "Lean and TLC emitter rules";
export const LEAN_TALIA = "Lean Talia library";
export const DEFAULT_TESTS = "Nextest (default)";
export const TOOL_TESTS = "Nextest (full, selected tools only)";
export const SEED_TESTS = "Symbolic seeds";
export const REPORT_TESTS = "Report models and mutations";
export const TREE_CHECK_COMMAND = ["just", "check"];
export const RELEASE_GATE_COMMAND = [
  "cargo",
  "nextest",
  "run",
  "--release",
  "--locked",
  "--no-fail-fast",
  "--profile",
  "full",
];

function ruleLines(path: string) {
  const lines: RuleLine[] = [];
  for (const [i, line] of readFileSync(path, "utf8").split("\n").entries()) {
    const [rule, ...comment] = line.split("#");
    if (rule.trim()) lines.push([i + 1, rule.trim().split(/\s+/), comment.join("#").trim()]);
  }
  return lines;
}

export const PRIVATE_LINES = existsSync(PRIVATE_RULES) ? ruleLines(PRIVATE_RULES) : [];
export const PYTHON_ROOTS = new Map(
  readdirSync(join(ROOT, "tests/python"))
    .filter((name) => /^test_.*\.py$/.test(name))
    .map((name) => [basename(name, ".py"), "tests/python"]),
);
export const FORMAT_SKIP_PATHS = new Set(["tests/generated/corpus"]);
for (const [number, [directive, ...args]] of PRIVATE_LINES) {
  if (directive === "@python-root" && args.length === 2) PYTHON_ROOTS.set(args[0], args[1]);
  else if (directive === "@format-skip" && args.length === 1) FORMAT_SKIP_PATHS.add(args[0]);
  else if (directive.startsWith("@")) throw Error(`${PRIVATE_RULES}:${number}: invalid selector setting`);
}
const tools = ["apalache", "lean", "tlc", "z3"];
const toolUnits = (area: string) => tools.map((tool) => `${area}:tool_${tool}`);
const TOOL_UNITS = new Set(Object.keys(PREFIXES).flatMap(toolUnits));
const UNITS = new Set([
  ...Object.keys(PREFIXES),
  ...TOOL_UNITS,
  ...Object.keys(NAMED_UNITS),
  ...Array.from(PYTHON_ROOTS.keys(), (name) => `python:${name}`),
  "ci_scripts",
  "emitter",
  "emitter_rules",
  "fuzz",
  "lean_talia",
  "native_storage",
  "report_models",
  "serve_ui",
  "site_check",
  "symbolic_seeds",
]);
const SKIP = new Set([".git", ".tools", "target", "artifacts", "dist", "private"]);

export function glob(pattern: string) {
  let source = "";
  for (let i = 0; i < pattern.length; i++) {
    const c = pattern[i];
    if (c === "*") source += ".*";
    else if (c === "?") source += ".";
    else if (c === "[" && pattern.indexOf("]", i + 1) > i + 1) {
      const end = pattern.indexOf("]", i + 1);
      source += `[${pattern.slice(i + 1, end).replace(/^!/, "^")}]`;
      i = end;
    } else source += c.replace(/[\\^$.*+?()[\]{}|]/g, "\\$&");
  }
  return new RegExp(`^${source}$`, "su");
}

export function readRules(path = RULES): Rules {
  const base: Rule[] = [],
    extra: Rule[] = [];
  const sources: [string, RuleLine[]][] = [[path, ruleLines(path)]];
  if (path === RULES) sources.push([PRIVATE_RULES, PRIVATE_LINES]);
  for (const [file, lines] of sources) {
    for (const [number, [pattern, ...units], reason] of lines) {
      if (file === PRIVATE_RULES && ["@python-root", "@format-skip"].includes(pattern)) continue;
      const error = (message: string) => Error(`${file}:${number}: ${message}`);
      const special = units.includes("all") || units.includes("none");
      if (
        !units.length ||
        (special && units.length !== 1) ||
        units.some((unit) => {
          const name = unit.replace(/^join:/, "");
          return !UNITS.has(name) && !["-native_storage", "all", "none"].includes(name);
        })
      )
        throw error("give test units or one of all and none");
      if (units[0] === "all" && !reason) throw error("explain why the rule selects all tests");
      if (pattern.startsWith("+")) {
        if (pattern.length === 1 || special) throw error("an added rule needs a pattern and named units");
        extra.push([glob(pattern.slice(1)), units]);
      } else base.push([glob(pattern), units]);
    }
  }
  return [base, extra];
}

export function formatterReads(path: string) {
  return (
    extname(path) === ".tal" &&
    !path
      .split("/")
      .slice(0, -1)
      .some((part) => SKIP.has(part)) &&
    ![...FORMAT_SKIP_PATHS].some((dir) => path.startsWith(`${dir}/`))
  );
}

export function pathUnits(path: string, [base, extra]: Rules) {
  const row = base.find(([pattern]) => pattern.test(path));
  if (!row) return null;
  const units = row[1].filter((unit) => unit !== "-native_storage");
  const found = new Set(units.filter((unit) => unit !== "none"));
  if (!found.has("all") && formatterReads(path)) found.add("format");
  for (const [pattern, more] of extra) if (pattern.test(path)) for (const unit of more) found.add(unit);
  if (!row[1].includes("-native_storage") && ["native", "cli", "certificate"].some((unit) => found.has(unit)))
    found.add("native_storage");
  return found.size ? [...found] : units;
}

function git(...args: string[]) {
  const { exitCode, stdout, stderr } = Bun.spawnSync(["git", ...args], {
    cwd: ROOT,
  });
  if (exitCode) throw Error(stderr.toString().trim());
  return stdout.toString();
}
const gitPaths = (...args: string[]) =>
  git(...args)
    .split("\0")
    .filter(Boolean);
const commit = (rev: string) => git("rev-parse", "--verify", "--end-of-options", `${rev}^{commit}`).trim();
export const trackedPaths = () => gitPaths("ls-files", "-z");

export function changedPaths(rev: string) {
  const args = ["diff", "--name-only", "--no-renames", "-z"];
  const split = rev.indexOf("..");
  if (split >= 0) return gitPaths(...args, commit(rev.slice(0, split)), commit(rev.slice(split + 2)), "--");
  return [
    ...new Set([
      ...gitPaths(...args, commit(rev), "--"),
      ...gitPaths("ls-files", "--others", "--exclude-standard", "-z"),
    ]),
  ].sort();
}

export function select(paths: Iterable<string>, rules: Rules, join = false) {
  const units = new Set<string>(),
    missing = [];
  for (const path of paths) {
    const selected = pathUnits(path, rules);
    if (!selected) missing.push(path);
    else for (const unit of selected) if (join || !unit.startsWith("join:")) units.add(unit);
  }
  if (missing.length) throw Error(`no rule for:\n${missing.sort().join("\n")}`);
  units.delete("none");
  if (units.has("all")) for (const name of Object.keys(PREFIXES)) units.delete(name);
  return units.size ? [...units].sort() : ["none"];
}

export function joinUnits(units: string[]) {
  const added = units.includes("all")
    ? [...TOOL_UNITS]
    : units.filter((u) => Object.hasOwn(PREFIXES, u)).flatMap(toolUnits);
  const plain = new Set([...units.filter((u) => !u.startsWith("join:")), ...added]);
  for (const mark of units.filter((u) => u.startsWith("join:"))) {
    const unit = mark.slice(5);
    if (!plain.has(unit)) plain.add(mark);
    plain.add(unit);
  }
  return [...plain].sort();
}

export function clockTests(path = join(ROOT, ".config/nextest.toml")) {
  const block = readFileSync(path, "utf8").match(/# Clock tests:[\s\S]*?threads-required/);
  if (!block) throw Error(`Missing Nextest clock block in ${path}`);
  return Array.from(block[0].matchAll(/test\(=([\w:]+)\)/g), (match) => match[1]).sort();
}

const exactFilter = (names: Iterable<string>) => `test(/^(?:${[...names].sort().join("|")})$/)`;
export const storageFilter = () =>
  [...STORAGE_MODULES.map((m) => `test(/${m}/)`), exactFilter(clockTests())].join(" | ");
const prefixes = (units: string[]) => new Set(units.flatMap((unit) => PREFIXES[unit] ?? []));
const areaFilter = (names: Set<string>) => (names.size ? `test(/^(${[...names].sort().join("|")})::/)` : "none()");

export function nextestFilter(units: string[]) {
  if (units.includes("all")) return "all()";
  const names = prefixes(units);
  let expression = areaFilter(names);
  if (units.includes("native_storage"))
    expression = names.size ? `(${expression} | ${storageFilter()})` : storageFilter();
  else if (
    names.size &&
    ["native", "cli", ...clockTests().map((name) => name.split("::")[0])].some((name) => names.has(name))
  )
    expression = `(${expression}) - (${storageFilter()})`;
  const named = [...units]
    .sort()
    .map((unit) => NAMED_UNITS[unit]?.[0])
    .filter(Boolean);
  if (!named.length) return expression;
  return (expression === "none()" ? "" : `(${expression}) | `) + named.join(" | ");
}

function nextestCommands(units: string[], profile: string) {
  const nextest = [
    "cargo",
    "nextest",
    "run",
    "--cargo-profile",
    profile,
    "--features",
    "test-hooks",
    "--locked",
    "--no-fail-fast",
  ];
  let expression = nextestFilter(units);
  const clauses = [],
    exact = new Set<string>(),
    commands: Command[] = [];
  for (const tool of tools) {
    const suffix = `:tool_${tool}`;
    const areas = units.filter((u) => TOOL_UNITS.has(u) && u.endsWith(suffix)).map((u) => u.split(":")[0]);
    if (!areas.length) continue;
    const skip = areas
      .filter((area) => units.includes(`join:${area}${suffix}`))
      .flatMap((area) => JOIN_SKIP[area + suffix] ?? []);
    const names = prefixes(areas);
    const module = `::tool_${tool}(_[a-z_]+)?::`;
    const clause = `(${areaFilter(names)} & test(/${module}/))`;
    clauses.push(skip.length ? `(${clause} - ${exactFilter(skip)})` : clause);
    const pattern = new RegExp(module);
    const [readers] = toolReaders(ROOT);
    for (const [name, required] of readers)
      if (required.includes(tool) && names.has(name.split("::")[0]) && !pattern.test(name)) exact.add(name);
  }
  if (exact.size) {
    const names = prefixes(units);
    const overlap = [...exact].filter(
      (name) =>
        !/::tool_(tlc|apalache|z3|lean)(_[a-z_]+)?::/.test(name) &&
        (units.includes("all") || names.has(name.split("::")[0])),
    );
    if (overlap.length) expression += ` - ${exactFilter(overlap)}`;
    clauses.push(exactFilter(exact));
  }
  clauses.push(
    ...[...units]
      .sort()
      .map((unit) => NAMED_UNITS[unit]?.[1])
      .filter(Boolean),
  );
  if (expression !== "none()") commands.push([DEFAULT_TESTS, [...nextest, "-E", expression]]);
  if (clauses.length) commands.push([TOOL_TESTS, [...nextest, "--profile", "full", "-E", clauses.join(" | ")]]);
  return commands;
}

export function testCommands(
  selection: Iterable<string>,
  { python = "python3", profile = "test-fast", ci = false } = {},
) {
  const units = [...selection];
  if (profile === "release") profile = "release-hooks";
  const commands = nextestCommands(units, profile);
  const add = (unit: string, label: string, ...args: string[]) => {
    if (units.includes(unit)) commands.push([label, args]);
  };
  if (ci) {
    add(
      "emitter",
      "Emitter Rust dependencies",
      "cargo",
      "fetch",
      "--locked",
      "--manifest-path",
      "experiments/emitter/Cargo.toml",
    );
    add(
      "emitter",
      "Emitter Rust tests",
      "cargo",
      "test",
      "--release",
      "--locked",
      "--offline",
      "--manifest-path",
      "experiments/emitter/Cargo.toml",
    );
    add(
      "fuzz",
      "Fuzz harness dependencies",
      "cargo",
      "fetch",
      "--locked",
      "--manifest-path",
      "tools/talia-fuzz/Cargo.toml",
    );
  } else {
    add(
      "emitter",
      "Emitter Rust tests",
      "cargo",
      "test",
      "--locked",
      "--manifest-path",
      "experiments/emitter/Cargo.toml",
    );
    add(
      "fuzz",
      "Fuzz harness (talia binary)",
      "cargo",
      "build",
      "--release",
      "--locked",
      "--offline",
      "--bin",
      "talia",
    );
  }
  add(
    "fuzz",
    "Fuzz harness tests",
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
  );
  if (!ci) add("wasm", "The wasm build, smoke and parity", "just", "wasm-check");
  if (ci) add("serve_ui", "Workbench fixtures", "just", "test-serve-ui-fixtures");
  else add("serve_ui", "Workbench fixtures, units and browser", "just", "test-serve-ui");
  if (!ci) add("site_check", "The site: recorded engine output, talia.wasm and links", "just", "site-check");
  add(
    "emitter_rules",
    EMITTER_RULES,
    python,
    "-B",
    "scripts/lean/check_lean_emitter_rules.py",
    "--lean",
    process.env.TALIA_LEAN || "lean",
    "--java",
    process.env.TALIA_JAVA || "java",
    "--jar",
    process.env.TALIA_TLC_JAR || ".tools/tla2tools-1.7.4.jar",
  );
  add("report_models", REPORT_TESTS, "bash", "tests/self/check_reports.sh", profile);
  add(
    "symbolic_seeds",
    SEED_TESTS,
    python,
    "-B",
    "tests/symbolic-seeds/run.py",
    "--cargo-profile",
    profile,
    "--features",
    "test-hooks",
  );
  if (units.includes("lean_talia")) commands.push(...leanCommands(python));
  if (!ci) add("ci_scripts", "CI scripts", "just", "test-ci-scripts");
  for (const unit of units) {
    if (!unit.startsWith("python:")) continue;
    const name = unit.slice(7);
    const path = PYTHON_ROOTS.get(name);
    if (!path) throw Error(`unknown Python test: ${name}`);
    commands.push([`Python (${name})`, [python, "-B", "-m", "unittest", "discover", "-s", path, "-p", `${name}.py`]]);
  }
  return commands;
}

export function laneFor(label: string) {
  if (label === DEFAULT_TESTS) return "default";
  if (label === TOOL_TESTS) return "tools";
  if (label === SEED_TESTS) return "seeds";
  if (label === REPORT_TESTS) return "reports";
  if (label === EMITTER_RULES || label.startsWith(`${LEAN_TALIA} (`)) return "proofs";
  return "extras";
}

export function laneCommands(commands: Command[], lane?: string | null, archive?: string | null): Command[] {
  if (archive != null && !["default", "tools"].includes(lane ?? ""))
    throw new TypeError("--archive requires --lane default or --lane tools");
  if (!lane) return commands;
  const selected = commands.filter(([label]) =>
    lane === "local" ? laneFor(label) !== "proofs" : laneFor(label) === lane,
  );
  if (archive == null) return selected;
  if (!selected.length) throw new TypeError(`no Nextest command selected for archive lane ${lane}`);
  return selected.map(([label, cmd]) => [
    label,
    [
      ...cmd.slice(0, 3),
      "--archive-file",
      resolve(archive),
      "--workspace-remap",
      ROOT,
      "--extract-to",
      ROOT,
      "--extract-overwrite",
      ...cmd.slice(cmd.indexOf("--no-fail-fast")),
    ],
  ]);
}

export function quote(args: string[]) {
  return args.map((arg) => (/^[\w@%+=:,./-]+$/.test(arg) ? arg : `'${arg.replaceAll("'", "'\"'\"'")}'`)).join(" ");
}

export async function main(args = process.argv.slice(2)) {
  const string = { type: "string" } as const,
    flag = { type: "boolean" } as const;
  const { values: opts } = parseArgs({
    args,
    options: {
      changed: string,
      unit: string,
      "check-rules": flag,
      run: flag,
      ci: flag,
      lane: string,
      archive: string,
      join: flag,
      "cargo-profile": string,
      help: { ...flag, short: "h" },
    },
  });
  if (opts.help) {
    console.log(
      "bun scripts/testing/select_tests.ts (--changed REV|A..B | --unit UNIT | --check-rules) [--join] [--run] [--ci] [--lane proofs|default|tools|seeds|reports|extras|local] [--archive PATH] [--cargo-profile PROFILE]",
    );
    return 0;
  }
  if ([opts.changed, opts.unit, opts["check-rules"]].filter(Boolean).length !== 1)
    throw Error("Choose exactly one of --changed, --unit or --check-rules");
  if (opts.lane != null && !["proofs", "default", "tools", "seeds", "reports", "extras", "local"].includes(opts.lane))
    throw Error(`unknown lane: ${opts.lane}`);
  if (opts.unit && opts.unit !== "all" && !UNITS.has(opts.unit)) throw Error(`unknown unit: ${opts.unit}`);
  const rules = readRules();
  if (opts["check-rules"]) {
    if (opts.lane || opts.archive != null || opts.run)
      throw Error("--check-rules cannot run tests or select a lane or archive");
    const paths = trackedPaths();
    select(paths, rules);
    console.log(`Every tracked file has a rule (${paths.length} files).`);
    return 0;
  }
  let units = opts.unit ? [opts.unit] : select(changedPaths(opts.changed ?? ""), rules, opts.join);
  if (opts.join) units = joinUnits(units);
  const commands = laneCommands(
    testCommands(units, { ci: opts.ci, profile: opts["cargo-profile"] }),
    opts.lane,
    opts.archive,
  );
  const nextest = opts.lane === "tools" ? TOOL_TESTS : DEFAULT_TESTS;
  console.log(
    "Units: " +
      units.join(" ") +
      "\nNextest filter: " +
      (commands.find(([label]) => label === nextest)?.[1].at(-1) ?? "none()"),
  );
  for (const [label, args] of commands) console.log(`${label}: ${quote(args)}`);
  console.log("The tree checks (every gate runs them; not run by --run): " + quote(TREE_CHECK_COMMAND));
  if (opts.join) console.log("Release gate (the shipped build, not run by --run): " + quote(RELEASE_GATE_COMMAND));
  return opts.run ? runPlan(commands, opts.ci) : 0;
}

if (import.meta.main) {
  try {
    process.exitCode = await main();
  } catch (error) {
    console.error("select_tests: " + (error instanceof Error ? error.message : String(error)));
    process.exitCode =
      error instanceof TypeError ||
      (error instanceof Error &&
        "code" in error &&
        typeof error.code === "string" &&
        error.code.startsWith("ERR_PARSE_ARGS"))
        ? 2
        : 1;
  }
}
