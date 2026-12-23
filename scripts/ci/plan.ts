import { spawnSync } from "node:child_process";
import { appendFileSync, lstatSync } from "node:fs";
import {
  changedPaths,
  laneFor,
  pathUnits,
  type Rules,
  readRules,
  select,
  testCommands,
} from "../testing/select_tests.ts";
import { checkScripts } from "./check_scripts.ts";
import {
  type Change,
  classify,
  classifyPath,
  comparison,
  type Environment,
  isolateTests,
  type Provider,
  provider,
} from "./classify.ts";
import { ciOverview } from "./overview.ts";
import { trustedPR } from "./runners.ts";

export const lanes = ["default", "reports", "seeds", "tools"] as const;
export type Plan = {
  mode: Provider;
  isolate: boolean;
  pr_z3: boolean;
  base: string;
  class: Change;
  ci_scripts: boolean;
  static: boolean;
  pages: boolean;
  records: boolean;
  site: boolean;
  serve_ui: boolean;
  tools: boolean;
  proofs: boolean;
  emitter: boolean;
  lanes: (typeof lanes)[number][];
  lean: boolean;
  wasm: boolean;
};

export function contracts(text: string, release = false) {
  // The release guide includes shell recipes and indented steps. Keep all model and report fences.
  if (release && !/^[ \t]*(?:~~~|```(?!(?:sh|bash)?[ \t]*$))/m.test(text))
    text = text.replace(/^```(?:sh|bash)\n(?:[^`\n]*\n)*```[ \t]*$/gm, "");
  const result = [];
  let fence: string | undefined;
  for (const line of text.split(/(?<=\n)/)) {
    const content = line.trimStart();
    if (fence) {
      result.push(line);
      if (content.startsWith(fence) && [...content.trim()].every((c) => c === content[0])) fence = undefined;
    } else {
      fence = content.match(/^(?:`{3,}|~{3,})/)?.[0];
      if (fence || (!release && /^( {4}|\t)/.test(line)) || /[|<>{}]/.test(line) || /^(>|---)/.test(content))
        result.push(line);
    }
  }
  return result;
}

function proseOnly(base: string, path: string) {
  if (path !== "README.md" && (!/^docs\/.*\.mdx?$/.test(path) || /\/(cli|known-limits)\.md$/.test(path))) return false;
  const release = path === "docs/reference/release-procedure.md";
  const read = (ref: string) => spawnSync("git", ["show", ref + ":" + path], { encoding: "utf8" });
  const before = read(base),
    after = read("HEAD");
  return (
    before.status === 0 &&
    after.status === 0 &&
    JSON.stringify(contracts(before.stdout, release)) === JSON.stringify(contracts(after.stdout, release))
  );
}

const fixtures = ["python:test_install", "python:test_z3_cmake"];
export const staticUnits = new Set(["docs", "format", "site_check", "ci_scripts", ...fixtures]);

function staticPath(path: string, base: string, changed: Set<string>, rules: Rules) {
  if (classifyPath(path) === "text") return true;
  if (/^site\/(app|components)\/.*\.(tsx|css)$/.test(path) || /^site\/public\/.*\.(png|svg|webp|woff2)$/.test(path))
    return true;
  const mirror = "skills/talia/references/";
  if (path.startsWith(mirror))
    return changed.has(path.slice(mirror.length)) && proseOnly(base, path.slice(mirror.length));
  if (path === "README.md" || path.startsWith("docs/")) return proseOnly(base, path);
  const units = pathUnits(path, rules);
  if (
    !units ||
    units.includes("docs") ||
    units.includes("format") ||
    !lstatSync(path, { throwIfNoEntry: false })?.isFile()
  )
    return false;
  if (/^tests\/python\/test_\w+\.py$/.test(path)) return units.some((unit) => fixtures.includes(unit));
  return (
    units.includes("ci_scripts") &&
    (/^\.github\/workflows\/[\w-]+\.yml$/.test(path) ||
      /^(scripts\/(ci|testing|release)|tests\/workflows)\/.*\.ts$/.test(path) ||
      path === "tests/test-units.conf")
  );
}

export function checks(
  paths: string[],
  base: string,
  mode: Provider,
  units: string[],
  isolate = false,
  rules = readRules(),
) {
  const changed = new Set(paths);
  const lightweight =
    !!base &&
    paths.length > 0 &&
    units.length > 0 &&
    units.every((unit) => staticUnits.has(unit)) &&
    paths.every((path) => staticPath(path, base, changed, rules));
  const pages = lightweight && (units.includes("site_check") || changed.has("README.md"));
  const selected = new Set(testCommands(units, { ci: true }).map(([label]) => laneFor(label)));
  const broad = units.some((u) => u === "all" || /:tool_(tlc|apalache|z3|lean)$/.test(u));
  // Shortlist only areas that can select a current num-test-threads override.
  // The archived binaries and Nextest still decide the actual rows.
  const candidate = units.some((unit) =>
    ["all", "serve", "native_storage", "cli:tool_z3", "apalache:tool_apalache", "modules:tool_apalache"].includes(unit),
  );
  const split =
    !pages && mode !== "vm" && ((broad && selected.has("default") && selected.has("tools")) || (isolate && candidate));
  const active = split ? lanes.filter((lane) => selected.has(lane)) : [];
  const lean = units.some((u) => ["tutorial_models", "view_layout"].includes(u) || u.endsWith(":tool_lean"));
  const extrasTools = units.includes("fuzz");
  const localTools = units.some((u) => u === "tutorial_models" || /:tool_(tlc|apalache)$/.test(u));
  const tools = !pages && (extrasTools || (!active.length && localTools));
  const site = !pages && (units.includes("site_check") || changed.has("scripts/install.sh"));
  const records =
    site ||
    units.includes("all") ||
    paths.some(
      (p) =>
        classifyPath(p) === "engine" ||
        (p.startsWith("src/") && classifyPath(p) !== "text") ||
        ["Cargo.toml", "Cargo.lock", "build.rs", "tool-stack.conf"].includes(p),
    );
  return {
    static: lightweight,
    pages,
    records,
    site,
    serve_ui: units.includes("serve_ui") && !pages,
    tools,
    proofs: selected.has("proofs") && !pages,
    emitter: units.includes("emitter_rules"),
    lanes: active,
    lean: lean && !pages,
    wasm: units.includes("wasm") && !pages,
  };
}

export function plan(env: Environment): Plan {
  const mode = provider(env);
  const base = comparison(env, mode);
  const isolate = isolateTests(env, mode);
  if (!base)
    return {
      mode,
      isolate,
      pr_z3: trustedPR(env),
      base,
      class: "engine",
      ci_scripts: true,
      static: false,
      pages: false,
      records: true,
      site: true,
      serve_ui: false,
      tools: false,
      lean: false,
      wasm: true,
      proofs: false,
      emitter: false,
      lanes: isolate && env.PARALLEL !== "true" ? ["default"] : [],
    };
  const paths = changedPaths(base + "..HEAD");
  if (env.GITHUB_EVENT_NAME === "pull_request" && paths.some((path) => path.endsWith(".py"))) {
    checkScripts(base, "HEAD");
  }
  const rules = readRules();
  const units = select(paths, rules);
  const jobs = checks(paths, base, mode, units, isolate, rules);
  const kind = classify(paths);
  const hosted = jobs.static || kind === "text";
  return {
    mode: hosted ? "github" : mode,
    isolate: !hosted && isolate,
    pr_z3: trustedPR(env),
    base,
    class: kind,
    ci_scripts: units.includes("ci_scripts") || units.includes("all"),
    ...jobs,
  };
}

if (import.meta.main) {
  try {
    const result = plan(process.env);
    console.log(JSON.stringify(result, null, 2));
    if (process.env.GITHUB_OUTPUT) {
      for (const [key, value] of Object.entries(result)) {
        appendFileSync(
          process.env.GITHUB_OUTPUT,
          key + "=" + (typeof value === "string" ? value : JSON.stringify(value)) + "\n",
        );
      }
    }
    if (process.env.GITHUB_STEP_SUMMARY) {
      appendFileSync(process.env.GITHUB_STEP_SUMMARY, ciOverview(result, process.env.PARALLEL === "true"));
    }
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  }
}
