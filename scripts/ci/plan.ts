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

export const lanes = ["default", "reports", "seeds", "tools"] as const;
export type Plan = {
  mode: Provider;
  isolate: boolean;
  base: string;
  class: Change;
  ci_scripts: boolean;
  readme_excerpt: boolean;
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
  rust: boolean;
  recursion: boolean;
  ui_only: boolean;
};

export function contracts(text: string, release = false, mdx = false) {
  // The release guide includes shell recipes and indented steps. Keep all model and report fences.
  if (release && !/^[ \t]*(?:~~~|```(?!(?:sh|bash)?[ \t]*$))/m.test(text))
    text = text.replace(/^```(?:sh|bash)\n(?:[^`\n]*\n)*```[ \t]*$/gm, "");
  const result = [];
  let fence: string | undefined;
  let htmlDepth = 0;
  let shotOpen = false;
  for (const line of text.split(/(?<=\n)/)) {
    const content = line.trimStart();
    if (fence) {
      result.push(line);
      if (content.startsWith(fence) && [...content.trim()].every((c) => c === content[0])) fence = undefined;
    } else {
      fence = content.match(/^(?:`{3,}|~{3,})/)?.[0];
      if (fence) {
        result.push(line);
        continue;
      }
      if (htmlDepth > 0 || /^<(?:div|picture)\b/i.test(content)) {
        htmlDepth += (content.match(/<(?:div|picture)\b/gi) ?? []).length;
        htmlDepth -= (content.match(/<\/(?:div|picture)>/gi) ?? []).length;
        if (htmlDepth < 0) htmlDepth = 0;
        continue;
      }
      if (mdx && (shotOpen || /^<WorkbenchShot\b/.test(content))) {
        if (!/[{}]/.test(line)) {
          shotOpen = !/\/>/.test(content);
          continue;
        }
        shotOpen = false;
      }
      if ((!release && /^( {4}|\t)/.test(line)) || (mdx && (/<[A-Z]\w*[\s/>]/.test(content) || /[{}]/.test(line))))
        result.push(line);
    }
  }
  return result;
}

export function isSkillDoc(path: string) {
  return (
    path === "skills/talia/SKILL.md" ||
    path === "skills/talia-audit/SKILL.md" ||
    path === "skills/talia-import/SKILL.md" ||
    path === "skills/talia-workbench/SKILL.md" ||
    /^skills\/talia\/references\/[^/]+\.md$/.test(path)
  );
}

export function skillContracts(text: string) {
  const result = [];
  let fence: string | undefined;
  let lastNonEmpty = "";
  for (const line of text.split(/(?<=\n)/)) {
    const content = line.trimStart();
    const trimmed = content.trim();
    if (fence) {
      result.push(line);
      if (content.startsWith(fence) && [...trimmed].every((c) => c === content[0])) fence = undefined;
      continue;
    }
    fence = content.match(/^(?:`{3,}|~{3,})/)?.[0];
    if (fence) {
      if (lastNonEmpty) result.push(`before-fence:${lastNonEmpty}`);
      result.push(line);
      continue;
    }
    if (
      /^( {4}|\t)/.test(line) ||
      /^#{1,6}\s/.test(content) ||
      /^\|[ \t]*(?:`|\d+[ \t]*\|)/.test(content) ||
      /reserve\.py:\d+|\(line \d+\)|Count\.tla:|result: equal|TLC 1\.7\.4/.test(line)
    ) {
      result.push(line);
    }
    if (trimmed) lastNonEmpty = trimmed;
  }
  const flat = text.replace(/\n/g, " ");
  for (const phrase of [
    "holds only because of fair ship",
    "holds only because of fair return_copy (fair to each m separately)",
  ]) {
    if (flat.includes(phrase)) result.push(`phrase:${phrase}`);
  }
  return result;
}

function proseOnly(base: string, path: string) {
  const skill = isSkillDoc(path);
  if (!skill && path !== "README.md" && (!/^docs\/.*\.mdx?$/.test(path) || /\/(cli|known-limits)\.md$/.test(path)))
    return false;
  const release = path === "docs/reference/release-procedure.md";
  const mdx = path.endsWith(".mdx");
  const read = (ref: string) => spawnSync("git", ["show", ref + ":" + path], { encoding: "utf8" });
  const before = read(base),
    after = read("HEAD");
  const extract = (text: string) => (skill ? skillContracts(text) : contracts(text, release, mdx));
  return (
    before.status === 0 &&
    after.status === 0 &&
    JSON.stringify(extract(before.stdout)) === JSON.stringify(extract(after.stdout))
  );
}

const fixtures = ["python:test_install", "python:test_z3_cmake"];
export const staticUnits = new Set(["docs", "format", "site_check", "ci_scripts", ...fixtures]);
const nonRecordedSource = new Set(["src/cli/upgrade.rs", "src/serve/ui.html"]);
const isUiOnlyFile = (path: string) =>
  path.startsWith("serve-ui/") && !path.startsWith("serve-ui/fixtures/") && !path.startsWith("serve-ui/src/fixtures/");

export function isStaticUnit(unit: string, paths: string[], rules: Rules) {
  if (staticUnits.has(unit)) return true;
  return unit === "cli" && paths.every((path) => isSkillDoc(path) || !pathUnits(path, rules)?.includes("cli"));
}

const staticCiFiles = new Set([
  "CHANGELOG.md",
  "Dockerfile",
  ".github/actionlint.yaml",
  ".github/allowed_signers",
  ".github/actions/setup-bun/action.yml",
  ".github/actions/setup-jvm/action.yml",
  ".github/actions/setup-lean/action.yml",
  ".github/actions/replay-nextest/action.yml",
  "scripts/package.json",
  "scripts/bun.lock",
  "scripts/biome.json",
  "scripts/tsconfig.json",
  "libraries/LICENSE.CommunityModules",
  "libraries/tla/standard/LICENSE",
  "tests/test-units.conf",
]);

function staticPath(path: string, base: string, changed: Set<string>, rules: Rules) {
  if (classifyPath(path) === "text") return true;
  if (/^site\/(app|components)\/.*\.(tsx|css)$/.test(path) || /^site\/public\/.*\.(png|svg|webp|woff2)$/.test(path))
    return true;
  const mirror = "skills/talia/references/docs/";
  if (path.startsWith(mirror)) {
    const doc = "docs/" + path.slice(mirror.length);
    return changed.has(doc) && proseOnly(base, doc);
  }
  if (isSkillDoc(path)) return proseOnly(base, path);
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
    (staticCiFiles.has(path) ||
      /^\.github\/workflows\/[\w-]+\.yml$/.test(path) ||
      /^(scripts\/(ci|testing|release|conformance|z3)|tests\/workflows)\/.*\.ts$/.test(path) ||
      /^scripts\/third_party\/licenses\//.test(path) ||
      /^tests\/self\/.*_map\.json$/.test(path))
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
    units.every((unit) => isStaticUnit(unit, paths, rules)) &&
    paths.every((path) => staticPath(path, base, changed, rules));
  const pages = lightweight && units.includes("site_check");
  const ui_only =
    !lightweight &&
    !!base &&
    units.includes("serve_ui") &&
    !units.includes("site_check") &&
    units.every((unit) => unit === "serve_ui" || isStaticUnit(unit, paths, rules)) &&
    paths.every((path) => isUiOnlyFile(path) || staticPath(path, base, changed, rules));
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
        (p.startsWith("src/") && classifyPath(p) !== "text" && !nonRecordedSource.has(p)) ||
        ["Cargo.toml", "Cargo.lock", "build.rs", "tool-stack.conf"].includes(p),
    );
  const rust =
    !lightweight &&
    (!base ||
      paths.some(
        (p) =>
          p.endsWith(".rs") ||
          ["Cargo.toml", "Cargo.lock", "build.rs", "tool-stack.conf"].includes(p) ||
          /^(grammar|libraries|vendor|\.cargo|tests\/(it|generated|self|support|fixtures)|tools|experiments\/emitter)\//.test(
            p,
          ),
      ));
  const recursion =
    !lightweight &&
    (!base ||
      paths.some(
        (p) =>
          classifyPath(p) === "engine" ||
          p.endsWith(".tal") ||
          /^(src\/(backend|parser)|examples|scripts\/tlc)\//.test(p),
      ));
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
    rust,
    recursion,
    ui_only,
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
      base,
      class: "engine",
      ci_scripts: true,
      readme_excerpt: false,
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
      rust: true,
      recursion: true,
      ui_only: false,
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
  const nonReadmeUnits = select(
    paths.filter((path) => path !== "README.md"),
    rules,
  );
  const fullScripts = nonReadmeUnits.includes("ci_scripts") || nonReadmeUnits.includes("all");
  return {
    mode: hosted ? "github" : mode,
    isolate: !hosted && isolate,
    base,
    class: kind,
    ci_scripts: fullScripts,
    readme_excerpt: !fullScripts && paths.includes("README.md"),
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
