import { spawnSync } from "node:child_process";
import type { Environment, Provider } from "./runners.ts";

export { type Environment, isolateTests, type Provider, provider } from "./runners.ts";

export const priorities = ["text", "docs", "model", "tooling", "workflow", "engine"] as const;
export type Change = (typeof priorities)[number];
const plain = new Set([
  ".gitignore",
  ".gitattributes",
  ".github/PULL_REQUEST_TEMPLATE.md",
  ".github/provenance.json",
  "CITATION.cff",
  "CONTRIBUTING.md",
  "SECURITY.md",
  "TRADEMARKS.md",
  "editor/README.md",
  "editor/textmate/README.md",
  "experiments/emitter/README.md",
  "grammar/README.md",
  "grammar/semantics.md",
  "libraries/tla/README.md",
  "libraries/tla/community/LICENSE",
  "libraries/tla/reference-5a47802/LICENSE",
  "proofs/README.md",
  "scripts/README.md",
  "src/backend/README.md",
  "src/parser/README.md",
  "src/serve/PROTOCOL.md",
  "tests/README.md",
]);
const standaloneWorkflows = new Set([
  ".github/workflows/site-deploy.yml",
  ".github/workflows/container.yml",
  ".github/workflows/z3-publish.yml",
  ".github/actionlint.yaml",
  ".github/allowed_signers",
]);
const libraryNotices = new Set(["libraries/LICENSE.CommunityModules", "libraries/tla/standard/LICENSE"]);
const tooling = new Set(["cli", "lsp", "format", "serve", "view", "wasm", "tooling", "mcp"]);
const files = new Set(["format.rs", "view.rs", "wasm.rs", "main.rs", "tooling.rs", "artifact.rs"]);

export function classifyPath(path: string): Change {
  if (
    plain.has(path) ||
    path.startsWith("LICENSE-") ||
    path.startsWith(".github/ISSUE_TEMPLATE/") ||
    path.startsWith(".github/readme/")
  )
    return "text";
  if (libraryNotices.has(path)) return "tooling";
  if (path.startsWith("skills/talia/references/docs/")) return "docs";
  if (path.startsWith("src/")) {
    const name = path.slice(4);
    if (files.has(name) || (name.includes("/") && tooling.has(name.split("/")[0]))) return "tooling";
    return "engine";
  }
  if (/^(grammar|libraries|vendor|\.cargo)\//.test(path) || path === ".gitmodules") return "engine";
  if (standaloneWorkflows.has(path)) return "tooling";
  if (/^(\.github|\.config)\//.test(path) || ["Cargo.toml", "Cargo.lock", "build.rs", "tool-stack.conf"].includes(path))
    return "workflow";
  if (
    path === "examples/public/upstream/LICENSE.md" ||
    path.startsWith("skills/talia/references/") ||
    path.startsWith("skills/talia-audit/") ||
    path.startsWith("skills/talia-workbench/")
  )
    return "tooling";
  if (
    path.startsWith("examples/") ||
    (path.startsWith("tests/") && path.endsWith(".tal")) ||
    path.endsWith("/port.json")
  )
    return "model";
  if (/^(site|docs)\//.test(path)) return "docs";
  return "tooling";
}

export function classify(paths: string[]): Change {
  let rank = 0;
  for (const path of paths) rank = Math.max(rank, priorities.indexOf(classifyPath(path)));
  return priorities[rank];
}

export function comparison(env: Environment, mode: Provider, cwd = process.cwd()) {
  const git = (...args: string[]) => spawnSync("git", args, { cwd, encoding: "utf8" });
  const manual = env.GITHUB_EVENT_NAME === "workflow_dispatch";
  const base = manual ? env.MANUAL_BASE : env.GITHUB_EVENT_NAME === "pull_request" ? env.PR_BASE : env.PUSH_BEFORE;
  if (manual && env.PARALLEL === "true" && (base || mode !== "github")) {
    throw new Error("Parallel runs require the GitHub provider and an empty base");
  }
  if (!base) return "";
  const valid = /^[0-9a-f]{40}$/.test(base) && git("cat-file", "-t", base).stdout.trim() === "commit";
  if (
    manual &&
    (!valid ||
      git("merge-base", "--is-ancestor", base, "HEAD").status !== 0 ||
      git("rev-parse", "HEAD").stdout.trim() === base)
  ) {
    throw new Error("Expected the full SHA of an earlier ancestor commit");
  }
  return valid ? base : "";
}
