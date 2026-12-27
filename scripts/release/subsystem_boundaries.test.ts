import { expect, test } from "bun:test";
import { readdirSync, readFileSync, statSync } from "node:fs";
import { join, relative } from "node:path";
import { classifyReleasePath, SUBSYSTEMS, type Subsystem } from "./provenance.ts";

const root = join(import.meta.dir, "../..");
const srcRoot = join(root, "src");

function walkRust(dir: string, out: string[] = []): string[] {
  for (const name of readdirSync(dir)) {
    const full = join(dir, name);
    if (statSync(full).isDirectory()) walkRust(full, out);
    else if (name.endsWith(".rs")) out.push(full);
  }
  return out;
}

/** Strips Rust comments and string/char literals so `crate::` matching sees only code tokens. */
function stripCommentsAndStrings(source: string): string {
  let out = "";
  let i = 0;
  const n = source.length;
  while (i < n) {
    const ch = source[i];
    const next = source[i + 1];
    // Line comment
    if (ch === "/" && next === "/") {
      i += 2;
      while (i < n && source[i] !== "\n") i++;
      continue;
    }
    // Nested block comment
    if (ch === "/" && next === "*") {
      let depth = 1;
      i += 2;
      while (i < n && depth > 0) {
        if (source[i] === "/" && source[i + 1] === "*") {
          depth++;
          i += 2;
        } else if (source[i] === "*" && source[i + 1] === "/") {
          depth--;
          i += 2;
        } else {
          if (source[i] === "\n") out += "\n";
          i++;
        }
      }
      out += " ";
      continue;
    }
    // Raw string r#"..."# or br#"..."#
    if ((ch === "r" || (ch === "b" && next === "r")) && (i === 0 || !/\w/.test(source[i - 1]))) {
      let j = ch === "b" ? i + 2 : i + 1;
      let hashes = 0;
      while (j < n && source[j] === "#") {
        hashes++;
        j++;
      }
      if (j < n && source[j] === '"') {
        j++;
        const close = `"${"#".repeat(hashes)}`;
        const end = source.indexOf(close, j);
        if (end === -1) break;
        i = end + close.length;
        out += " ";
        continue;
      }
    }
    // Normal string literal
    if (ch === '"') {
      i++;
      while (i < n) {
        if (source[i] === "\\") i += 2;
        else if (source[i] === '"') {
          i++;
          break;
        } else i++;
      }
      out += " ";
      continue;
    }
    out += ch;
    i++;
  }
  return out;
}

/** Extracts top-level `crate::<mod>` module references (direct and grouped `crate::{...}`). */
function crateRefs(source: string): string[] {
  const clean = stripCommentsAndStrings(source);
  const refs = new Set<string>();
  for (const match of clean.matchAll(/\bcrate\s*::\s*([a-zA-Z_][a-zA-Z0-9_]*)(?:\s*::\s*([a-zA-Z_][a-zA-Z0-9_]*))?/g)) {
    const mod = match[1];
    const sub = match[2];
    refs.add(sub ? `${mod}::${sub}` : mod);
  }
  for (const match of clean.matchAll(/\bcrate\s*::\s*\{([^}]+)\}/g)) {
    for (const part of match[1].split(",")) {
      const m = part.match(/^\s*([a-zA-Z_][a-zA-Z0-9_]*)(?:\s*::\s*([a-zA-Z_][a-zA-Z0-9_]*))?/);
      if (m) refs.add(m[2] ? `${m[1]}::${m[2]}` : m[1]);
    }
  }
  return [...refs].sort();
}

const LEAF_MODULES: Record<string, Subsystem> = {
  mcp: "workbench",
  serve: "workbench",
  graph_file: "workbench",
  cli: "cli",
  lsp: "lsp",
  wasm: "wasm",
  tla_input: "tla-import",
};

test("core engine files never import isolated leaf release subsystems", () => {
  const violations: string[] = [];
  for (const file of walkRust(srcRoot)) {
    const rel = relative(root, file).replaceAll("\\", "/");
    if (rel === "src/lib.rs" || rel === "src/main.rs") continue;
    const owner = classifyReleasePath(rel);
    if (owner !== "core") continue;
    const refs = crateRefs(readFileSync(file, "utf8"));
    for (const ref of refs) {
      const [top, second] = ref.split("::");
      if (!Object.hasOwn(LEAF_MODULES, top)) continue;
      // `src/lsp/json.rs` is classified as `core`, so importing `crate::lsp::json` stays inside `core`.
      if (top === "lsp" && second === "json") continue;
      violations.push(`${rel} (core) imports crate::${ref} (leaf subsystem ${LEAF_MODULES[top]})`);
    }
  }
  expect(violations).toEqual([]);
});

test("leaf release subsystems stay isolated from unrelated leaf subsystems", () => {
  // Known intentional intra-binary surface edges:
  // - `cli` invokes `mcp`, `serve`, `lsp`, `tla_input`
  // - `lsp` may stay independent; `workbench` spans `mcp`, `serve`, `graph_file`
  const allowedCross: Record<Subsystem, Set<Subsystem>> = {
    cli: new Set(SUBSYSTEMS),
    workbench: new Set(["workbench"]),
    lsp: new Set(["lsp"]),
    wasm: new Set(["wasm"]),
    "tla-import": new Set(["tla-import"]),
  };
  const violations: string[] = [];
  for (const file of walkRust(srcRoot)) {
    const rel = relative(root, file).replaceAll("\\", "/");
    if (rel === "src/lib.rs" || rel === "src/main.rs") continue;
    const owner = classifyReleasePath(rel);
    if (owner === "core" || owner === "carry-forward") continue;
    for (const ref of crateRefs(readFileSync(file, "utf8"))) {
      const [top, second] = ref.split("::");
      if (!Object.hasOwn(LEAF_MODULES, top)) continue;
      if (top === "lsp" && second === "json") continue;
      const target = LEAF_MODULES[top];
      if (!allowedCross[owner].has(target)) {
        violations.push(`${rel} (${owner}) imports crate::${ref} (${target})`);
      }
    }
  }
  expect(violations).toEqual([]);
});

test("src/lsp/json.rs and core checking modules classify as core", () => {
  expect(classifyReleasePath("src/lsp/json.rs")).toBe("core");
  expect(classifyReleasePath("src/lsp/server.rs")).toBe("lsp");
  expect(classifyReleasePath("src/explore/mod.rs")).toBe("core");
  expect(classifyReleasePath("src/view/mod.rs")).toBe("core");
  expect(classifyReleasePath("src/mcp/tools.rs")).toBe("workbench");
  expect(classifyReleasePath("src/serve/checking.rs")).toBe("workbench");
  expect(classifyReleasePath("src/serve/ui.html")).toBe("workbench");
  expect(classifyReleasePath("src/graph_file/mod.rs")).toBe("workbench");
  expect(classifyReleasePath("src/cli/upgrade.rs")).toBe("cli");
  expect(classifyReleasePath("src/wasm.rs")).toBe("wasm");
  expect(classifyReleasePath("src/tla_input/mod.rs")).toBe("tla-import");
  expect(classifyReleasePath("docs/learn/tutorial.md")).toBe("carry-forward");
});
