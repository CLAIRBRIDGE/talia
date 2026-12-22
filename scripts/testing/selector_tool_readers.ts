import { readFileSync, statSync } from "node:fs";
import { basename, dirname, join, resolve } from "node:path";

type Item = { body: string[] } & (
  | { kind: "fn"; name: string; attrs: string[][] }
  | { kind: "mod"; name: string; attrs: string[][]; inline: boolean }
  | { kind: "use" }
);
type RustFunction = {
  file: string;
  text: string;
  test: boolean;
  scope: string[];
  imports: Map<string, string[]>;
  globs: string[][];
  calls: Set<string>;
  edges: Set<string>;
  needs: Set<string>;
};
export type Readers = [tests: Map<string, string[]>, helpers: Map<string, [file: string, tools: string[]]>];

const LEX =
  /\/\/[^\n]*|\/\*|(?:b|c)?r(#+)"[\s\S]*?"\1|(?:b|c)?r"[^"]*"|(?:b|c)?"(?:\\[\s\S]|[^"\\])*"|b?'(?:\\(?:u\{[0-9a-fA-F_]+\}|x[0-9a-fA-F]{2}|.)|[^'\\\n])'|[A-Za-z_]\w*|::|[^\s]/g;
const TOOLS = new Map([
  ...[
    "Java/TLC",
    "TLC",
    "TLC jar",
    "pinned TLC jar",
    "the pinned 1.8 build of TLC (TALIA_TLC_PINNED)",
    "TALIA_TLC_PINNED",
  ].map((name) => [JSON.stringify(name), "tlc"] as const),
  ['"Apalache"', "apalache"],
  ['"Z3"', "z3"],
  ['"Lean"', "lean"],
  ['"Lean reference talia-ref (TALIA_REF_BIN)"', "lean"],
]);
const GUARDS = new Set(["skip_without", "skip_optional", "require_tool"]);
const Z3_OVERRIDE = '"TALIA_Z3"';

function tokenize(text: string) {
  const words = [];
  const comment = /\/\*|\*\//g;
  LEX.lastIndex = 0;

  while (true) {
    const match = LEX.exec(text);
    if (!match) break;
    const [word] = match;
    if (word === "/*") {
      comment.lastIndex = LEX.lastIndex;
      let depth = 1;
      while (depth) {
        const token = comment.exec(text);
        if (!token) break;
        depth += token[0] === "/*" ? 1 : -1;
      }
      if (depth) throw Error("Unterminated Rust block comment");
      LEX.lastIndex = comment.lastIndex;
    } else if (!word.startsWith("//")) words.push(word);
  }
  return words;
}

function groups(words: string[]) {
  const stack: number[] = [],
    ends = new Map<number, number>();
  for (const [index, word] of words.entries()) {
    if (["(", "[", "{"].includes(word)) stack.push(index);
    if ([")", "]", "}"].includes(word)) {
      const start = stack.pop();
      if (start === undefined) throw Error("Unbalanced Rust delimiters");
      ends.set(start, index);
    }
  }
  if (stack.length) throw Error("Unbalanced Rust delimiters");
  return {
    get: (index: number) => ends.get(index),
    end(index: number) {
      const end = ends.get(index);
      if (end === undefined) throw Error("Unbalanced Rust delimiters");
      return end;
    },
  };
}

function* usePaths(words: string[], prefix: string[] = []): Generator<string[]> {
  let path: string[] = [];
  for (const [i, word] of words.entries()) {
    if (word === "{") {
      const end = groups(words).end(i);
      yield* usePaths(words.slice(i + 1, end), [...prefix, ...path]);
      yield* usePaths(words.slice(end + 1), prefix);
      return;
    }
    if (word === ",") {
      if (path.length) yield [...prefix, ...path];
      path = [];
    } else if (word !== "::") path.push(word);
  }
  if (path.length) yield [...prefix, ...path];
}

function* items(words: string[]): Generator<Item> {
  const ends = groups(words);
  let attrs: string[][] = [];
  for (let i = 0; i < words.length; i++) {
    const kind = words[i],
      name = words[i + 1];
    if (kind === "#" && name === "[") {
      const end = ends.end(i + 1);
      attrs.push(words.slice(i + 2, end));
      i = end;
      continue;
    }
    if (kind === "mod" && ["{", ";"].includes(words[i + 2])) {
      const end = ends.get(i + 2) ?? i + 2;
      yield {
        kind,
        name,
        attrs,
        body: words.slice(i + 3, end),
        inline: words[i + 2] === "{",
      };
      i = end;
    } else if (kind === "use") {
      const end = words.indexOf(";", i + 1);
      if (end < 0) throw Error("Unterminated Rust use declaration");
      yield { kind, body: words.slice(i + 1, end) };
      i = end;
    } else if (kind === "fn" && name && /^[A-Za-z_]\w*$/.test(name)) {
      let start = i + 2;
      while (start < words.length && !["{", ";"].includes(words[start])) start = (ends.get(start) ?? start) + 1;
      i = ends.get(start) ?? start;
      if (words[start] === "{") yield { kind, name, attrs, body: words.slice(start + 1, i) };
    } else if (ends.get(i) !== undefined) {
      i = ends.end(i);
      if (kind !== "{") continue;
    } else if (kind !== ";") continue;
    attrs = [];
  }
}

function modulePath(scope: string[], parts: string[]) {
  if (parts[0] === "crate") return parts.slice(1);
  if (parts[0] === "self") return [...scope, ...parts.slice(1)];
  let up = 0;
  while (parts[up] === "super") up++;
  return [...scope.slice(0, Math.max(0, scope.length - up)), ...parts.slice(up)];
}

function callArgs(text: string) {
  const args = [];
  let start = 0,
    depth = 0;
  for (const token of text.matchAll(/"[^"]*"|[^ ]+/g)) {
    const [word] = token;
    if (depth === 0 && word === ")") return [...args, text.slice(start, token.index).trim()];
    if (depth === 0 && word === ",") {
      args.push(text.slice(start, token.index).trim());
      start = token.index + 1;
    }
    if (["(", "[", "{"].includes(word)) depth++;
    if ([")", "]", "}"].includes(word)) depth--;
  }
  return args;
}

function discovery(path: string) {
  if (path.endsWith("solver::discover")) return "z3";
  if (path.endsWith("trace::discover")) return "tlc";
  if (path.split("::").at(-1) === "discover_apalache") return "apalache";
}

export function scanCrate(root: string, read: (path: string) => string | null | undefined): Readers {
  const functions = new Map<string, RustFunction>();
  function lookup(name: string) {
    const fn = functions.get(name);
    if (!fn) throw Error(`Missing Rust function: ${name}`);
    return fn;
  }
  function scan(scope: string[], file: string, folder: string, words: string[]) {
    const imports = new Map<string, string[]>(),
      globs: string[][] = [];
    for (const item of items(words)) {
      const { kind, body } = item;
      if (kind === "fn") {
        const { name, attrs } = item;
        const text = body
          .map((w) => (/^(?:"|r"|r#|br|b"|c")/.test(w) && !TOOLS.has(w) && w !== Z3_OVERRIDE ? '""' : w))
          .join(" ")
          .replaceAll(" :: ", "::");
        functions.set([...scope, name].join("::"), {
          file,
          text,
          test: attrs.some((a) => a.join(" ") === "test"),
          scope,
          imports,
          globs,
          calls: new Set(),
          edges: new Set(),
          needs: new Set(),
        });
      } else if (kind === "use") {
        for (const path of usePaths(body)) {
          if (path.at(-1) === "*") globs.push(modulePath(scope, path.slice(0, -1)));
          else if (path.at(-2) === "as") imports.set(path[path.length - 1], path.slice(0, -2));
          else if (path.at(-1) === "self") imports.set(path[path.length - 2], path.slice(0, -1));
          else imports.set(path[path.length - 1], path);
        }
      } else if (item.inline) {
        const { name } = item;
        scan([...scope, name], file, join(folder, name), body);
      } else {
        const { name, attrs } = item;
        const override = attrs.find((a) => a[0] === "path" && a[1] === "=")?.[2].slice(1, -1);
        const options = override
          ? [resolve(dirname(file), override)]
          : [resolve(folder, `${name}.rs`), resolve(folder, name, "mod.rs")];
        for (const child of options) {
          const source = read(child);
          if (source == null) continue;
          scan(
            [...scope, name],
            child,
            override || basename(child) === "mod.rs" ? dirname(child) : child.slice(0, -3),
            tokenize(source),
          );
          break;
        }
      }
    }
  }
  const source = read(root);
  if (source == null) throw Error(`Missing crate root: ${root}`);
  scan([], root, dirname(root), tokenize(source));

  function targetOf({ scope, imports, globs }: RustFunction, parts: string[]) {
    const direct = modulePath(scope, parts).join("::");
    if (functions.has(direct)) return direct;
    const binding = imports.get(parts[0]);
    if (binding) {
      const imported = [...binding, ...parts.slice(1)];
      const target = modulePath(scope, imported).join("::");
      return functions.has(target) ? target : imported.join("::");
    }
    for (const prefix of globs) {
      const target = [...prefix, ...parts].join("::");
      if (functions.has(target)) return target;
    }
    return direct;
  }

  for (const fn of functions.values()) {
    const { text, needs, calls, edges } = fn;
    for (const match of text.matchAll(/\b((?:\w+::)*\w+) (?:\(|(?=\)))/g)) {
      const path = match[1],
        parts = path.split("::"),
        target = targetOf(fn, parts);
      const args = () => callArgs(text.slice(match.index + match[0].length));
      const tool = discovery(path) || discovery(target);
      if (tool) needs.add(tool);
      if (path === "env" && text.slice(match.index - 2, match.index) === ". " && args()[0] === Z3_OVERRIDE)
        needs.add("z3");
      if (GUARDS.has(parts[parts.length - 1])) {
        const [name, condition] = args();
        const required = TOOLS.get(name);
        if (required && condition && !/^(true$|false$|Ok |Ok::)/.test(condition)) needs.add(required);
      }
      if (functions.has(target)) calls.add(target);
      if (target === "apalache::engines_coverage::have") {
        const values = args();
        for (const [i, name] of ["tlc", "z3", "apalache"].entries()) if (values[i + 1] !== "false") needs.add(name);
      } else if (target === "symbolic::map_sum_symbolic::available") {
        if (args()[0] !== "false") needs.add("apalache");
        if (args()[0] !== "true") needs.add("z3");
      } else if (target === "generated::corpus::run" && args()[1] === "false") continue;
      else if (functions.has(target) && !target.startsWith("test_tools::")) edges.add(target);
    }
  }
  let changed: boolean;
  do {
    changed = false;
    for (const { needs, edges } of functions.values()) {
      const before = needs.size;
      for (const edge of edges) for (const tool of lookup(edge).needs) needs.add(tool);
      if (needs.size !== before) changed = true;
    }
  } while (changed);
  const tests: Readers[0] = new Map(),
    helpers: Readers[1] = new Map();
  for (const [key, fn] of functions) if (fn.test && fn.needs.size) tests.set(key, [...fn.needs].sort());
  const reachable = new Set(tests.keys());
  for (const key of reachable) {
    const { file, calls, needs } = lookup(key);
    for (const call of calls) reachable.add(call);
    if (!tests.has(key) && needs.size && !key.startsWith("test_tools::")) helpers.set(key, [file, [...needs].sort()]);
  }
  return [tests, helpers];
}

const cache = new Map<string, Readers>();
export function toolReaders(root: string): Readers {
  const cached = cache.get(root);
  if (cached) return cached;
  const read = (path: string) =>
    statSync(path, { throwIfNoEntry: false })?.isFile() ? readFileSync(path, "utf8") : null;
  const tests: Readers[0] = new Map(),
    helpers: Readers[1] = new Map();
  for (const file of ["tests/it/main.rs", "src/lib.rs", "src/main.rs"]) {
    const [found, called] = scanCrate(join(root, file), read);
    for (const [name, tools] of found) tests.set(name, tools);
    for (const [name, info] of called) helpers.set(name, info);
  }
  const readers: Readers = [tests, helpers];
  cache.set(root, readers);
  return readers;
}
