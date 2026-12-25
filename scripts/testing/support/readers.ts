import { readFileSync, statSync } from "node:fs";
import { basename, dirname, extname, join, normalize } from "node:path/posix";
import { glob, PREFIXES, pathUnits, ROOT, type Rules } from "../select_tests.ts";
import { NAMED_READERS, READER_ROOTS, READER_SCOPES, SHARED_RUST_READERS } from "./fixtures.ts";

type Node = {
  start: number;
  end: number;
  names: string[];
  imports: [string, string, number][];
  reads: string[];
  eager: boolean;
};
type Readers = Map<string, Set<string>>;
type Lists = Map<string, string[]>;
type Gap = [kind: string, source: string, line: number, unit: string, reference: string, paths: string[]];
function readerUnits(source: string, text: string, assigned: string[]) {
  const [top, area, member] = source.split("/");
  const suffix = extname(source),
    name = basename(source, suffix);
  if (suffix === ".py" || suffix === ".sh") {
    if (suffix === ".py" && name.startsWith("test_")) return ["python:" + name];
    if (source === "scripts/lean/check_lean_emitter_rules.py") return ["emitter_rules"];
    if (source === "scripts/lean/check_lean_search.py") return ["certificate"];
    const callers = assigned.filter(
      (unit) => unit.startsWith("python:") || Object.hasOwn(PREFIXES, unit) || unit === "emitter_rules",
    );
    if (top === "scripts" && name.startsWith("check_")) callers.push("standalone");
    return callers;
  }
  if (suffix !== ".rs") return [];
  const isTest =
    name.includes("test") ||
    /\/(tests|tool_[^/]+)\b/.test(source) ||
    /#\[(?:test|cfg\([^\]\n]*\btest\b[^\]\n]*\))\]/.test(text);
  if (source.startsWith("experiments/emitter/") && isTest) return ["emitter"];
  if (source.startsWith("tests/it/")) {
    for (const [pattern, unit] of Object.entries(NAMED_READERS)) if (glob(pattern).test(source)) return [unit];
    const unit = basename(member, ".rs");
    return [Object.hasOwn(PREFIXES, unit) ? unit : "shared"];
  }
  if (top === "tests") return [area === "generated" ? "generated" : "shared"];
  if (top === "src" && isTest)
    return [Object.keys(PREFIXES).find((key) => PREFIXES[key].includes(basename(area, ".rs"))) ?? "shared"];
  return [];
}

function pythonNodes(texts: Map<string, string>) {
  const sources = [];
  let line = 1;
  for (const [source, text] of texts) {
    if (!source.endsWith(".py")) continue;
    sources.push({ source, line, text });
    line += text.split("\n").length;
  }
  const nodes = new Map<string, Node[]>(sources.map(({ source }) => [source, []]));
  if (!sources.length) return nodes;
  const { exitCode, stdout, stderr } = Bun.spawnSync(["python3", "-B", "-m", "ast", "-a", "-i", "1"], {
    stdin: Buffer.from(sources.map(({ text }) => text).join("\n")),
  });
  if (exitCode) throw Error(stderr.toString());
  let index = 0;
  for (const block of stdout
    .toString()
    .split(/^ {2}(?=[A-Z]\w+\()/m)
    .slice(1)) {
    const start = Number(block.match(/^ {3}lineno=(\d+)/m)?.[1]);
    const end = Number(block.match(/^ {3}end_lineno=(\d+)/m)?.[1]);
    if (!start || !end) throw Error("Missing Python statement location");
    while (sources[index + 1]?.line <= start) index++;
    const { source, line } = sources[index];
    const names = [],
      imports: Node["imports"] = [];
    const definition = /^(?:AsyncFunctionDef|FunctionDef|ClassDef)\(/.test(block);
    if (definition) {
      const declared = block.match(/^ {3}name='([^']+)'/m)?.[1];
      if (!declared) throw Error("Missing definition name");
      names.push(declared);
    }
    if (/^(?:Ann)?Assign\(/.test(block)) {
      for (const match of block.matchAll(/^ {3,4}(?:target=)?Name\(\s+id='(\w+)',\s+ctx=Store/gm)) names.push(match[1]);
    }
    for (const m of ("  " + block).matchAll(/^( *)(?:\w+=)?(Import(?:From)?)\(\n([\s\S]*?)^\1 lineno=(\d+)/gm)) {
      const base = m[3].match(/module='(scripts(?:\.\w+)*)'/)?.[1]?.replaceAll(".", "/");
      if (m[2] === "ImportFrom" && !base) continue;
      for (const [, name, alias] of m[3].matchAll(/alias\(\s+name='([^']+)',(?:\s+asname='([^']+)',)?/g)) {
        if (!base && !name.startsWith("scripts.")) continue;
        const direct = base && nodes.has(base + ".py");
        const file = direct ? base : base ? base + "/" + name : name.replaceAll(".", "/");
        imports.push([file + ".py", direct ? name : "*", Number(m[4]) - line + 1]);
        if (m.index === 0) names.push(alias || (base ? name : "scripts"));
      }
    }
    const reads = Array.from(block.matchAll(/\bName\(\s+id='(\w+)',\s+ctx=Load/g), (match) => match[1]);
    const eager =
      !definition &&
      (/^(Expr|With|Try|Import|ImportFrom)\(/.test(block) ||
        /(?:id|attr)='(open|read_text|read_bytes|read|glob|rglob|iterdir|is_file)'/.test(block));
    nodes.get(source)?.push({ start: start - line + 1, end: end - line + 1, names, imports, reads, eager });
  }
  if (![...nodes.values()].some((rows) => rows.length)) throw Error("Python parser found no test statements");
  return nodes;
}

function pythonReferences(texts: Map<string, string>, readers: Readers) {
  const nodes = pythonNodes(texts),
    references: Lists = new Map(),
    selected = new Map<string, Set<number>>();
  const pending: [string, string, string][] = [];
  for (const [source, rows] of nodes) {
    for (const row of rows)
      for (const [file, , line] of row.imports) {
        const key = source + ":" + line;
        if (!references.has(key)) references.set(key, []);
        references.get(key)?.push(file);
      }
    for (const unit of readers.get(source) ?? [])
      if (unit.startsWith("python:")) pending.push([source, unit, basename(source).startsWith("test_") ? "*" : ""]);
  }
  const visited = new Set();
  for (const [source, unit, symbol] of pending) {
    const key = source + ":" + unit,
      id = key + ":" + symbol;
    if (visited.has(id) || !nodes.has(source)) continue;
    visited.add(id);
    readers.get(source)?.add(unit);
    if (!selected.has(key)) selected.set(key, new Set());
    for (const row of nodes.get(source) ?? []) {
      if (symbol !== "*" && !(symbol ? row.names.includes(symbol) : row.eager)) continue;
      for (let i = row.start; i <= row.end; i++) selected.get(key)?.add(i);
      for (const [file, name] of row.imports) {
        pending.push([file, unit, ""]);
        if (!row.eager || symbol) pending.push([file, unit, name]);
      }
      for (const name of row.reads) pending.push([source, unit, name]);
    }
  }
  return { selected, references };
}

function pathIndex(paths: string[], units: Lists) {
  const index: Lists = new Map(),
    suffixes: Lists = new Map();
  function add(map: Lists, key: string, path: string) {
    if (!map.has(key)) map.set(key, []);
    map.get(key)?.push(path);
  }
  for (const file of paths) {
    for (let p = dirname(file); p !== "."; p = dirname(p)) add(index, p, file);
    const parts = file.split("/");
    if (parts.length > 2) add(suffixes, parts.slice(-2).join("/"), file);
  }
  return (token: string, source: string): [] | [string, string[]] => {
    token = token.replace(/\/+$/, "");
    if (!token || [".", ".."].includes(token) || token.startsWith("/")) return [];
    const roots = [""];
    if (token.includes("/") || extname(token)) roots.push(dirname(source), READER_ROOTS[source] ?? "");
    for (const root of roots) {
      const name = normalize(join(root, token));
      if (units.has(name)) return [name, [name]];
      if (index.has(name)) return [name, index.get(name) ?? []];
    }
    return !token.startsWith(".") && suffixes.has(token) ? [token, suffixes.get(token) ?? []] : [];
  };
}

export function* readerGaps(paths: string[], rules: Rules, root = ROOT): Generator<Gap> {
  const units = new Map(paths.map((file) => [file, pathUnits(file, rules) ?? []]));
  const find = pathIndex(paths, units);
  const texts = new Map<string, string>(),
    readers: Readers = new Map();
  for (const [source, assigned] of units) {
    if (!/^(tests|scripts|src|experiments)\//.test(source) && !assigned.some((unit) => unit.startsWith("python:")))
      continue;
    if (!/\.(rs|py|sh)$/.test(source) || !statSync(join(root, source), { throwIfNoEntry: false })?.isFile()) continue;
    const text = readFileSync(join(root, source), "utf8");
    texts.set(source, text);
    readers.set(source, new Set(readerUnits(source, text, assigned)));
  }
  const { selected, references } = pythonReferences(texts, readers);
  for (const [source, text] of texts) {
    const sourceUnits = readers.get(source);
    if (!sourceUnits?.size) continue;
    for (const [i, line] of text.split("\n").entries()) {
      const tokens = Array.from(line.matchAll(/(["'])(\/?[.\w-]+(?:\/[.\w -]+)*\/?)\1/g), (m) => m[2]);
      tokens.push(...(references.get(source + ":" + (i + 1)) ?? []));
      for (const token of new Set(tokens)) {
        const [reference, targets] = find(token, source);
        if (!targets || !reference) continue;
        const key = source + "::" + reference;
        const scope = READER_SCOPES[key]?.map(glob);
        for (const unit of [...(SHARED_RUST_READERS[key] ?? sourceUnits)].sort()) {
          if (source.endsWith(".py") && unit.startsWith("python:") && !selected.get(source + ":" + unit)?.has(i + 1))
            continue;
          const missing: Record<"none" | "unit", string[]> = { none: [], unit: [] };
          for (const path of targets) {
            if (scope && !scope.some((pattern) => pattern.test(path))) continue;
            const chosen = units.get(path) ?? [];
            if (chosen.length === 1 && chosen[0] === "none") missing.none.push(path);
            else if (
              unit !== "standalone" &&
              !chosen.some((v) => v === unit || v.startsWith(unit + ":")) &&
              !(chosen.includes("all") && (Object.hasOwn(PREFIXES, unit) || unit === "shared"))
            )
              missing.unit.push(path);
          }
          for (const [kind, affected] of Object.entries(missing))
            if (affected.length) yield [kind, source, i + 1, unit, reference, affected.sort()];
        }
      }
    }
  }
}
