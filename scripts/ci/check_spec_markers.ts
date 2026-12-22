#!/usr/bin/env bun
import { existsSync, readFileSync } from "node:fs";
import { basename, dirname, join } from "node:path";

type MarkerMap = {
  path: string;
  model: string;
  actions: Record<string, unknown>;
  hidden?: Record<string, string>;
};

const root = join(import.meta.dir, "../..");
const read = (path: string) => readFileSync(join(root, path), "utf8").replaceAll("\r\n", "\n");
const paths = (pattern: string) => [...new Bun.Glob(pattern).scanSync({ cwd: root, dot: true })].sort();

function balancedEnd(text: string, start: number, open: string, close: string, rust = false) {
  const first = text.indexOf(open, start);
  if (first === -1) throw new Error(`missing ${open}`);
  let depth = 0;
  for (let i = first; i < text.length; i++) {
    if (rust && text[i] === '"') {
      for (i++; i < text.length && text[i] !== '"'; i++) {
        if (text[i] === "\\") i++;
      }
    } else if (rust && text[i] === "'") {
      const char = /^'(\\.|[^\\'])'/.exec(text.slice(i));
      if (char) i += char[0].length - 1;
    } else if (text[i] === open) {
      depth++;
    } else if (text[i] === close && --depth === 0) {
      return i + 1;
    }
  }
  throw new Error(`missing ${close}`);
}

export function findFunction(source: string, name: string) {
  source = source.replace(/\/\/[^\n]*/g, "");
  const parts = name.split("::");
  const fn = new RegExp(`\\bfn ${RegExp.escape(parts.pop() ?? "")}\\b`);
  if (!parts.length) {
    const start = source.search(fn);
    return start < 0 ? null : source.slice(start, balancedEnd(source, start, "{", "}", true));
  }
  const impl = new RegExp(`^\\s*impl\\b[^{;]*\\b${RegExp.escape(parts.join("::"))}\\b[^{;]*\\{`, "gm");
  for (const match of source.matchAll(impl)) {
    const end = balancedEnd(source, match.index, "{", "}", true);
    const start = source.slice(match.index, end).search(fn);
    if (start >= 0) {
      const offset = match.index + start;
      return source.slice(offset, balancedEnd(source, offset, "{", "}", true));
    }
  }
  return null;
}

export function normalized(body: string) {
  body = body.replaceAll("crate::spec_trace::spec_edge_threshold!()", "8192");
  const ordinary = '#[cfg(not(feature = "spec-trace"))]';
  const traced = '#[cfg(feature = "spec-trace")]';
  while (body.includes(ordinary)) {
    const start = body.indexOf(ordinary);
    const brace = body.indexOf("{", start);
    const end = balancedEnd(body, start, "{", "}");
    body = body.slice(0, start) + body.slice(brace + 1, end - 1) + body.slice(end);
  }
  while (body.includes(traced)) {
    const start = body.indexOf(traced);
    const brace = body.indexOf("{", start);
    const semi = body.indexOf(";", start);
    const end = semi < 0 || (brace >= 0 && brace < semi) ? balancedEnd(body, start, "{", "}") : semi + 1;
    body = body.slice(0, start) + body.slice(end);
  }
  let result = "";
  let offset = 0;
  for (const macro of body.matchAll(/(?:crate::spec_trace::)?spec_\w+!\(/g)) {
    if (macro.index < offset) continue;
    result += body.slice(offset, macro.index);
    offset = balancedEnd(body, macro.index, "(", ")");
    if (body[offset] === ";") offset++;
  }
  return (result + body.slice(offset))
    .replace(/\s+/g, "")
    .replace(/=>\{(return[^{};]*);\}/g, "=>$1,")
    .replaceAll("else{}", "");
}

export function bodyHash(body: string) {
  return `sha256:${new Bun.CryptoHasher("sha256").update(normalized(body)).digest("hex")}`;
}

function presentBody(path: string, name: string) {
  return existsSync(join(root, path)) ? findFunction(read(path), name) : null;
}

function checkFunctions(dir: string, findings: string[]) {
  const notes = join(dir, "NOTES.md");
  const table = [...read(notes).matchAll(/^- `(src\/[\w/.-]+\.rs)` `([\w:]+)`(.*)$/gm)];
  if (!table.length) findings.push(`${join(root, notes)}: no Modeled Rust functions list`);
  for (const [, path, name, rest] of table) {
    const record = /^ (sha256:[0-9a-f]{64})(?: reviewed: .+)?\s*$/.exec(rest);
    if (!record) {
      findings.push(`${path} ${name}: no recorded sha256 of the reviewed body (${basename(dir)})`);
      continue;
    }
    const body = presentBody(path, name);
    if (body === null) {
      findings.push(`${path} ${name}: function not found now (${basename(dir)})`);
    } else if (bodyHash(body) !== record[1]) {
      findings.push(`DRIFT ${path} ${name}: changed after its review (${basename(dir)})`);
    }
  }
  console.log(`${basename(dir)}/NOTES.md: ${table.length} functions compared`);
}

function modelActions(model: string) {
  const actions = new Set<string>();
  const groups = new Set<string>();
  for (const [, name, body] of model.matchAll(/^(?:env )?action (\w+)(?:\(\w+(?:, *\w+)*\))? \{(.*?)^\}/gms)) {
    actions.add(name);
    const lines = body
      .split("\n")
      .map((line) => line.trim())
      .filter(Boolean);
    if (lines[0] === "choose {" && lines.slice(1).every((line) => /^(?:\w+(?:\(\w+\))?|\})$/.test(line))) {
      groups.add(name);
    }
  }
  for (const [, name] of model.matchAll(/^(?:env )?action (\w+)(?:\([^)]*\))? \{.*\}$/gm)) actions.add(name);
  return { actions, groups };
}

function checkModel(modelPath: string, maps: MarkerMap[], markers: Map<string, string>, findings: string[]) {
  const { actions, groups } = modelActions(read(modelPath));
  const mapped = new Set(maps.flatMap((map) => Object.keys(map.actions)));
  const hidden = new Map(maps.flatMap((map) => Object.entries(map.hidden ?? {})));
  const names = maps.map((map) => basename(map.path)).join(", ");
  for (const name of [...actions].sort()) {
    if (groups.has(name)) continue;
    if (mapped.has(name) && !markers.has(name)) findings.push(`${names}: action ${name} has no marker`);
    if (!mapped.has(name) && markers.has(name)) findings.push(`${names}: hidden action ${name} has a marker`);
    for (const map of maps) {
      if (!Object.hasOwn(map.actions, name) && !map.hidden?.[name]?.trim()) {
        findings.push(`${basename(map.path)}: action ${name} has no entry and no reason`);
      }
    }
  }
  for (const name of [...new Set([...mapped, ...hidden.keys()])].sort()) {
    if (!actions.has(name)) findings.push(`${names}: map names ${name}, which the model does not have`);
  }
  const hiddenCount = [...hidden.keys()].filter((name) => !mapped.has(name)).length;
  console.log(
    `${modelPath}: ${actions.size} actions, ${groups.size} groups, ${mapped.size} mapped, ${hiddenCount} hidden`,
  );
  checkFunctions(dirname(dirname(maps[0].path)), findings);
  return actions;
}

function check() {
  const markers = new Map<string, string>();
  for (const path of paths("src/**/*.rs")) {
    if (basename(path) === "spec_trace.rs") continue;
    for (const [, name] of read(path).matchAll(/spec_(?:expand_)?step!\(\s*"(\w+)"/g)) {
      if (!markers.has(name)) markers.set(name, path);
    }
  }
  const findings: string[] = [];
  const covered = new Set<string>();
  const maps: MarkerMap[] = paths("tests/self/*/trace/*_map.json").map((path) => ({ ...JSON.parse(read(path)), path }));
  if (!maps.length) findings.push("no model has a marker map");
  for (const [model, rules] of Map.groupBy(maps, (map) => map.model)) {
    for (const action of checkModel(model, rules, markers, findings)) covered.add(action);
  }
  for (const name of [...markers.keys()].sort()) {
    if (!covered.has(name)) findings.push(`marker ${name} in ${markers.get(name)} names no action of a covered model`);
  }
  for (const finding of findings) console.log(finding);
  console.log(`markers: ${markers.size} names; findings: ${findings.length}`);
  return findings.length ? 1 : 0;
}

function main(args: string[]) {
  if (args[0] !== "--print-hash") return check();
  if (args.length !== 3) {
    console.error("usage: check_spec_markers.ts [--print-hash src/path.rs Type::name]");
    return 2;
  }
  const [, path, name] = args;
  const body = presentBody(path, name);
  if (!body) {
    console.error(`${path} ${name}: function not found`);
    return 1;
  }
  console.log(`- \`${path}\` \`${name}\` ${bodyHash(body)}`);
  return 0;
}

if (import.meta.main) process.exitCode = main(Bun.argv.slice(2));
