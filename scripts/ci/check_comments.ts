#!/usr/bin/env bun
import { existsSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { parseArgs } from "node:util";

const root = join(import.meta.dir, "../..");
const ignored = new Set(["target", ".lake", ".git", "node_modules"]);

function* walk(dir: string, prefix = ""): Generator<string> {
  for (const entry of readdirSync(join(dir, prefix), { withFileTypes: true })) {
    const file = prefix + entry.name;
    if (!entry.isDirectory()) yield file;
    else if (!ignored.has(entry.name)) yield* walk(dir, `${file}/`);
  }
}

export function sourceFiles(dir: string) {
  const git = Bun.which("git") ? Bun.spawnSync(["git", "-C", dir, "ls-files", "-z"]) : null;
  const files = git?.success ? git.stdout.toString().split("\0") : [...walk(dir)];
  return files
    .filter(
      (path) =>
        path === "build.rs" ||
        /^(src|tests\/it|tests\/support|tools)\/.*\.rs$/.test(path) ||
        /^scripts\/.*\.py$/.test(path) ||
        (/^proofs\/.*\.lean$/.test(path) && !path.includes("/.lake/")),
    )
    .sort();
}

function* comments(text: string, rust: boolean): Generator<[number, number, string]> {
  const single = rust ? "//" : "--";
  const open = rust ? "/*" : "/-";
  const close = rust ? "*/" : "-/";
  const ident = (c: string | undefined) => c !== undefined && /[A-Za-z0-9_]/.test(c);
  let i = 0,
    line = 1;
  while (i < text.length) {
    const start = i,
      first = line;
    if (text.startsWith(single, i)) {
      i = text.indexOf("\n", i);
      if (i < 0) i = text.length;
      yield [first, line, text.slice(start, i)];
    } else if (text.startsWith(open, i)) {
      i += 2;
      let depth = 1;
      while (i < text.length && depth) {
        if (text.startsWith(open, i)) {
          depth++;
          i += 2;
        } else if (text.startsWith(close, i)) {
          depth--;
          i += 2;
        } else if (text[i++] === "\n") line++;
      }
      yield [first, line, text.slice(start, i)];
    } else if (text[i] === '"') {
      i++;
      while (i < text.length && text[i] !== '"') {
        if (text[i] === "\\") i++;
        if (text[i++] === "\n") line++;
      }
      i++;
    } else if (
      rust &&
      text[i] === "r" &&
      (!ident(text[i - 1]) || ((text[i - 1] === "b" || text[i - 1] === "c") && !ident(text[i - 2])))
    ) {
      i++;
      while (text[i] === "#") i++;
      if (text[i] !== '"') continue;
      const end = `"${text.slice(start + 1, i)}`;
      i++;
      while (i < text.length && !text.startsWith(end, i)) {
        if (text[i++] === "\n") line++;
      }
      i += end.length;
    } else if (text[i] === "'" && text[i + 1] === "\\") {
      i = text.indexOf("'", i + 3);
      if (i < 0) return;
      i++;
    } else if (text[i] === "'" && text[i + 2] === "'") i += 3;
    else if (text[i++] === "\n") line++;
  }
}

function pythonCount(text: string) {
  const result = Bun.spawnSync(["python3", "-I", "-m", "tokenize"], {
    stdin: Buffer.from(text),
  });
  const lines = new Set<number>();
  for (const match of result.stdout.toString().matchAll(/^(\d+),\d+-\d+,\d+:\s+COMMENT\s+['"](.*)$/gm)) {
    const row = Number(match[1]);
    if (row <= 2 && (match[2].startsWith("#!") || match[2].includes("coding"))) continue;
    lines.add(row);
  }
  if (!result.success) {
    const error = result.stderr.toString();
    if (!/^<stdin>:(?:\d+:)*\s*error:/m.test(error)) throw new Error(error || "Python tokenizer failed");
    text.split("\n").forEach((line, index) => {
      if (line.trimStart().startsWith("#") && !(index === 0 && line.startsWith("#!"))) lines.add(index + 1);
    });
  }
  return lines.size;
}

export function count(path: string, text: string) {
  text = text.replace(/\r\n?/g, "\n");
  if (path.endsWith(".py")) return pythonCount(text);
  const rust = path.endsWith(".rs");
  const lines = new Set<number>();
  let previous = -1,
    safetyDoc = false,
    safetyRun = false;
  for (const [first, last, body] of comments(text, rust)) {
    if (rust) {
      if (first !== previous + 1) safetyDoc = safetyRun = false;
      previous = last;
      const doc = body.startsWith("///") && !body.startsWith("////");
      const inner = body.startsWith("//!");
      if (doc && path.startsWith("src/cli/")) continue;
      if ((doc || inner) && /^\/\/[!/]\s*#+\s*Safety\b/.test(body)) safetyDoc = true;
      if (safetyDoc && (doc || inner)) continue;
      if (/^\/[/*]\s*SAFETY\b/.test(body)) {
        safetyRun = true;
        continue;
      }
      if (safetyRun && body.startsWith("//") && !doc && !inner) continue;
    }
    for (let row = first; row <= last; row++) lines.add(row);
  }
  return lines.size;
}

type Count = [path: string, lines: number];

function format(entries: Count[]) {
  return JSON.stringify(Object.fromEntries(entries.filter(([, n]) => n)), null, 1).replace(/^ /gm, "");
}

const total = (entries: Count[]) => entries.reduce((sum, [, n]) => sum + n, 0);

export function check(dir: string, options: { list?: string; update?: boolean }) {
  const baselinePath = join(dir, "scripts/ci/comment-baseline.json");
  const baseline: Record<string, number> = existsSync(baselinePath)
    ? JSON.parse(readFileSync(baselinePath, "utf8"))
    : {};
  if (
    !baseline ||
    typeof baseline !== "object" ||
    Array.isArray(baseline) ||
    Object.values(baseline).some((n) => !Number.isSafeInteger(n) || n < 0)
  )
    throw new Error("Invalid comment baseline");
  const counts = sourceFiles(dir).map<Count>((path) => [path, count(path, readFileSync(join(dir, path), "utf8"))]);
  if (options.list) writeFileSync(options.list, format(counts));
  const old = Object.entries(baseline);
  const over = counts.filter(([path, n]) => n > (baseline[path] ?? 0));
  if (options.update) {
    const next = counts
      .map<Count>(([path, n]) => [path, Math.min(n, baseline[path] ?? (old.length ? 0 : n))])
      .filter(([, n]) => n);
    writeFileSync(baselinePath, `${format(next)}\n`);
    console.log(
      `baseline written: ${total(next)} comment lines in ${next.length} files (was ${total(old)} in ${old.length})`,
    );
    if (old.length && over.length) {
      console.log(
        `${over.length} files are above the old baseline; --update does not raise a number. Delete the new comments.`,
      );
      return 1;
    }
    return 0;
  }
  const byKind: Record<string, number> = {};
  for (const [path, n] of counts) {
    const kind = path.slice(path.lastIndexOf(".") + 1);
    byKind[kind] = (byKind[kind] ?? 0) + n;
  }
  const labels = Object.keys(byKind)
    .sort()
    .map((kind) => `${kind} ${byKind[kind]}`);
  console.log(
    `comment lines: ${total(counts)} now, ${total(old)} allowed by the baseline; by type: ${labels.join(", ")}`,
  );
  for (const [path, n] of over) {
    console.log(
      `FAIL ${path}: ${n} comment lines, the baseline is ${baseline[path] ?? 0}. Delete the comment. A decision goes to the design records.`,
    );
  }
  if (over.length) {
    console.log(`${over.length} files have new comments.`);
    return 1;
  }
  const lower = counts.filter(([path, n]) => n < baseline[path]).length;
  if (lower)
    console.log(`${lower} files are below their baseline. Run scripts/ci/check_comments.ts --update to lower it.`);
  return 0;
}

if (import.meta.main) {
  try {
    const { values } = parseArgs({
      options: {
        help: { type: "boolean", short: "h" },
        list: { type: "string" },
        update: { type: "boolean" },
      },
    });
    if (values.help) {
      console.log(
        "check_comments.ts [--update] [--list FILE]\nCompare Rust, Lean and Python comment counts with scripts/ci/comment-baseline.json.\n--list writes nonzero counts. --update lowers existing limits without raising them.",
      );
    } else process.exitCode = check(root, values);
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 2;
  }
}
