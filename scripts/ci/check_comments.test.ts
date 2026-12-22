import { describe, expect, test } from "bun:test";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { count, sourceFiles } from "./check_comments.ts";

describe("comment line counts", () => {
  test("Rust nested blocks, literals, lifetimes, doc comments and safety exceptions", () => {
    const text = [
      "/// Usage",
      "//// divider",
      "fn f<'a>(s: &'a str) {",
      '  let s = br##"// " /* ignored */"##;',
      '  let t = cr#"// ignored"#;',
      '  let s = "escaped \\" // ignored";',
      "  let quote = '\\'';",
      "  /* outer",
      "     /* nested */",
      "  */ // same line",
      "  // SAFETY: justified",
      "  // continuation",
      "",
      "  // counted",
      "  /// # Safety",
      "  /// requirements",
      "}",
    ].join("\r\n");
    expect(count("src/check.rs", text)).toBe(6);
    expect(count("src/cli/tool.rs", text)).toBe(5);
    expect(count("src/check.rs", "//! ## Safety\n//! a\n\n//! b")).toBe(1);
    expect(count("src/check.rs", "/* SAFETY: a\nb */")).toBe(0);
  });

  test("Lean uses nested /- blocks and ignores strings and character literals", () => {
    expect(count("proofs/Main.lean", 'def a := "--"\n/- a\n/- b -/\n-/ -- c\n-- d')).toBe(4);
    expect(count("proofs/Main.lean", "def char := '-'")).toBe(0);
  });

  test("Python distinguishes comments, strings, encoding headers and malformed sources", () => {
    expect(count("scripts/a.py", '#!python\n# coding: utf-8\n"""\n# string\n"""\nx = "#" # actual\n# second')).toBe(2);
    expect(count("scripts/b.py", "# first\n'''incomplete\n# fallback")).toBe(2);
  });
});

type Cli = (...args: string[]) => { exitCode: number; stdout: Buffer };

function withFixture(run: (dir: string, cli: Cli) => void) {
  const dir = mkdtempSync(join(tmpdir(), "talia-comments-"));
  try {
    const script = join(dir, "scripts/ci/check_comments.ts");
    mkdirSync(join(dir, "scripts/ci"), { recursive: true });
    mkdirSync(join(dir, "src"));
    copyFileSync(join(import.meta.dir, "./check_comments.ts"), script);
    const cli = (...args: string[]) => Bun.spawnSync([process.execPath, script, ...args], { cwd: dir });
    run(dir, cli);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("source fallback ignores generated files and out-of-scope folders", () => {
  withFixture((dir) => {
    for (const path of ["src/target", "proofs/.lake", "tests/it", "tests/support", "tools", "scripts/node_modules"]) {
      mkdirSync(join(dir, path), { recursive: true });
    }
    for (const path of [
      "build.rs",
      "src/target/lib.rs",
      "proofs/.lake/Main.lean",
      "tools/check.rs",
      "tests/it/t.rs",
      "tests/support/a.rs",
      "scripts/node_modules/one.py",
      "scripts/two.py",
      "tests/top.rs",
    ]) {
      writeFileSync(join(dir, path), "");
    }
    expect(sourceFiles(dir)).toEqual([
      "build.rs",
      "scripts/two.py",
      "tests/it/t.rs",
      "tests/support/a.rs",
      "tools/check.rs",
    ]);
  });
});

test("the baseline ratchet reduces counts without granting new allowances", () => {
  withFixture((dir, cli) => {
    const baseline = join(dir, "scripts/ci/comment-baseline.json");
    writeFileSync(baseline, JSON.stringify({ "src/a.rs": 3, "src/b.rs": 1, "removed.rs": 8 }));
    writeFileSync(join(dir, "src/a.rs"), "// old");
    writeFileSync(join(dir, "src/b.rs"), "// b\n// new");
    writeFileSync(join(dir, "src/c.rs"), "// new");
    const result = cli("--list", "counts.json", "--update");
    expect(result.exitCode).toBe(1);
    expect(result.stdout.toString()).toContain("2 files are above");
    expect(JSON.parse(readFileSync(baseline, "utf8"))).toEqual({
      "src/a.rs": 1,
      "src/b.rs": 1,
    });
    expect(JSON.parse(readFileSync(join(dir, "counts.json"), "utf8"))).toEqual({
      "src/a.rs": 1,
      "src/b.rs": 2,
      "src/c.rs": 1,
    });
    expect(cli().exitCode).toBe(1);
    writeFileSync(join(dir, "src/b.rs"), "");
    writeFileSync(join(dir, "src/c.rs"), "");
    expect(cli().exitCode).toBe(0);
    expect(cli("--update").exitCode).toBe(0);
    expect(readFileSync(baseline, "utf8")).toBe('{\n"src/a.rs": 1\n}\n');
    expect(cli("--list").exitCode).toBe(2);
    writeFileSync(baseline, "broken");
    expect(cli().exitCode).toBe(2);
  });
});
