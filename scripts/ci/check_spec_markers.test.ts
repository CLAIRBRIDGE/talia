import { afterEach, beforeEach, expect, test } from "bun:test";
import { copyFileSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { bodyHash, findFunction, normalized } from "./check_spec_markers.ts";

const source = `impl Demo {
    fn step(&mut self) {
        crate::spec_trace::spec_step!("go", x = self.x);
        self.x += 1;
    }
}
`;
const model = `state x
action go {
  next { x' = x + 1 }
}
`;
const digest = "sha256:32df1e936752310bf28cbd7a979bf9da9c059a2d412b9dd66f5a37f4c5aad3b4";
const record = `- \`src/demo.rs\` \`Demo::step\` ${digest}`;
const script = "scripts/ci/check_spec_markers.ts";
const modelPath = "tests/self/demo/demo.tal";
const notes = "tests/self/demo/NOTES.md";
const mapPath = "tests/self/demo/trace/demo_map.json";
let dir: string;

function write(path: string, text: string) {
  mkdirSync(dirname(join(dir, path)), { recursive: true });
  writeFileSync(join(dir, path), text);
}

function run(...args: string[]) {
  const result = Bun.spawnSync([process.execPath, join(dir, script), ...args], {
    cwd: tmpdir(),
  });
  return {
    code: result.exitCode,
    out: result.stdout.toString(),
    err: result.stderr.toString(),
  };
}

beforeEach(() => {
  dir = mkdtempSync(join(tmpdir(), "talia-markers-"));
  mkdirSync(join(dir, "scripts/ci"), { recursive: true });
  copyFileSync(join(import.meta.dir, "../..", script), join(dir, script));
  write("src/demo.rs", source);
  write(modelPath, model);
  write(mapPath, JSON.stringify({ model: modelPath, actions: { go: {} } }));
  write(notes, `## Modeled Rust functions\n\n${record}\n`);
});

afterEach(() => rmSync(dir, { recursive: true, force: true }));

test("reviewed function keeps its recorded hash without git", () => {
  const body = findFunction(source, "Demo::step");
  if (body === null) throw new Error("Demo::step missing");
  expect(normalized(body)).toBe("fnstep(&mutself){self.x+=1;}");
  expect(bodyHash(body)).toBe(digest);
  const result = run();
  expect(result.code).toBe(0);
  expect(result.out).toContain("demo/NOTES.md: 1 functions compared");
  expect(result.out).toContain("findings: 0");
  expect(run("--print-hash", "src/demo.rs", "Demo::step")).toEqual({
    code: 0,
    out: `${record}\n`,
    err: "",
  });
});

test("a changed body fails even when a reason was recorded", () => {
  write(notes, `${record} reviewed: covered by the model\n`);
  write("src/demo.rs", source.replace("self.x += 1", "self.x += 2"));
  const result = run();
  expect(result.code).toBe(1);
  expect(result.out).toContain("DRIFT src/demo.rs Demo::step: changed after its review (demo)");
});

test("comments, whitespace and marker arguments do not count", () => {
  write(
    "src/demo.rs",
    source
      .replace("self.x += 1;", "// comment\n self.x  +=  1;  // another\n")
      .replace("x = self.x", "x = self.x, y = nested(2)"),
  );
  expect(run().code).toBe(0);
});

test("normalization keeps the ordinary code and removes trace-only blocks", () => {
  const code = `fn demo() {
    #[cfg(feature = "spec-trace")] { foo(); }
    #[cfg(feature = "spec-trace")] trace();
    #[cfg(not(feature = "spec-trace"))] { return crate::spec_trace::spec_edge_threshold!(); }
  }`;
  const body = findFunction(code, "demo");
  if (body === null) throw new Error("demo missing");
  expect(normalized(body)).toBe("fndemo(){return8192;}");
  expect(findFunction("fn f() { let x = \"}\"; let y = '{'; } fn g() {}", "f")).toBe(
    "fn f() { let x = \"}\"; let y = '{'; }",
  );
});

test("a missing function fails in both modes", () => {
  write("src/demo.rs", source.replace("fn step", "fn walk"));
  const result = run();
  expect(result.code).toBe(1);
  expect(result.out).toContain("src/demo.rs Demo::step: function not found now (demo)");
  expect(run("--print-hash", "src/demo.rs", "Demo::step").code).toBe(1);
  expect(run("--print-hash").code).toBe(2);
});

test("an unreviewed line fails", () => {
  write(notes, "- `src/demo.rs` `Demo::step`\n");
  const result = run();
  expect(result.code).toBe(1);
  expect(result.out).toContain("no recorded sha256 of the reviewed body");
});

test("each mode must explain omitted actions and unknown names fail", () => {
  write("tests/self/demo/trace/alt_map.json", JSON.stringify({ model: modelPath, actions: { bogus: {} } }));
  const result = run();
  expect(result.code).toBe(1);
  expect(result.out).toContain("alt_map.json: action go has no entry and no reason");
  expect(result.out).toContain("map names bogus, which the model does not have");
});

test("groups need no marker but a hidden action must not have one", () => {
  write(modelPath, `${model}action group {\n  choose {\n    go\n  }\n}\n`);
  write(mapPath, JSON.stringify({ model: modelPath, actions: {}, hidden: { go: "no-op" } }));
  const result = run();
  expect(result.code).toBe(1);
  expect(result.out).toContain("hidden action go has a marker");
  expect(result.out).toContain("2 actions, 1 groups");
  expect(result.out).toContain("findings: 1");
});

test("each trace map needs its own reason for an action hidden by all modes", () => {
  write(modelPath, `${model}action quiet { next { x' = x } }\n`);
  const alt = { model: modelPath, actions: { go: {} }, hidden: { quiet: "disabled by the trace scenario" } };
  write("tests/self/demo/trace/alt_map.json", JSON.stringify(alt));
  const result = run();
  expect(result.code).toBe(1);
  expect(result.out).toContain("demo_map.json: action quiet has no entry and no reason");
  write(mapPath, JSON.stringify(alt));
  expect(run().code).toBe(0);
});

for (const mode of ["search", "ordered", "pool"]) {
  test(`${mode} trace supplies the current model parameters and targets each replacement once`, async () => {
    const root = join(import.meta.dir, "../..");
    const folder = mode === "pool" ? "worker_pool" : "parallel_search";
    const rules: { model: string; constants: Record<string, string>; scenario: Record<string, string> } =
      await Bun.file(join(root, "tests/self", folder, "trace", `${mode}_map.json`)).json();
    const text = (await Bun.file(join(root, rules.model)).text()).replaceAll("\r\n", "\n");
    const parameters = [...text.matchAll(/^param (\w+):/gm)].map((match) => match[1]);
    expect(Object.keys(rules.scenario).sort()).toEqual(parameters.sort());
    for (const pattern of Object.keys(rules.constants)) {
      expect(text.match(new RegExp(`^${pattern}$`, "gm")) ?? [], pattern).toHaveLength(1);
    }
    if (mode === "pool") {
      expect(rules.scenario.early_joins).toBe("0");
    } else {
      expect(rules.scenario).toMatchObject({
        ordered: mode === "ordered" ? "True" : "False",
        may_stop: "False",
        discovery: "False",
        disk: "False",
        midlevel: "False",
        permit_reserve: "0",
      });
      const replacements = Object.values(rules.constants);
      expect(replacements).toContain("const graph = {graph}");
      expect(replacements).toContain("const initial = {initial}");
      if (mode === "ordered") {
        expect(replacements).toContain("  claim = {initial_id}");
        expect(replacements).toContain("const depth_of = {depth}\nfn depth(s) {{ depth_of[s] }}");
      }
    }
  });
}
