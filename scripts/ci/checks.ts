import { spawnSync } from "node:child_process";
import { accessSync, constants, statSync } from "node:fs";
import { resolve } from "node:path";
import type { Environment } from "./runners.ts";

type Check = { cmd: string[]; cwd?: string; binary?: string; fuzzBinary?: string };
const wasm = { cmd: ["rustup", "target", "add", "wasm32-unknown-unknown"] };

export function checks(task: string, env: Environment): Check[] {
  if (task === "ui-tlc") {
    // The served refinement fixture silently skips its TLC case when Java is missing.
    const { TALIA_JAVA, TALIA_TLC_JAR } = env;
    if (!TALIA_JAVA || !Bun.which(TALIA_JAVA)) throw Error("Workbench fixtures require executable TALIA_JAVA");
    if (!TALIA_TLC_JAR || !statSync(TALIA_TLC_JAR, { throwIfNoEntry: false })?.isFile())
      throw Error("Workbench fixtures require the pinned TALIA_TLC_JAR");
    accessSync(TALIA_TLC_JAR, constants.R_OK);
    return [{ cmd: [TALIA_JAVA, "-version"] }];
  }
  if (task === "records") {
    if (!env.TALIA_BIN) throw Error("Missing TALIA_BIN");
    if (env.CHECK_SITE === "true") return [wasm, { cmd: ["just", "site-check"] }];
    if (env.CHECK_SITE !== "false") throw Error("Invalid CHECK_SITE");
    const binary = resolve(env.TALIA_BIN);
    return [
      ["bun", "install", "--frozen-lockfile"],
      ["bun", "run", "talia:verify"],
      ["bun", "run", "check-doc-reports"],
    ].map((cmd) => ({ cmd, cwd: "site", binary }));
  }
  if (task !== "preview" && task !== "remaining") throw Error("Expected preview, remaining or records");
  const { BASE, LANE } = env;
  if (BASE === undefined || (BASE && !/^[a-f0-9]{40}$/.test(BASE))) throw Error("Invalid BASE");
  const selector = ["bun", "scripts/testing/select_tests.ts"];
  const changed = [...selector, "--changed", BASE + "..HEAD", "--ci"];
  if (task === "preview") return [{ cmd: BASE ? changed : [...selector, "--unit", "all"] }];
  if (LANE !== "local" && LANE !== "extras") throw Error("Invalid LANE");
  if (!env.TALIA_BIN) throw Error("Missing TALIA_BIN");
  const binary = resolve(env.TALIA_BIN);
  const fuzzBinary = env.TALIA_FUZZ_BIN ? resolve(env.TALIA_FUZZ_BIN) : binary;
  const needWasm = !BASE || env.CHECK_WASM !== "false";
  return [
    ...(needWasm ? [wasm] : []),
    {
      cmd: BASE ? [...changed, "--lane", LANE, "--run"] : ["just", "test-unit", "all"],
      binary,
      fuzzBinary,
    },
  ];
}

async function fixtureChecks(base: string | undefined): Promise<Check[]> {
  if (!base || !/^[a-f0-9]{40}$/.test(base)) throw Error("Invalid fixture BASE");
  const { changedPaths, readRules, select, testCommands } = await import("../testing/select_tests.ts");
  const { isStaticUnit } = await import("./plan.ts");
  const rules = readRules();
  const paths = changedPaths(base + "..HEAD");
  const units = select(paths, rules);
  if (!units.every((unit) => isStaticUnit(unit, paths, rules))) throw Error("Unsupported standalone fixture");
  const python = units.filter((unit) => unit.startsWith("python:"));
  return testCommands(python, { ci: true }).map(([, cmd]) => ({ cmd }));
}

if (import.meta.main) {
  const task = process.argv[2];
  const actions = task === "fixtures" ? await fixtureChecks(process.env.BASE) : checks(task, process.env);
  for (const {
    cmd: [command, ...args],
    cwd,
    binary,
    fuzzBinary,
  } of actions) {
    if (task === "fixtures") console.log("Running", ...args.slice(-1));
    const child = spawnSync(command, args, {
      stdio: "inherit",
      cwd,
      env:
        binary || fuzzBinary
          ? {
              ...process.env,
              ...(binary ? { TALIA_BIN: binary } : {}),
              ...(fuzzBinary ? { TALIA_FUZZ_BIN: fuzzBinary } : {}),
            }
          : process.env,
    });
    if (child.error) throw child.error;
    if (child.status !== 0) process.exit(child.status ?? 1);
  }
}
