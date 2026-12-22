import { existsSync, realpathSync, writeFileSync } from "node:fs";
import { dirname, isAbsolute, join, relative, resolve } from "node:path";
import { isDeepStrictEqual, parseArgs } from "node:util";
import { type Jobs, verifyGate } from "../ci/result.ts";
import { COMMANDS, checkReport, checkSupplement, PLATFORMS, type Platform, report, source } from "./provenance.ts";

export function platformOf(
  value: string | undefined,
  native = `${process.platform === "darwin" ? "macos" : process.platform}-${process.arch}`,
): Platform {
  const platform = PLATFORMS.find((name) => name === value);
  if (!platform || platform !== native) throw Error(`Expected native ${value} runner, got ${native}`);
  return platform;
}

// Avoid reusing an earlier result or adding generated evidence to the source being signed.
function newOutput(repo: string, path: string) {
  const out = resolve(path);
  if (existsSync(out)) throw Error(`Output already exists: ${out}`);
  let parent = dirname(out);
  while (!existsSync(parent)) parent = dirname(parent);
  const rel = relative(realpathSync(repo), join(realpathSync(parent), relative(parent, out)));
  if (
    rel !== ".." &&
    !rel.startsWith("../") &&
    !isAbsolute(rel) &&
    !Bun.spawnSync(["git", "-C", repo, "check-ignore", "--quiet", "--", rel]).success
  )
    throw Error("Write qualification output outside the repository or in an ignored directory");
  return out;
}

function execute(repo: string, command: string[], env: NodeJS.ProcessEnv) {
  console.log("+", ...command);
  const result = Bun.spawnSync(command, { cwd: repo, env, stdout: "inherit", stderr: "inherit" });
  if (!result.success) throw Error(`Qualification failed: ${command.join(" ")}`);
}

export function local(repo: string, directory: string, run: typeof execute, env = process.env) {
  const platform = "linux-x64";
  for (const name of ["RUNNERS", "BUILD", "OUT"]) if (!env[name]) throw Error(`Set ${name} for the storage tests`);
  const out = newOutput(repo, directory);
  const before = source(repo);
  for (const step of COMMANDS.release) {
    const command = step.split(" ").map((token) => (token === "OUT" ? out : token));
    const variables = { ...env, TALIA_REQUIRE_TOOLS: "1" };
    if (step === "just test-default") {
      run(repo, command, { ...variables, CARGO_NET_OFFLINE: "true", RUST_MIN_STACK: env.RUST_MIN_STACK ?? "16777216" });
    } else {
      run(repo, command, variables);
    }
    if (!isDeepStrictEqual(source(repo), before)) throw Error("Qualification source changed during " + step);
  }
  const profileSha256 = checkSupplement(join(out, "profile.json"), platform);
  save(join(out, "linux-x64.json"), report(platform, before, { profileSha256 }));
}

type Source = ReturnType<typeof source>;
export function hosted(platform: Platform, revision: Source, evidence: string, jobs: Jobs, env = process.env) {
  if (platform === "linux-x64") throw Error("Use local qualification for linux-x64");
  if (
    env.GITHUB_ACTIONS !== "true" ||
    env.GITHUB_EVENT_NAME !== "workflow_dispatch" ||
    env.GITHUB_SHA !== revision.commit ||
    evidence !==
      `https://github.com/${env.GITHUB_REPOSITORY}/actions/runs/${env.GITHUB_RUN_ID}/attempts/${env.GITHUB_RUN_ATTEMPT}`
  )
    throw Error("Expected the current qualification workflow run and commit");
  verifyGate(jobs, false, "", platform, true, true);
  const release = jobs.gate.outputs;
  const hooks = jobs.hooks.outputs;
  if (release?.qualification !== "true" || hooks?.qualification !== "true" || jobs.conformance?.result !== "success")
    throw Error("A full release, hooks and supplement run is required");
  const result = report(platform, revision, {
    run: evidence,
    releaseArchive: release.suite ?? "",
    hooksArchive: hooks.suite ?? "",
    releaseTests: release.total ?? "",
    hooksTests: hooks.total ?? "",
    supplement: jobs.conformance.outputs?.supplement ?? "",
  });
  checkReport(result, platform, revision.tree);
  return result;
}

function save(file: string, result: ReturnType<typeof report>) {
  writeFileSync(file, JSON.stringify(result, null, 2) + "\n", { flag: "wx" });
  console.log(`Recorded ${result.platform} qualification for tree ${result.tree} in ${file}`);
}

function main([command, ...args]: string[]) {
  const string = { type: "string" } as const;
  const repo = process.cwd();
  if (command === "local") {
    const {
      values: { out },
    } = parseArgs({ args, options: { out: string } });
    if (!out) throw Error("local needs --out DIR");
    platformOf("linux-x64");
    return local(repo, out, execute);
  }
  if (command === "supplement") {
    const {
      values: { platform, profile },
    } = parseArgs({ args, options: { platform: string, profile: string } });
    if (!profile) throw Error("supplement needs --platform NAME --profile FILE");
    return console.log("Supplement SHA-256", checkSupplement(profile, platformOf(platform)));
  }
  if (command === "record") {
    const {
      values: { platform, evidence, results, out },
    } = parseArgs({ args, options: { platform: string, evidence: string, results: string, out: string } });
    if (!out || !evidence || !results)
      throw Error("record needs --platform NAME --evidence URL --results JSON --out FILE");
    return save(newOutput(repo, out), hosted(platformOf(platform), source(repo), evidence, JSON.parse(results)));
  }
  throw Error("Expected local, supplement or record");
}

if (import.meta.main) {
  try {
    main(Bun.argv.slice(2));
  } catch (error) {
    console.error(error instanceof Error ? error.message : String(error));
    process.exitCode = 1;
  }
}
