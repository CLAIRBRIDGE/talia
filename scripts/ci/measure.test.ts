import { afterEach, beforeEach, expect, test } from "bun:test";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { childUsage, jobSummary, type Observation, readRows, report } from "./measure.ts";

const row: Observation = {
  step: "ci-release-cli",
  exit: 1,
  seconds: 30,
  user: 55,
  system: 5,
  rssMiB: 200,
  ramMiB: 500,
  diskMiB: 8192,
};
const key = `fast.tools.${process.platform}.${process.arch}.8.ci-release-cli`;
const present = (raw = "", entry = row) => report(JSON.stringify(entry), "fast", "tools", 8, raw);
const limits = (budget: unknown) => JSON.stringify({ [key]: budget });

test("CPU covers user and kernel time, normalized by elapsed seconds and available CPUs", () => {
  const { summary, warnings } = present();
  expect(summary).toContain("| ci-release-cli | 1 | 30.00 | 60.00 | 2.00 | 25.0 | 200 | 500 | 8192 | none |");
  expect(summary).toContain("0.50 runner minutes");
  expect(warnings).toEqual([]);
});

test("a budget applies only to the matching job, group, host, CPU count and step", () => {
  const exact = { maxSeconds: 30, minCpuPercent: 25, maxRssMiB: 200, minRamMiB: 500, minDiskMiB: 8192 };
  expect(present(limits(exact)).summary).toContain("| OK |");
  const raw = limits({ maxSeconds: 15, minCpuPercent: 30, maxRssMiB: 100, minRamMiB: 600, minDiskMiB: 10000 });
  const { summary, warnings } = present(raw);
  expect(warnings).toHaveLength(1);
  for (const text of [
    "wall s above 15",
    "CPU % below 30",
    "RSS MiB above 100",
    "RAM MiB below 600",
    "disk MiB below 10000",
  ]) {
    expect(summary).toContain(text);
  }
  for (const part of key.split(".")) expect(present(raw.replace(part, "else")).warnings).toEqual([]);
});

test("missing data cannot pass a configured comparison", () => {
  const { summary, warnings } = present(limits({ minCpuPercent: 10, maxRssMiB: 10 }), {
    ...row,
    user: null,
    system: null,
    rssMiB: null,
    diskMiB: null,
    ramMiB: null,
  });
  expect(summary).toContain("n/a");
  expect(summary).toContain("CPU % unavailable");
  expect(summary).toContain("RSS MiB unavailable");
  expect(warnings).toHaveLength(1);
  expect(report("", "job", "", 1, "").summary).toContain("No step measurements");
});

test("malformed budgets and rows disclose no input values", () => {
  for (const raw of [
    "{secret",
    "null",
    "[]",
    limits(null),
    limits({}),
    limits({ minCpuPercent: 101 }),
    limits({ maxSeconds: -1 }),
    limits({ secret: 12 }),
  ]) {
    const result = present(raw);
    expect(result.warnings).toHaveLength(1);
    expect(JSON.stringify(result)).not.toContain("secret");
  }
  const bad = [
    null,
    [],
    {},
    { ...row, step: "\n::warning::secret" },
    { ...row, seconds: 0 },
    { ...row, exit: -1 },
    { ...row, rssMiB: "secret" },
  ];
  const source = ["{", ...bad.map((part) => JSON.stringify(part)), JSON.stringify(row)].join("\n");
  expect(readRows(source)).toEqual({ rows: [row], invalid: bad.length + 1 });
  const { summary, warnings } = report(source, "secret\n", "secret[]", 8, "");
  expect(warnings).toHaveLength(1);
  expect(summary).toContain("ci-release-cli");
  expect(summary).not.toContain("secret");
});

let dir: string;
beforeEach(() => {
  dir = mkdtempSync(join(tmpdir(), "talia-steps-"));
});
afterEach(() => rmSync(dir, { recursive: true, force: true }));

function run(args: string[], env: Record<string, string> = {}) {
  const result = Bun.spawnSync([process.execPath, join(import.meta.dir, "measure.ts"), ...args], {
    cwd: dir,
    env: {
      PATH: process.env.PATH,
      RUNNER_TEMP: dir,
      GITHUB_STEP_SUMMARY: join(dir, "summary"),
      GITHUB_JOB: "fixture",
      SOME_SECRET: "must-not-appear",
      ...env,
    },
    timeout: 5000,
  });
  return { code: result.exitCode, text: result.stdout.toString() + result.stderr.toString() };
}
function script(source: string) {
  const path = join(dir, "a step [1].sh");
  writeFileSync(path, source);
  return path;
}

test("the shell keeps stdout, stderr, failures and signals, then reports all steps", () => {
  const ok = run(["format", script('echo hello; echo warning >&2; test -n "$SOME_SECRET"')]);
  expect(ok.code, ok.text).toBe(0);
  expect(ok.text).toContain("hello");
  expect(ok.text).toContain("warning");
  expect(ok.text).not.toContain("must-not-appear");
  expect(run(["build", script("exit 17")]).code).toBe(17);
  expect(run(["tests", script("kill -TERM $$")]).code).toBe(143);
  expect(run(["pipeline", script("false | true; exit 42")]).code).toBe(1);
  const output = run(["report"]);
  expect(output.code, output.text).toBe(0);
  const summary = readFileSync(join(dir, "summary"), "utf8");
  for (const text of ["format | 0", "build | 17", "tests | 143", "pipeline | 1"]) expect(summary).toContain(text);
  expect(summary).not.toContain("SOME_SECRET");
  expect(summary).not.toContain("must-not-appear");
  expect(summary).not.toContain(dir);
});

test("errors writing telemetry cannot hide a pass or a failure", () => {
  expect(run(["tests", script("true")], { RUNNER_TEMP: "" }).code).toBe(0);
  expect(run(["tests", script("exit 9")], { RUNNER_TEMP: `${dir}/missing` }).code).toBe(9);
  const { code, text } = run(["report"], { GITHUB_STEP_SUMMARY: dir });
  expect(code).toBe(0);
  expect(text).toContain("Could not write");
  for (const args of [[], ["missing"], ["bad\nlabel", script("true")], ["report", script("true")]])
    expect(run(args).code).toBe(2);
});

test.if(process.platform === "linux")("Linux accounts for a child that Bash waits for", () => {
  const program = "new Uint8Array(48*1024*1024).fill(1); const t=performance.now(); while(performance.now()-t<100){}";
  const path = script(`"$BUN" -e ${JSON.stringify(program)}\ntrue`);
  const result = run(["worker", path], { BUN: process.execPath });
  expect(result.code, result.text).toBe(0);
  const [row] = readRows(readFileSync(join(dir, "talia-steps.jsonl"), "utf8")).rows;
  expect(row.user).toBeGreaterThan(0);
  expect(row.system).toBeGreaterThan(0);
  expect(row.rssMiB).toBeGreaterThan(48);
  expect(row.ramMiB).toBeGreaterThanOrEqual(0);
  expect(row.diskMiB).toBeGreaterThan(0);
});

test("the OS reports CPU in microseconds and Linux RSS in bytes", () => {
  const usage = { cpuTime: { user: 1_250_000, system: 250_000, total: 1_500_000 }, maxRSS: 3 * 2 ** 19 };
  expect(childUsage(usage, "linux")).toEqual({ user: 1.25, system: 0.25, rssMiB: 1.5 });
  expect(childUsage(usage, "darwin")).toEqual({ user: 1.25, system: 0.25, rssMiB: null });
  expect(childUsage(undefined)).toEqual({ user: null, system: null, rssMiB: null });
});

async function fileText(name: string) {
  const path = join(dir, name);
  for (let i = 0; i < 100; i++) {
    if (existsSync(path)) {
      const text = readFileSync(path, "utf8");
      if (text) return text;
    }
    await Bun.sleep(10);
  }
  throw Error(`Worker did not create ${name}`);
}

function running(pid: number) {
  try {
    return !readFileSync(`/proc/${pid}/status`, "utf8").match(/^State:\s+Z/m);
  } catch {
    return false;
  }
}

for (const signal of ["SIGINT", "SIGTERM"] as const) {
  test.if(process.platform === "linux")(
    `${signal} reaches the workers and the wrapper leaves none running`,
    async () => {
      const stubborn = signal === "SIGTERM";
      const worker = `
      import {writeFileSync} from "node:fs";
      const name = process.argv[2];
      process.on("${signal}",() => {
        writeFileSync(name + ".signal", "${signal}");
        if (!${stubborn}) process.exit(0);
      });
      if (${stubborn} && name === "direct") {
        Bun.spawn([process.execPath,"worker.ts","separate"], {detached:true,stdio:["ignore","ignore","ignore"]});
      }
      writeFileSync(name+".pid",String(process.pid));
      setTimeout(()=>process.exit(2),8000);
    `;
      writeFileSync(join(dir, "worker.ts"), worker);
      const path = script(
        stubborn ? 'trap "exit 0" TERM\n"$BUN" worker.ts direct &\nwait' : '"$BUN" worker.ts direct\ntrue',
      );
      const measured = Bun.spawn([process.execPath, join(import.meta.dir, "measure.ts"), "cancel", path], {
        cwd: dir,
        env: { RUNNER_TEMP: dir, PATH: process.env.PATH, BUN: process.execPath },
        stdio: ["ignore", "ignore", "inherit"],
        timeout: 3500,
        killSignal: "SIGKILL",
      });
      const names = stubborn ? ["direct", "separate"] : ["direct"];
      const pids: number[] = [];
      try {
        for (const name of names) pids.push(Number(await fileText(`${name}.pid`)));
        measured.kill(signal);
        const exit = await measured.exited;
        expect(exit).toBe(stubborn ? 143 : 130);
        for (const name of names) expect(await fileText(`${name}.signal`)).toBe(signal);
        expect(pids.filter(running)).toEqual([]);
        const [row] = readRows(await fileText("talia-steps.jsonl")).rows;
        expect(row.exit).toBe(exit);
      } finally {
        if (measured.exitCode === null && !measured.signalCode) measured.kill("SIGKILL");
        for (const pid of pids) if (running(pid)) process.kill(pid, "SIGKILL");
      }
    },
  );
}

test("passing replay measurements stay in logs without a standalone job summary", () => {
  expect(run(["replay", script("true")]).code).toBe(0);
  const output = run(["report"], { TALIA_REPLAY_LABEL: "Release · 2/4" });
  expect(output.code).toBe(0);
  expect(output.text).toContain("| replay | 0 |");
  expect(existsSync(join(dir, "summary"))).toBeFalse();
});

test("replay status fits a single line for failures, interruptions, setup gaps and warnings", () => {
  const title = "Release · Clock · Timeout note";
  const source = (exit: number) => JSON.stringify({ ...row, step: "replay", exit, seconds: 78 });
  const show = (exit: number) => jobSummary(source(exit), "table", [], title);
  expect(show(100)).toStartWith(`\n<details><summary>${title} · Exit 100 · 1m 18s</summary>`);
  expect(show(130)).toContain("Interrupted (130)");
  expect(show(137)).toContain("Killed (137)");
  expect(show(143)).toContain("Terminated (143)");
  expect(jobSummary("", "table", [], title)).toContain("No replay measurement");
  expect(jobSummary(source(0), "table", ["budget"], title)).toContain("Check resource warnings");
  expect(jobSummary(`${source(0)}\nINVALID`, "table", [], title)).toContain("Check resource warnings");
  expect(jobSummary(source(1), "table", [], "<script>\nbad")).toContain("<summary>Replay · Exit 1");
  for (const blank of [undefined, "", "   ", "\n\t"]) {
    expect(jobSummary(JSON.stringify(row), "table", [], blank)).toStartWith("\n<details><summary>Resources for 1 step");
    expect(jobSummary(source(0), "table", [], blank)).toBe("");
    expect(jobSummary(source(137), "table", [], blank)).toContain("<summary>Replay · Killed (137)");
  }
  for (const exit of [0, 1, 137]) {
    const { summary } = report(source(exit), "gate", "release", 4, "");
    const visible = jobSummary(source(exit), summary, exit ? [] : ["budget"], " Release · 3,610 tests ");
    expect(visible).toContain("<summary>Release · 3,610 tests · ");
    expect(visible).toContain("| Peak RSS MiB | RAM left MiB | Free disk MiB |");
    expect(visible).toContain(`| replay | ${exit} | 78.00 |`);
    expect(visible).toEndWith("</details>\n");
  }
  const folded = jobSummary(JSON.stringify(row), "table", []);
  expect(folded).toContain("<details><summary>Resources for 1 step · Exit 1 · 30s</summary>");
  expect(folded).toEndWith("table\n</details>\n");
});
