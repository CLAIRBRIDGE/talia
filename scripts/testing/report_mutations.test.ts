import { afterEach, beforeEach, expect, test } from "bun:test";
import { chmodSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join } from "node:path";
import {
  ALL_SUITES,
  classifyReportJson,
  evaluateCaseOutcome,
  parseCli,
  runBoundedQueue,
  runReportSuites,
  SUITES,
  UsageError,
} from "./report_mutations.ts";
import { ROOT } from "./select_tests.ts";
import { selected } from "./support/helpers.ts";

let dir: string;

beforeEach(() => {
  dir = mkdtempSync(join(tmpdir(), "talia-report-queue-"));
});

afterEach(() => {
  rmSync(dir, { recursive: true, force: true });
});

function createFakeRepo(root: string) {
  const resultDir = join(root, "tests/self/result_logic");
  const stopsDir = join(root, "tests/self/stops");
  mkdirSync(resultDir, { recursive: true });
  mkdirSync(stopsDir, { recursive: true });

  for (const model of SUITES.result_logic.models) {
    writeFileSync(join(resultDir, `${model}.tal`), `// baseline ${model}\n`);
  }
  for (const model of SUITES.stops.models) {
    writeFileSync(join(stopsDir, `${model}.tal`), `// baseline ${model}\n`);
  }

  writeFileSync(join(resultDir, "mutants"), "m01_slow_case\nm02_fast_a\nm15_parity_skips_compare\n");
  writeFileSync(join(stopsDir, "mutants"), "m01_fast_stop\nm08_budget_check_292_gone\nm02_fast_stop_b\n");
  writeStub(join(root, "python3"), 'cat "$(dirname "$2")/mutants"');
}

function writeStub(path: string, body: string) {
  writeFileSync(path, `#!/usr/bin/env bash\nset -euo pipefail\n${body}\n`);
  chmodSync(path, 0o755);
}

test("bounded work queue starts later fast items while a slow item is still running", async () => {
  const delays = [200, 15, 15, 15, 15, 15];
  let active = 0;
  let maxActive = 0;
  let slowFinished = false;
  const completedBeforeSlow: number[] = [];

  const results = await runBoundedQueue(delays, 2, async (delay, index) => {
    active++;
    maxActive = Math.max(maxActive, active);
    await Bun.sleep(delay);
    active--;
    if (index === 0) slowFinished = true;
    else if (!slowFinished) completedBeforeSlow.push(index);
    return `item-${index}`;
  });

  expect(maxActive).toBe(2);
  expect(results).toEqual(["item-0", "item-1", "item-2", "item-3", "item-4", "item-5"]);
  expect(completedBeforeSlow).toEqual([1, 2, 3, 4, 5]);
});

test("a queue error stops new work and waits for active writers before cleanup", async () => {
  const finished: number[] = [];
  const queue = runBoundedQueue([0, 1, 2], 2, async (value) => {
    if (value === 1) throw Error("disk write failed");
    await Bun.sleep(20);
    finished.push(value);
  });
  await expect(queue).rejects.toThrow("disk write failed");
  expect(finished).toEqual([0]);
});

test("multi-suite gate shares one bounded queue across result_logic and stops without batch or suite barriers", async () => {
  const repo = join(dir, "repo");
  const out = join(dir, "out");
  const events = join(dir, "events.log");
  const talia = join(dir, "fake-talia");
  createFakeRepo(repo);

  writeStub(
    talia,
    `
model="$2"
name="$(basename "$model" .tal)"
suite="$(basename "$(dirname "$(dirname "$model")")")"
profile=""
elog=""
workers=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --profile) profile="$2"; shift 2 ;;
    --engine-log) elog="$2"; shift 2 ;;
    --workers) workers="$2"; shift 2 ;;
    *) shift ;;
  esac
done
printf 'START %s/%s workers=%s\\n' "$suite" "$name" "$workers" >> "${events}"
printf 'profile:%s/%s\\n' "$suite" "$name" > "$profile"
printf 'log:%s/%s\\n' "$suite" "$name" > "$elog"
if [[ "$name" == "m01_slow_case" ]]; then
  sleep 0.25
else
  sleep 0.01
fi
printf 'END %s/%s\\n' "$suite" "$name" >> "${events}"
case "$name" in
  result|parity_summary|ordered_batch|stops|report_paths|late_budget_report|m15_parity_skips_compare|m08_budget_check_292_gone)
    printf '{"jobs":[{"spec":"main","property":"safe","scenario":"base","actual":"Holds","matched":true}]}\\n'
    exit 0
    ;;
  *)
    printf '{"jobs":[{"spec":"main","property":"b","scenario":"s","actual":"Counterexample","matched":false},{"spec":"main","property":"a","scenario":"s","actual":"Counterexample","matched":false}]}\\n'
    exit 1
    ;;
esac
`,
  );

  let printed = "";
  let errors = "";
  const result = await runReportSuites({
    root: repo,
    python: join(repo, "python3"),
    cwd: repo,
    taliaBin: talia,
    suites: ALL_SUITES,
    outDir: out,
    cleanupOut: false,
    jobs: 2,
    workers: 1,
    gate: true,
    stdout: (text) => {
      printed += text;
    },
    stderr: (text) => {
      errors += text;
    },
  });

  expect(result.exitCode, errors).toBe(0);
  expect(errors).toBe("");

  const logLines = readFileSync(events, "utf8").trim().split("\n");
  let running = 0;
  let peak = 0;
  let slowEndIndex = -1;
  let firstStopsStartIndex = -1;
  for (const [idx, line] of logLines.entries()) {
    if (line.startsWith("START ")) {
      running++;
      peak = Math.max(peak, running);
      expect(line).toContain("workers=1");
      if (line.startsWith("START stops/") && firstStopsStartIndex < 0) firstStopsStartIndex = idx;
    } else if (line.startsWith("END ")) {
      running--;
      if (line === "END result_logic/m01_slow_case") slowEndIndex = idx;
    }
  }
  expect(peak).toBe(2);
  expect(running).toBe(0);
  expect(firstStopsStartIndex).toBeGreaterThanOrEqual(0);
  expect(slowEndIndex).toBeGreaterThan(firstStopsStartIndex);

  const expectedResultLogic = [
    "result exit=0 original",
    "parity_summary exit=0 original",
    "ordered_batch exit=0 original",
    "m01_slow_case exit=1 main/a@s main/b@s",
    "m02_fast_a exit=1 main/a@s main/b@s",
    "m15_parity_skips_compare exit=0 equivalent",
    "",
  ].join("\n");
  const expectedStops = [
    "stops exit=0 original",
    "report_paths exit=0 original",
    "late_budget_report exit=0 original",
    "m01_fast_stop exit=1 main/a@s main/b@s",
    "m08_budget_check_292_gone exit=0 equivalent",
    "m02_fast_stop_b exit=1 main/a@s main/b@s",
    "",
  ].join("\n");

  expect(readFileSync(join(out, "result_logic/summary.txt"), "utf8")).toBe(expectedResultLogic);
  expect(readFileSync(join(out, "stops/summary.txt"), "utf8")).toBe(expectedStops);
  expect(printed).toBe(expectedResultLogic + expectedStops);

  for (const [suite, names] of [
    [
      "result_logic",
      ["result", "parity_summary", "ordered_batch", "m01_slow_case", "m02_fast_a", "m15_parity_skips_compare"],
    ],
    ["stops", ["stops", "report_paths", "late_budget_report", "m01_fast_stop", "m08_budget_check_292_gone"]],
  ] as const) {
    for (const name of names) {
      expect(readFileSync(join(out, suite, `${name}.profile`), "utf8")).toBe(`profile:${suite}/${name}\n`);
      expect(readFileSync(join(out, suite, `${name}.log`), "utf8")).toBe(`log:${suite}/${name}\n`);
      expect(existsSync(join(out, suite, `${name}.time`))).toBe(true);
      expect(existsSync(join(out, suite, `${name}.json`))).toBe(true);
      expect(existsSync(join(out, suite, `${name}.summary`))).toBe(true);
    }
  }
});

test("report classification and gate rules account for verdicts, signals, and timeouts", () => {
  expect(classifyReportJson("")).toBe("no JSON report");
  expect(classifyReportJson("not json")).toBe("no JSON report");
  expect(
    classifyReportJson(
      '{"stopped":true,"jobs":[{"spec":"a","property":"p","scenario":"s","actual":"Holds","matched":true}]}',
    ),
  ).toBe("no complete model verdict");
  expect(classifyReportJson('{"jobs":[]}')).toBe("no complete model verdict");
  const valid = { spec: "main", property: "p", scenario: "", actual: "Witness", matched: true };
  expect(classifyReportJson(JSON.stringify({ jobs: [valid] }))).toBe("NOT CAUGHT");
  for (const malformed of [
    { matched: true },
    { matched: false, actual: "Holds" },
    { ...valid, matched: "false" },
    { ...valid, matched: 0 },
    { ...valid, actual: undefined },
    { ...valid, scenario: null },
    { ...valid, property: [] },
    { ...valid, spec: {} },
  ]) {
    expect(classifyReportJson(JSON.stringify({ jobs: [valid, malformed] }))).toBe("no complete model verdict");
  }
  for (const actual of ["ToolError", "Timeout", "NotChecked", "NotRun", "Unknown"]) {
    expect(
      classifyReportJson(
        JSON.stringify({ jobs: [{ spec: "a", property: "p", scenario: "s", actual, matched: false }] }),
      ),
    ).toBe("no complete model verdict");
  }
  expect(
    classifyReportJson(
      JSON.stringify({
        jobs: [
          { spec: "s", property: "z", scenario: "c", actual: "Counterexample", matched: false },
          { spec: "s", property: "a", scenario: "c", actual: "Counterexample", matched: false },
          { spec: "s", property: "a", scenario: "c", actual: "Counterexample", matched: false },
        ],
      }),
    ),
  ).toBe("s/a@c s/z@c");

  expect(
    evaluateCaseOutcome({
      suite: "stops",
      name: "m01_native_interrupt_ignored",
      gate: false,
      code: 137,
      signal: "SIGKILL",
      timedOut: false,
      caught: "main/p@s",
    }).failed,
  ).toBe(true);

  expect(
    evaluateCaseOutcome({
      suite: "stops",
      name: "m01_native_interrupt_ignored",
      gate: true,
      code: 124,
      signal: "SIGTERM",
      timedOut: true,
      caught: "main/p@s",
    }).failed,
  ).toBe(true);

  expect(
    evaluateCaseOutcome({
      suite: "result_logic",
      name: "m15_parity_skips_compare",
      gate: true,
      code: 0,
      signal: null,
      timedOut: false,
      caught: "NOT CAUGHT",
    }),
  ).toEqual({ label: "equivalent", failed: false });
});

test("failures including uncaught mutants, child signals, and hard timeouts are accounted cleanly", async () => {
  const repo = join(dir, "repo");
  const out = join(dir, "out");
  const talia = join(dir, "fake-talia");
  createFakeRepo(repo);

  writeStub(
    talia,
    `
name="$(basename "$2" .tal)"
case "$name" in
  stops|report_paths|late_budget_report|m08_budget_check_292_gone)
    printf '{"jobs":[{"spec":"main","property":"safe","scenario":"base","actual":"Holds","matched":true}]}\\n'
    exit 0
    ;;
  m01_fast_stop)
    # Prints valid caught JSON but dies by SIGKILL; must still fail.
    printf '{"jobs":[{"spec":"main","property":"p","scenario":"s","actual":"Counterexample","matched":false}]}\\n'
    kill -KILL $$
    ;;
  m02_fast_stop_b)
    # Hangs past hard timeout; must be killed and accounted as timeout.
    sleep 10
    ;;
esac
`,
  );

  let printed = "";
  let errors = "";
  const result = await runReportSuites({
    root: repo,
    python: join(repo, "python3"),
    cwd: repo,
    taliaBin: talia,
    suites: ["stops"],
    outDir: out,
    cleanupOut: false,
    jobs: 3,
    workers: 1,
    gate: true,
    timeoutMs: 120,
    killAfterMs: 60,
    stdout: (text) => {
      printed += text;
    },
    stderr: (text) => {
      errors += text;
    },
  });

  expect(result.exitCode).toBe(1);
  expect(printed).toBe("");

  const byName = Object.fromEntries(result.results.map((item) => [item.name, item]));
  expect(byName.stops.failed).toBe(false);
  expect(byName.m08_budget_check_292_gone.failed).toBe(false);

  expect(byName.m01_fast_stop.failed).toBe(true);
  expect(byName.m01_fast_stop.signal).toBe("SIGKILL");
  expect(byName.m01_fast_stop.code).toBe(137);

  expect(byName.m02_fast_stop_b.failed).toBe(true);
  expect(byName.m02_fast_stop_b.timedOut).toBe(true);
  expect([124, 137]).toContain(byName.m02_fast_stop_b.code);

  expect(errors).toContain("m01_fast_stop exit=137");
  expect(errors).toContain("m02_fast_stop_b exit=");
  expect(readFileSync(join(out, "summary.txt"), "utf8")).toContain("m01_fast_stop exit=137");
});

test("temporary output directory is cleaned up on both pass and failure and on parent SIGTERM", async () => {
  const repo = join(dir, "repo");
  const talia = join(dir, "fake-talia");
  const childPidFile = join(dir, "child.pid");
  const tempParent = join(dir, "tmp-parent");
  mkdirSync(tempParent, { recursive: true });
  createFakeRepo(repo);

  writeStub(
    talia,
    `
name="$(basename "$2" .tal)"
if [[ "$name" == "m01_fast_stop" ]]; then
  printf '{"jobs":[{"spec":"main","property":"safe","scenario":"base","actual":"Holds","matched":true}]}\\n'
  exit 0
fi
printf '{"jobs":[{"spec":"main","property":"p","scenario":"s","actual":"Counterexample","matched":false}]}\\n'
exit 1
`,
  );

  const failedRun = await runReportSuites({
    root: repo,
    python: join(repo, "python3"),
    cwd: repo,
    taliaBin: talia,
    suites: ["stops"],
    cleanupOut: true,
    jobs: 2,
    gate: true,
    stdout: () => {},
    stderr: () => {},
  });
  expect(failedRun.exitCode).toBe(1);
  expect(existsSync(failedRun.outDir)).toBe(false);

  // Now spawn the real CLI under --all-suites with a hanging stub and send SIGTERM.
  writeStub(
    talia,
    `
echo $$ >> "${childPidFile}"
exec sleep 30
`,
  );
  const proc = Bun.spawn(
    [
      "bun",
      join(ROOT, "scripts/testing/report_mutations.ts"),
      "--all-suites",
      "--root",
      repo,
      "--jobs",
      "2",
      "--talia",
      talia,
    ],
    {
      cwd: repo,
      env: { ...process.env, PATH: repo + ":" + process.env.PATH, TMPDIR: tempParent, STOPS_OUT: "" },
      stdout: "pipe",
      stderr: "pipe",
    },
  );

  const deadline = Date.now() + 3000;
  while (!existsSync(childPidFile) && Date.now() < deadline) {
    await Bun.sleep(20);
  }
  expect(existsSync(childPidFile)).toBe(true);
  const pids = readFileSync(childPidFile, "utf8")
    .trim()
    .split("\n")
    .map((line) => Number(line))
    .filter((pid) => Number.isInteger(pid) && pid > 0);
  expect(pids.length).toBeGreaterThan(0);

  proc.kill("SIGTERM");
  const exitCode = await proc.exited;
  expect(exitCode).toBe(143);

  await Bun.sleep(50);
  for (const pid of pids) {
    let alive = true;
    try {
      process.kill(pid, 0);
    } catch {
      alive = false;
    }
    expect(alive).toBe(false);
  }
  const leftovers = [...new Bun.Glob("talia-reports-*").scanSync({ cwd: tempParent, onlyFiles: false })];
  expect(leftovers).toEqual([]);
});

test("direct shell wrappers preserve CLI contracts and selector rules cover the TypeScript runner", () => {
  const outStops = join(dir, "direct-stops");
  const outLogic = join(dir, "direct-logic");
  const talia = join(dir, "stub-talia");
  writeStub(
    talia,
    `
name="$(basename "$2" .tal)"
case "$name" in
  result|parity_summary|ordered_batch|stops|report_paths|late_budget_report|m15_parity_skips_compare|m08_budget_check_292_gone)
    printf '{"jobs":[{"spec":"main","property":"ok","scenario":"s","actual":"Holds","matched":true}]}\\n'
    exit 0
    ;;
  *)
    printf '{"jobs":[{"spec":"main","property":"caught","scenario":"s","actual":"Counterexample","matched":false}]}\\n'
    exit 1
    ;;
esac
`,
  );

  const stopsRun = Bun.spawnSync(
    ["bash", "tests/self/stops/run_mutations.sh", "m01_native_interrupt_ignored", "m08_budget_check_292_gone"],
    {
      cwd: ROOT,
      env: {
        ...process.env,
        STOPS_TALIA: talia,
        STOPS_OUT: outStops,
        STOPS_JOBS: "2",
        STOPS_GATE: "1",
      },
    },
  );
  expect(stopsRun.exitCode, stopsRun.stderr.toString()).toBe(0);
  expect(stopsRun.stdout.toString()).toBe(
    [
      "stops exit=0 original",
      "report_paths exit=0 original",
      "late_budget_report exit=0 original",
      "m01_native_interrupt_ignored exit=1 main/caught@s",
      "m08_budget_check_292_gone exit=0 equivalent",
      "",
    ].join("\n"),
  );

  const logicRun = Bun.spawnSync(
    ["bash", "tests/self/stops/run_mutations.sh", "m01_structural_expects_holds", "m15_parity_skips_compare"],
    {
      cwd: ROOT,
      env: {
        ...process.env,
        STOPS_SUITE: "result_logic",
        STOPS_TALIA: talia,
        STOPS_OUT: outLogic,
        STOPS_JOBS: "2",
        STOPS_GATE: "1",
      },
    },
  );
  expect(logicRun.exitCode, logicRun.stderr.toString()).toBe(0);
  expect(logicRun.stdout.toString()).toBe(
    [
      "result exit=0 original",
      "parity_summary exit=0 original",
      "ordered_batch exit=0 original",
      "m01_structural_expects_holds exit=1 main/caught@s",
      "m15_parity_skips_compare exit=0 equivalent",
      "",
    ].join("\n"),
  );

  const checkAllTmp = join(dir, "check-all-tmp");
  mkdirSync(checkAllTmp, { recursive: true });
  const checkAll = Bun.spawnSync(["bash", "tests/self/check_reports.sh"], {
    cwd: ROOT,
    env: {
      ...process.env,
      TMPDIR: checkAllTmp,
      STOPS_TALIA: talia,
      STOPS_OUT: "",
      STOPS_JOBS: "4",
    },
  });
  expect(checkAll.exitCode, checkAll.stderr.toString()).toBe(0);
  const allLines = checkAll.stdout.toString().trim().split("\n");
  expect(allLines[0]).toBe("result exit=0 original");
  expect(allLines).toContain("ordered_batch exit=0 original");
  expect(allLines).toContain("m15_parity_skips_compare exit=0 equivalent");
  expect(allLines).toContain("m53_ordered_timeout_drops_earlier_error exit=1 main/caught@s");
  expect(allLines).toContain("stops exit=0 original");
  expect(allLines).toContain("m08_budget_check_292_gone exit=0 equivalent");
  expect(allLines).toHaveLength(116);
  expect([...new Bun.Glob("talia-reports-*").scanSync({ cwd: checkAllTmp, onlyFiles: false })]).toEqual([]);

  const badSuite = Bun.spawnSync(["bash", "tests/self/stops/run_mutations.sh"], {
    cwd: ROOT,
    env: { ...process.env, STOPS_SUITE: "nonexistent", STOPS_TALIA: talia, STOPS_OUT: join(dir, "bad") },
  });
  expect(badSuite.exitCode).toBe(2);

  expect(() => parseCli([], { STOPS_JOBS: "0" })).toThrow(UsageError);
  expect(() => parseCli([], { STOPS_WORKERS: "-1" })).toThrow(UsageError);
  expect(selected("scripts/testing/report_mutations.ts")).toEqual(["ci_scripts", "report_models"]);
  expect(selected("scripts/testing/report_mutations.test.ts")).toEqual(["ci_scripts"]);
  expect(basename(parseCli(["--all-suites"], { STOPS_TALIA: "/bin/true" }).taliaBin)).toBe("true");
});
