import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SEEDS = 20
SAVE_TIMEOUT_S = 30
CHECK_LIMIT_MS = SAVE_TIMEOUT_S * 1000
SLOW_MS = 1000
SLOW_SPREAD = 100
UNIT_LIMIT_S = 28 * 60
COMPILE_LIMIT_S = 120
CARGO = ["cargo"]
CHILD_LIMIT_S = 29 * 60
STOPPED = 4
CAPTURE_MEMORY_MIB = 2048
REPLAY_MEMORY_MIB = 640
COLUMNS = {
    "models.tsv": ["Model", "Length", "Options", "Reason"],
    "capture-errors.tsv": ["Model", "Job", "Message", "Reason"],
    "exceptions.tsv": ["Model", "Job", "Question", "Seeds", "Outcome", "Reason"],
}
CHILDREN = set()
CHILDREN_LOCK = threading.Lock()
STOPPING = threading.Event()
DEFINITIVE = {"sat", "unsat"}
TOKEN = re.compile(r';[^\r\n]*|"(?:[^"]|"")*"|\|[^|]*\||[()]')
SAVED_LIMIT = re.compile(r"\(set-option :timeout (\d+)\)")


@dataclass(frozen=True)
class Session:
    model: str
    job: str
    path: Path
    reference: tuple[str, ...]


class Deadline:
    def __init__(self, seconds, clock=time.monotonic):
        self.seconds = seconds
        self.clock = clock
        self.end = clock() + seconds

    def remaining(self, what):
        left = self.end - self.clock()
        if left <= 0:
            raise ValueError(f"the unit's limit of {self.seconds} s ended the run while {what}")
        return left


def table(name, folder=HERE, columns=None):
    columns = columns or COLUMNS[name]
    header = None
    rows = []
    lines = (folder / name).read_text(encoding="utf-8").splitlines()
    for number, line in enumerate(lines, 1):
        if line.startswith("#"):
            continue
        fields = line.split("\t")
        if header is None:
            if fields != columns:
                raise ValueError(f"{name}:{number}: expected the header {' '.join(columns)}")
            header = fields
        elif len(fields) != len(columns):
            raise ValueError(f"{name}:{number}: expected {len(columns)} tab-separated fields")
        else:
            rows.append(dict(zip(columns, fields)))
    if header is None:
        raise ValueError(f"{name}: no header line")
    return rows


def model_rows(rows):
    if not rows:
        raise ValueError("models.tsv lists no model")
    return rows


def capture_errors(rows):
    expected = {}
    for row in rows:
        key = row["Model"], row["Job"]
        if key in expected or not row["Message"].strip() or not row["Reason"].strip():
            raise ValueError(f"invalid or duplicate expected save failure: {key}")
        expected[key] = row["Message"]
    return expected


def exception_cases(rows, seeds=SEEDS):
    expected = {}
    for row in rows:
        try:
            key = row["Model"], row["Job"], int(row["Question"])
            listed = [int(seed) for seed in row["Seeds"].split(",")]
        except ValueError as error:
            raise ValueError(f"invalid exception row: {row}") from error
        if (key in expected or not listed or len(set(listed)) != len(listed)
                or not all(0 < seed < seeds for seed in listed)
                or not row["Outcome"].strip() or not row["Reason"].strip()):
            raise ValueError(f"invalid or duplicate exception: {key}; "
                             f"seeds must be 1 to {seeds - 1}, and seed 0 is the reference")
        expected[key] = frozenset(listed), row["Outcome"]
    return expected


@dataclass
class Ledger:
    exceptions: dict
    stopped: dict = field(default_factory=dict)
    answered: dict = field(default_factory=dict)
    times: dict = field(default_factory=dict)

    def record(self, session, number, seed, result, ns):
        key = session.model, session.job, number
        self.times.setdefault(key, {})[seed] = ns
        listed = self.exceptions.get(key)
        prefix = f"{session.model}: {session.job}: question {number}, seed {seed}"
        if result in DEFINITIVE:
            if listed and seed in listed[0]:
                self.answered.setdefault(key, set()).add(seed)
            return
        if not listed or seed not in listed[0]:
            note = " (the question is listed, the seed is not)" if listed else ""
            raise ValueError(f"{prefix}: {result}; expected {session.reference[number - 1]}{note}")
        if result != listed[1]:
            raise ValueError(f"{prefix}: {result}; expected {listed[1]} (listed exception)")
        self.stopped.setdefault(key, set()).add(seed)
        print(f"{prefix}: {result} (listed exception)", flush=True)

    def finish(self):
        errors = []
        notes = []
        for (model, job, number), (seeds, _) in sorted(self.exceptions.items()):
            key = model, job, number
            prefix = f"{model}: {job}: question {number}"
            if key not in self.times:
                errors.append(f"{prefix}: listed exception, but the question was not replayed")
            elif not self.stopped.get(key):
                errors.append(f"{prefix}: listed exception, but the question answered at every seed")
            for seed in sorted(self.answered.get(key, ())):
                notes.append(f"{prefix}: listed seed {seed} answered in this run")
        return errors, notes

    def slow(self):
        rows = []
        for (model, job, number), by_seed in sorted(self.times.items()):
            slow_seed = max(by_seed, key=lambda seed: (by_seed[seed], seed))
            fast_seed = min(by_seed, key=lambda seed: (by_seed[seed], seed))
            slow, fast = by_seed[slow_seed], by_seed[fast_seed]
            if slow > SLOW_MS * 1_000_000 and slow > SLOW_SPREAD * fast:
                rows.append((model, job, number, slow_seed, slow, fast_seed, fast))
        return rows


def run_bounded(command, what, deadline, limit=None):
    timeout = min(limit or CHILD_LIMIT_S, deadline.remaining(what))
    with subprocess.Popen(command, stdout=subprocess.PIPE, text=True,
                          start_new_session=True) as process:
        try:
            stdout, _ = process.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.communicate()
            deadline.remaining(what)
            raise ValueError(f"{what} did not end within {timeout:.0f} s") from None
    if process.returncode:
        raise ValueError(f"{what} ended with exit {process.returncode}")
    return stdout


def build_replay(output, deadline, profile="release", features=""):
    cargo = run_bounded(
        [*CARGO, "build", "--profile", profile, *(["--features", features] if features else []),
         "--locked", "--bin", "talia", "--message-format=json"],
        "building Talia", deadline,
    )
    talia = None
    archive = None
    for line in cargo.splitlines():
        record = json.loads(line)
        if record["reason"] == "compiler-message":
            sys.stderr.write(record["message"].get("rendered") or "")
        if (record["reason"] == "compiler-artifact"
                and record["target"]["name"] == "talia" and record["executable"]):
            talia = Path(record["executable"])
        if (record["reason"] == "build-script-executed"
                and record["package_id"].rsplit("#", 1)[-1].split("@")[0] == "z3-sys"):
            archive = next(Path(record["out_dir"]).glob("lib*/libz3.a"), None)
    if not talia or not archive:
        raise ValueError("Cargo did not identify the Talia binary and its bundled Z3 archive")
    replay = output / "replay"
    cxx = shlex.split(os.environ.get("CXX", "c++"))
    run_bounded([
        *cxx, "-std=c++20", "-O2", "-Wall", "-Wextra", "-Werror",
        "-Ivendor/z3/src/api", HERE / "replay.cpp", archive, "-pthread", "-o", replay,
    ], "compiling the replay helper", deadline, COMPILE_LIMIT_S)
    return talia, replay


def require_seed_profile(profile, features):
    if (profile, features) != ("test-fast", "test-hooks"):
        raise ValueError("shared seed binaries require --cargo-profile test-fast --features test-hooks")


def seed_binaries(directory):
    binaries = Path(directory) / "talia", Path(directory) / "replay"
    for path in binaries:
        if not path.is_file() or not os.access(path, os.X_OK):
            raise ValueError(f"expected an executable file at {path}")
    return binaries


def prepare_binaries(directory, profile, features):
    require_seed_profile(profile, features)
    directory.mkdir(parents=True, exist_ok=False)
    talia, _ = build_replay(directory, Deadline(UNIT_LIMIT_S), profile, features)
    shutil.copy2(talia, directory / "talia")
    seed_binaries(directory)


def smt_commands(text):
    depth = 0
    start = previous = 0
    for token in TOKEN.finditer(text):
        if not depth and text[previous:token.start()].strip():
            raise ValueError("expected an SMT-LIB command")
        previous = token.end()
        if token[0] == "(":
            if not depth:
                start = token.start()
            depth += 1
        elif token[0] == ")":
            depth -= 1
            if not depth:
                yield text[start:token.end()]
            elif depth < 0:
                raise ValueError("unmatched ')' in saved SMT-LIB")
    if depth or text[previous:].strip():
        raise ValueError("incomplete SMT-LIB command")


def capture(talia, model, output, expected, used, deadline):
    entry = model["Model"]
    output.mkdir()
    env = dict(os.environ)
    env.pop("TALIA_Z3", None)
    args = [
        talia, "check", entry, "--engine", "symbolic", "--length", model["Length"],
        "--timeout", str(SAVE_TIMEOUT_S), "--memory-limit", str(CAPTURE_MEMORY_MIB), "--json",
        "--save-smt", output / "smt", "--profile", output / "profile.json",
        "--engine-log", output / "engine.jsonl", "--engine-log-counters",
        *shlex.split(model["Options"]),
    ]
    with (output / "report.json").open("w") as report, (output / "stderr").open("w") as errors, \
         (output / "io.log").open("w") as io, \
         subprocess.Popen(args, env=env, stdout=report, stderr=errors) as process:
        io_file = Path("/proc") / str(process.pid) / "io"
        what = f"saving SMT-LIB for {entry}"
        end = time.monotonic() + min(CHILD_LIMIT_S, deadline.remaining(what))
        while time.monotonic() < end:
            if io_file is not None:
                try:
                    sample = io_file.read_text()
                except (FileNotFoundError, ProcessLookupError):
                    io_file = None
                except PermissionError:
                    io.write("I/O sampling unavailable (permission denied)\n")
                    io_file = None
                else:
                    io.write(sample + "\n")
            try:
                status = process.wait(timeout=0.01)
                break
            except subprocess.TimeoutExpired:
                continue
        else:
            process.kill()
            deadline.remaining(what)
            raise ValueError(f"{entry}: Talia did not finish saving SMT-LIB within {CHILD_LIMIT_S} s")
    if status not in (0, 1):
        raise ValueError(f"{entry}: Talia exited {status} while saving SMT-LIB")
    try:
        report = json.loads((output / "report.json").read_text())
    except ValueError as error:
        raise ValueError(f"{entry}: Talia produced no valid report: "
                         f"{(output / 'stderr').read_text().strip()}") from error
    found = list(sessions(entry, report["jobs"], output, expected, used))
    if not found and not any(model == entry for model, _ in used):
        raise ValueError(f"{entry}: Talia saved no question")
    return found


def engine_jobs(log_file):
    with log_file.open(encoding="utf-8") as log:
        jobs = []
        for line in log:
            record = json.loads(line)
            if record["event"] == "symbolic_job":
                jobs.append((record["scenario"], record["property"], []))
            elif record["event"] == "z3_query":
                jobs[-1][2].append(record["answer"].strip())
    return iter(jobs)


def sessions(model, reports, output, expected, used):
    paths = {path.stem: path for path in (output / "smt").glob("*.smt2")}
    logged = engine_jobs(output / "engine.jsonl")
    current = next(logged, None)
    attempted = False
    for report in reports:
        if report["actual"] == "NotChecked" and report["reason"] == "not selected":
            continue
        attempted = True
        scenario, spec, prop = (report[key] for key in ("scenario", "spec", "property"))
        if current is None:
            raise ValueError(f"{model}: {scenario}/{spec}/{prop}: Talia did not start the job")
        raw_scenario, raw_prop, reference = current
        visible = re.sub(r"\[[^\]]+\]", "", prop).replace(".", "__")
        if (scenario != raw_scenario and not scenario.endswith(f".{raw_scenario}")) \
                or visible != raw_prop.replace(".", "__"):
            raise ValueError(f"{model}: {scenario}/{spec}/{prop}: cannot match the engine log")
        current = next(logged, None)
        suffix = "types" if raw_prop == "<structural>" else raw_prop.replace(".", "__")
        full = f"{raw_scenario}__{spec.rsplit('.', 1)[-1]}__{suffix}"
        short = f"{raw_scenario}__{suffix}"
        path = paths.pop(full, None) or paths.pop(short, None)
        job = path.stem if path else full
        message = expected.get((model, job))
        if report["actual"] in {"ToolError", "Timeout", "NotRun"}:
            error = report["error"] or report["reason"] or report["actual"]
            if message is None or not error.endswith(message):
                raise ValueError(f"{model}: {job}: Talia capture failed: {error}")
            used.add((model, job))
            print(f"{model}: {job}: Talia stopped with the expected diagnostic: {error}", flush=True)
        if not path or not reference:
            if not path and not reference and (model, job) in used:
                continue
            raise ValueError(f"{model}: {job}: no saved questions or seed-zero answers")
        if any(answer not in DEFINITIVE for answer in reference):
            raise ValueError(f"{model}: {job}: Talia's seed-zero answers are not all sat or unsat: "
                             f"{' '.join(reference)}")
        yield Session(model, job, path, tuple(reference))
    if not attempted or paths or current is not None:
        raise ValueError(f"{model}: Talia's report, engine log and saved SMT-LIB disagree")


def unused_capture_errors(expected, used):
    return [f"{model}: {job}: expected save failure did not happen; remove it from capture-errors.tsv"
            for model, job in sorted(expected.keys() - used)]


def prepare(session):
    text = session.path.read_text(encoding="utf-8")
    limits = set(SAVED_LIMIT.findall(text))
    if limits != {str(SAVE_TIMEOUT_S * 1000)}:
        raise ValueError(f"{session.model}: {session.job}: saved time limits {sorted(limits)} ms; "
                         f"expected {SAVE_TIMEOUT_S * 1000}")
    try:
        return "\0".join(smt_commands(text))
    except ValueError as error:
        raise ValueError(f"{session.model}: {session.job}: {error}") from error


def read_answers(session, seed, returncode, stdout, stderr):
    answers = [line.split("\t", 2) for line in stdout.splitlines()]
    prefix = f"{session.model}: {session.job}"
    if returncode == 3:
        number = len(answers)
        answer = answers[-1][0]
        expected = session.reference[number - 1]
        raise ValueError(f"{prefix}: question {number}, seed {seed}: {answer}; seed 0: {expected}")
    if returncode == STOPPED and answers and answers[-1][0] not in DEFINITIVE:
        return answers, True
    if returncode:
        raise ValueError(f"{prefix}: after question {len(answers)}, seed {seed}: "
                         f"replay error: {stderr.strip()}")
    if len(answers) != len(session.reference):
        question = min(len(answers), len(session.reference)) + 1
        raise ValueError(f"{prefix}: question {question}, seed {seed}: "
                         f"replay printed {len(answers)} answers; expected {len(session.reference)}")
    return answers, False


def run_child(command, text, timeout):
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, text=True) as process:
        with CHILDREN_LOCK:
            CHILDREN.add(process)
            if STOPPING.is_set():
                process.kill()
        try:
            stdout, stderr = process.communicate(text, timeout=timeout)
        except subprocess.TimeoutExpired:
            process.kill()
            process.communicate()
            raise
        finally:
            with CHILDREN_LOCK:
                CHILDREN.discard(process)
    return process.returncode, stdout, stderr


def stop_children():
    with CHILDREN_LOCK:
        STOPPING.set()
        for process in CHILDREN:
            process.kill()


def allowed_questions(exceptions, session, seed):
    return sorted(number for (model, job, number), (seeds, _) in exceptions.items()
                  if model == session.model and job == session.job and seed in seeds)


def replay(replay_binary, seed, session, text, allowed, deadline):
    reference = "".join({"sat": "s", "unsat": "u"}[answer] for answer in session.reference)
    command = [replay_binary, str(seed), str(CHECK_LIMIT_MS), reference,
               ",".join(map(str, allowed)) or "-"]
    what = f"replaying {session.model}: {session.job} at seed {seed}"
    timeout = min(CHILD_LIMIT_S, deadline.remaining(what))
    try:
        returncode, stdout, stderr = run_child(command, text, timeout)
    except subprocess.TimeoutExpired:
        deadline.remaining(what)
        raise ValueError(f"{session.model}: {session.job}: seed {seed}: "
                         f"the replay did not end within {timeout:.0f} s") from None
    return read_answers(session, seed, returncode, stdout, stderr)


def record_answers(ledger, session, seed, answers, stopped, first=1, alone=False):
    for number, (answer, ns, reason) in enumerate(answers, 1):
        if number < first and not (stopped and number == len(answers)):
            continue
        result = outcome(answer, reason)
        if stopped and number == len(answers) and result == "timeout" and not alone:
            print(f"{session.model}: {session.job}: question {number}, seed {seed}: timeout "
                  f"while other replays ran; the job is replayed alone after this seed", flush=True)
            return number
        ledger.record(session, number, seed, result, int(ns))
    return None


def given_cpus():
    """The CPUs that this process may run on (its affinity mask)."""
    try:
        return len(os.sched_getaffinity(0))
    except AttributeError:
        return os.cpu_count() or 1


def memory_budget_mib():
    """The memory that this process may use: the lower of MemAvailable and the limit of its
    cgroup, in MiB; None when neither is known."""
    limits = []
    try:
        for line in Path("/proc/meminfo").read_text().splitlines():
            if line.startswith("MemAvailable:"):
                limits.append(int(line.split()[1]) // 1024)
        group = Path("/proc/self/cgroup").read_text().strip().split("::", 1)[-1]
        folder = Path("/sys/fs/cgroup") / group.lstrip("/")
        while folder != Path("/sys/fs/cgroup").parent:
            limit = folder / "memory.max"
            if limit.is_file() and (text := limit.read_text().strip()) != "max":
                used = int((folder / "memory.current").read_text())
                limits.append((int(text) - used) // 2**20)
            folder = folder.parent
    except (OSError, ValueError):
        pass
    return min(limits) if limits else None


def capture_workers(workers, budget_mib):
    """Captures at once: at most the replay workers, and each capture may use its memory limit."""
    if budget_mib is None:
        return workers
    return max(1, min(workers, budget_mib // CAPTURE_MEMORY_MIB))


def replay_workers(cpus, budget_mib):
    """Replays at once: one for each CPU, and REPLAY_MEMORY_MIB of the budget for each. A replay
    took 43 MiB at the median, 613 MiB at the 99th percentile and 1,109 MiB at most (4,736
    questions, 2026-11-28)."""
    if budget_mib is None:
        return cpus
    return max(1, min(cpus, budget_mib // REPLAY_MEMORY_MIB))


def check_seed(seed, sessions, texts, ledger, replay_one, workers=4):
    deferred = []
    STOPPING.clear()
    with ThreadPoolExecutor(max_workers=workers) as executor:
        futures = {executor.submit(replay_one, seed, session, texts[session]): session
                   for session in sessions}
        try:
            for future in as_completed(futures):
                session = futures[future]
                if number := record_answers(ledger, session, seed, *future.result()):
                    deferred.append((session, number))
        except BaseException:
            for future in futures:
                future.cancel()
            stop_children()
            raise
    for session, number in deferred:
        answers, stopped = replay_one(seed, session, texts[session])
        record_answers(ledger, session, seed, answers, stopped, first=number, alone=True)


def outcome(answer, reason):
    if answer in DEFINITIVE:
        return answer
    detail = reason.removeprefix('(:reason-unknown "').removesuffix('")')
    return "timeout" if detail in {"timeout", "canceled"} else detail or answer


def print_slow(rows):
    print(f"Seed-dependent slow questions (slowest seed above {SLOW_MS} ms and more than "
          f"{SLOW_SPREAD} times the fastest seed; a report, not a failure): {len(rows)}", flush=True)
    for model, job, number, slow_seed, slow, fast_seed, fast in rows:
        print(f"  {model}\t{job}\tquestion {number}\tseed {slow_seed}: {slow / 1e6:.1f} ms"
              f"\tseed {fast_seed}: {fast / 1e6:.1f} ms", flush=True)


def validate(output, workers, profile="release", features=""):
    models = model_rows(table("models.tsv"))
    expected = capture_errors(table("capture-errors.tsv"))
    ledger = Ledger(exception_cases(table("exceptions.tsv")))
    deadline = Deadline(UNIT_LIMIT_S)
    directory = os.environ.get("TALIA_SEED_BIN_DIR")
    if directory is None:
        began = time.monotonic()
        talia, replay_binary = build_replay(output, deadline, profile, features)
        print(f"Build: {time.monotonic() - began:.1f} s", flush=True)
    else:
        require_seed_profile(profile, features)
        if not directory:
            raise ValueError("TALIA_SEED_BIN_DIR is empty")
        talia, replay_binary = seed_binaries(Path(directory).resolve())
        print(f"Using prepared binaries: {talia}, {replay_binary}", flush=True)
    began = time.monotonic()
    capturing = capture_workers(workers, memory_budget_mib())

    def capture_one(item):
        index, model = item
        model_used = set()
        return capture(talia, model, output / str(index), expected, model_used, deadline), model_used

    with ThreadPoolExecutor(max_workers=capturing) as executor:
        found = list(executor.map(capture_one, enumerate(models, 1)))
    all_sessions = [session for sessions_of_model, _ in found for session in sessions_of_model]
    used = set().union(*(model_used for _, model_used in found))
    print(f"Capture: {len(models)} models, {capturing} at once, "
          f"{time.monotonic() - began:.1f} s", flush=True)
    if unused := unused_capture_errors(expected, used):
        raise ValueError("\n".join(unused))
    texts = {session: prepare(session) for session in all_sessions}

    def replay_one(seed, session, text):
        allowed = allowed_questions(ledger.exceptions, session, seed)
        return replay(replay_binary, seed, session, text, allowed, deadline)

    began = time.monotonic()
    for seed in range(SEEDS):
        check_seed(seed, all_sessions, texts, ledger, replay_one, workers)
        print(f"Seed {seed}: {len(all_sessions)} jobs matched", flush=True)
    print(f"Replay: {SEEDS} seeds, {workers} workers, {time.monotonic() - began:.1f} s", flush=True)
    print_slow(ledger.slow())
    errors, notes = ledger.finish()
    for note in notes:
        print(f"Note: {note}", flush=True)
    if errors:
        raise ValueError("\n".join(errors))
    count = sum(len(session.reference) for session in all_sessions)
    print(f"Symbolic seeds: {count} questions across {len(all_sessions)} jobs at {SEEDS} seeds")


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--output", type=Path, help="keep the build helper, profiles and saved SMT")
    mode.add_argument("--prepare-dir", type=Path,
                      help="build test-fast talia and replay in a new directory for TALIA_SEED_BIN_DIR")
    parser.add_argument("--workers", type=int,
                        help="replays at once (default: the CPUs of the affinity mask, bounded "
                             "by the memory budget at REPLAY_MEMORY_MIB each)")
    parser.add_argument("--cargo-profile",
                        help="the Cargo profile of the Talia that saves the questions")
    parser.add_argument("--features",
                        help="the Cargo features of that Talia (the test runs give test-hooks, to share their build)")
    args = parser.parse_args()
    if args.cargo_profile is None:
        args.cargo_profile = "test-fast" if args.prepare_dir else "release"
    if args.features is None:
        args.features = "test-hooks" if args.prepare_dir else ""
    if args.workers is None:
        args.workers = replay_workers(given_cpus(), memory_budget_mib())
    if args.workers < 1:
        parser.error("--workers needs 1 or more")
    output = args.output.resolve() if args.output else None
    prepare_dir = args.prepare_dir.resolve() if args.prepare_dir else None
    os.chdir(ROOT)
    try:
        if prepare_dir:
            prepare_binaries(prepare_dir, args.cargo_profile, args.features)
        elif output:
            output.mkdir()
            validate(output, args.workers, args.cargo_profile, args.features)
        else:
            with tempfile.TemporaryDirectory(prefix="talia-symbolic-seeds-") as directory:
                validate(Path(directory), args.workers, args.cargo_profile, args.features)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"symbolic_seeds: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
