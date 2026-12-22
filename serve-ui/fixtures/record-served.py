#!/usr/bin/env python3
"""Records or verifies the fixtures that the workbench reads from `talia serve` routes.

Usage:
    TALIA_BIN=/path/to/talia python3 serve-ui/fixtures/record-served.py           # write the files
    TALIA_BIN=/path/to/talia python3 serve-ui/fixtures/record-served.py --check   # compare, fail on a difference

Each entry of FILES is one fixture file and how to get each of its keys from a running `talia serve` on
127.0.0.1. The server runs on one CPU, so its search has one worker and the group order and the state ids
of its answers are the same on every run. An entry whose `optional` is true is recorded and checked only
when its file exists. A case that needs a tool (TLC) is skipped when the tool is missing, and then fails only
with TALIA_REQUIRE_TOOLS=1. TALIA_SERVED_FIXTURES names another folder of fixture files, for a test of the
recorder itself.
"""
import ctypes
import ctypes.util
import json
import os
import shutil
import signal
import socket
import subprocess
import sys
import time
import urllib.error
import urllib.request

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
FIXTURES = os.environ.get("TALIA_SERVED_FIXTURES") or os.path.dirname(os.path.abspath(__file__))
TALIA = os.environ.get("TALIA_BIN") or os.path.join(ROOT, "target", "test-fast", "talia")
VIEW = "tests/fixtures/refinement-view"
GRAPH = "tests/fixtures/graph-view"
SERVED = {"graph": True, "graph_on_server": True}
START_SECONDS = 30

REFINEMENT_CASES = {
    "holds": (f"{VIEW}/lease_lock.tal", SERVED, {"instance": "spec_lock"}),
    "fails": (f"{VIEW}/lease_lock_bug.tal", SERVED, {"instance": "spec_lock"}),
    "start_fails": (f"{VIEW}/lease_lock_init.tal", SERVED, {"instance": "spec_lock"}),
    "second_clause": (f"{VIEW}/two_clauses.tal", SERVED, {"instance": "naive_lock"}),
    "counts_form": (f"{VIEW}/near_limit.tal", SERVED, {"instance": "parity"}),
    "omitted_not_run": (f"{VIEW}/lease_lock.tal", None, {"instance": "spec_lock"}),
    "omitted_not_requested": (f"{VIEW}/lease_lock.tal", {}, {"instance": "spec_lock"}),
    "omitted_too_many_states": (f"{VIEW}/over_limit.tal", SERVED, {"instance": "parity"}),
    "omitted_scenarios": (f"{VIEW}/two_specs.tal", SERVED, {"instance": "spec_lock"}),
    "omitted_indexed": ("tests/fixtures/refinement/mapped_step/indexed.tal", SERVED, {"instance": "a"}),
    "omitted_symmetric": ("tests/fixtures/refinement/symmetric_enum/concrete.tal", SERVED, {"instance": "target"}),
    "omitted_unproved_view": (f"{VIEW}/hidden_view.tal", SERVED, {"instance": "spec_lock"}),
    "omitted_report_file": (f"{VIEW}/lease_lock.tal", None, {"instance": "spec_lock", "file": True}),
    "omitted_specs": (f"{VIEW}/merged.tal", SERVED, {"instance": "spec_lock"}),
    "own_spec": (
        f"{VIEW}/merged.tal",
        {**SERVED, "property": ["spec_lock.main"]},
        {"instance": "spec_lock", "property": ["spec_lock.main"]},
    ),
    "omitted_too_many_groups": (f"{VIEW}/many_groups.tal", SERVED, {"instance": "count"}),
    "omitted_engine": (f"{VIEW}/lease_lock.tal", SERVED, {"instance": "spec_lock"}, "tlc"),
}
# error_form: the route cannot give this answer (a check that stops at a run-time error is not kept). The
# recorder keeps it as it is; the Rust test the_recorded_error_form_is_the_engine_answer
# (src/serve/refinement_engine_tests.rs) holds it equal to the engine function's answer.
REFINEMENT_KEPT = ("error_form",)

GRAPH_CASES = {
    "holds": (f"{VIEW}/lease_lock.tal", SERVED, {}),
    "bug_with_trace": (f"{VIEW}/lease_lock_bug.tal", SERVED, {}),
    "lasso": ("tests/fixtures/liveness/array_lasso.tal", SERVED, {}),
    "reduced_symmetric": ("tests/fixtures/stop-verdict/m07_symmetry.tal", SERVED, {}),
    "reduced_view": (f"{VIEW}/hidden_view.tal", SERVED, {}),
    "omitted_too_large": (f"{VIEW}/near_limit.tal", SERVED, {}),
    "omitted_specs": (f"{VIEW}/merged.tal", SERVED, {}),
    "omitted_not_run": (f"{VIEW}/lease_lock.tal", None, {}),
    "step_invariant": (f"{GRAPH}/step_jump.tal", SERVED, {}),
    "step_to_a_stopped_state": (f"{GRAPH}/step_jump_stopped.tal", SERVED, {}),
    "live_column": (f"{GRAPH}/live.tal", SERVED, {}),
    "diehard": ("examples/public/ports/DieHard/model.tal", {**SERVED, "scenario": ["main"]}, {"scenario": ["main"]}),
}

# view-tags.recorded.json: the model of `GET /api/model` (the `talia view` model) of each key, from the folder of
# its model, so that `files` keeps the names that the page shows. The answer is the program's for the model in the
# repository: a copy of a model kept elsewhere, in another layout, gives other source offsets.
VIEW_TAGS = {
    "lease_lock": "tests/fixtures/view-tags/lease/lease_lock.tal",
    "bool_flag": "tests/fixtures/view-tags/bool-flag.tal",
    "slots": "tests/fixtures/view-tags/slots.tal",
    "h03_mapkey": "tests/fixtures/view-tags/promise/h03_mapkey.tal",
    "type_ok": "tests/fixtures/repeated-work/type-ok.tal",
    "top": "tests/fixtures/view-tags/qualified/top.tal",
}
# view-lease-lock-bug.check.json: the answer of `POST /api/check` with the graph kept on the server.
VIEW_CHECK_MODEL = f"{VIEW}/lease_lock_bug.tal"

# The model answers of `GET /api/model`, each from the folder of its model so that `sources` keeps the name
# that the page shows. Hand-made, with no model in the repository: long_trace and loops (made up, see
# serve-ui/README.md), jugs_fault, large_fails, large_passes and multi.
MODELS = {
    "tickets": "site/lib/docs-models/tickets.tal",
    "tickets_fixed": "site/lib/docs-models/tickets_fixed.tal",
    "two_phase": "examples/public/ports/transaction_commit/two_phase.tal",
    "diehard": "examples/public/ports/DieHard/model.tal",
    "detector_chan96": "examples/public/ports/detector_chan96/model.tal",
    "diskpaxos": "examples/public/ports/diskpaxos/model.tal",
    "majority": "examples/public/ports/Majority/model.tal",
    "slush": "examples/public/ports/SlushProtocol/model.tal",
    "spanning": "examples/public/ports/spanning/model.tal",
    "tcp": "examples/public/ports/tcp/model.tal",
}
# tcp and diehard were recorded with the path from the repository root, the others from their folder.
FROM_ROOT = {"tcp", "diehard"}

# The check files: the answers of `POST /api/check` of models of MODELS, with the request of each. The other
# check files stay saved by hand: tickets and two_phase keep the old graph form that grid.test.ts reads; spanning
# holds one graph for each scenario and tcp the jobs of two runs, which no one answer of the server gives.
CHECKS = {
    "diehard": {"graph": True},
    "tickets_fixed": {"graph": True},
    "majority": {"graph": True},
}


try:
    PRCTL = ctypes.CDLL(ctypes.util.find_library("c") or None, use_errno=True).prctl
except (OSError, AttributeError):
    PRCTL = None
PR_SET_PDEATHSIG = 1


def child_setup(cpu):
    """In the server's process before it runs: one CPU, and a kill when this script dies (Linux prctl).
    Without prctl the server still runs; then only a script that is killed with SIGKILL can leave it behind."""
    os.sched_setaffinity(0, {cpu})
    if PRCTL is not None:
        PRCTL(PR_SET_PDEATHSIG, signal.SIGKILL, 0, 0, 0)


class Server:
    def __init__(self, model, engine=None, cwd=ROOT):
        with socket.socket() as probe:
            probe.bind(("127.0.0.1", 0))
            self.port = max(probe.getsockname()[1], 20001)
        while not self._free(self.port):
            self.port += 1
        cpu = min(os.sched_getaffinity(0))
        arguments = [TALIA, "serve", model, "--port", str(self.port)]
        if engine:
            arguments += ["--engine", engine]
        self.process = subprocess.Popen(
            arguments,
            cwd=cwd,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            preexec_fn=lambda: child_setup(cpu),
        )
        deadline = time.monotonic() + START_SECONDS
        try:
            while True:
                try:
                    self.get("/api/model")
                    return
                except OSError:
                    if self.process.poll() is not None or time.monotonic() > deadline:
                        raise SystemExit(f"talia serve {model} did not answer GET /api/model in {START_SECONDS} s")
                    time.sleep(0.05)
        except BaseException:
            self.close()
            raise

    @staticmethod
    def _free(port):
        with socket.socket() as probe:
            try:
                probe.bind(("127.0.0.1", port))
                return True
            except OSError:
                return False

    def get(self, path):
        with urllib.request.urlopen(f"http://127.0.0.1:{self.port}{path}", timeout=60) as response:
            return json.loads(response.read())

    def post(self, path, body):
        request = urllib.request.Request(
            f"http://127.0.0.1:{self.port}{path}",
            data=json.dumps(body).encode(),
            headers={"Content-Type": "application/json", "Origin": f"http://127.0.0.1:{self.port}"},
            method="POST",
        )
        try:
            with urllib.request.urlopen(request, timeout=300) as response:
                return response.status, json.loads(response.read())
        except urllib.error.HTTPError as error:
            return error.code, json.loads(error.read())

    def close(self):
        self.process.terminate()
        try:
            self.process.wait(10)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()


def tool_missing(engine):
    return engine == "tlc" and not (os.environ.get("TALIA_JAVA") or shutil.which("java"))


def graph_job(job):
    return {key: job.get(key) for key in ("property", "scenario", "actual", "trace")}


def check_record(server, check, job_form):
    status, report = server.post("/api/check", check)
    return report, {
        "status": status,
        "run": report.get("run"),
        "graph_kept": report.get("graph_kept"),
        "graph_omitted": report.get("graph_omitted"),
        "jobs": [job_form(job) for job in report["jobs"]],
    }


def route_case(path, case, job_form):
    model, check, request = case[:3]
    engine = case[3] if len(case) > 3 else None
    server = Server(model, engine)
    try:
        record = {"model": model}
        if path == "/api/refinement":
            record["refines"] = server.get("/api/model")["refines"]
        body = dict(request)
        if check is not None:
            report, record["check"] = check_record(server, check, job_form)
            if report.get("run") is not None:
                body["run"] = report["run"]
        if engine:
            record["engine"] = engine
        record["request"] = body
        record["status"], record["answer"] = server.post(path, body)
        return record
    finally:
        server.close()


def refinement_file(current):
    out = {}
    for key, case in REFINEMENT_CASES.items():
        engine = case[3] if len(case) > 3 else None
        if tool_missing(engine):
            SKIPPED.append(f"refinement.recorded.json {key}: {engine} is not installed")
            if key in current:
                out[key] = current[key]
            continue
        out[key] = route_case("/api/refinement", case, lambda job: [job["property"], job["scenario"], job["actual"]])
    for key in REFINEMENT_KEPT:
        if key in current:
            out[key] = current[key]
    return dict(sorted(out.items()))


def graph_file(current):
    return {key: route_case("/api/graph", case, graph_job) for key, case in GRAPH_CASES.items()}


def served_from_folder(path):
    folder, file = os.path.split(os.path.join(ROOT, path))
    return Server(file, cwd=folder)


def view_tags_file(current):
    out = {}
    for key, path in VIEW_TAGS.items():
        server = served_from_folder(path)
        try:
            out[key] = server.get("/api/model")["model"]
        finally:
            server.close()
    return out


def view_check_file(current):
    server = Server(VIEW_CHECK_MODEL)
    try:
        return check_record(server, SERVED, graph_job)[1]
    finally:
        server.close()


def check_file(name):
    def make(current):
        path = MODELS[name]
        server = Server(path) if name in FROM_ROOT else served_from_folder(path)
        try:
            status, answer = server.post("/api/check", CHECKS[name])
        finally:
            server.close()
        if status != 200:
            raise SystemExit(f"POST /api/check of {path} answered {status}: {answer}")
        return answer

    return make


def model_file(name):
    def make(current):
        path = MODELS[name]
        server = Server(path) if name in FROM_ROOT else served_from_folder(path)
        try:
            return server.get("/api/model")
        finally:
            server.close()

    return make


FILES = [
    ("refinement.recorded.json", refinement_file, False, 2),
    ("graph.recorded.json", graph_file, True, 2),
    ("view-tags.recorded.json", view_tags_file, True, 2),
    ("view-lease-lock-bug.check.json", view_check_file, True, 2),
    *[(f"{name}.model.json", model_file(name), False, None) for name in MODELS],
    *[(f"{name}.check.json", check_file(name), False, None) for name in CHECKS],
]
SKIPPED = []
SHOWN = 10
# Made and checked by record-actuals.py.
RECORDED_ELSEWHERE = {"actuals.recorded.json", "runs.recorded.json"}


def layout(value, indent=0, prefix=0, width=110):
    """JSON in the layout of the hand-made files: a list or an object on one line when its line fits in `width`
    (`prefix` is the length of the key before it on its line, with the comma after it)."""
    flat = inline(value)
    if indent + prefix + len(flat) + 1 <= width or not isinstance(value, (dict, list)) or not value:
        return flat
    inner = " " * (indent + 2)
    if isinstance(value, dict):
        items = [f"{inner}{json.dumps(key)}: {layout(item, indent + 2, len(json.dumps(key)) + 2, width)}"
                 for key, item in value.items()]
        return "{\n" + ",\n".join(items) + "\n" + " " * indent + "}"
    items = [inner + layout(item, indent + 2, 0, width) for item in value]
    return "[\n" + ",\n".join(items) + "\n" + " " * indent + "]"


def inline(value):
    if isinstance(value, dict):
        return "{ " + ", ".join(f"{json.dumps(key)}: {inline(item)}" for key, item in value.items()) + " }" if value else "{}"
    if isinstance(value, list):
        return "[" + ", ".join(inline(item) for item in value) + "]"
    return json.dumps(value)


def differences(old, new, path="", found=None):
    """Every difference of the file (`old`) from the program (`new`), as one line each."""
    found = [] if found is None else found
    if isinstance(old, dict) and isinstance(new, dict):
        for key in sorted(set(old) | set(new), key=str):
            if key not in old:
                found.append(f"{path}/{key}: not in the file, the program gives it")
            elif key not in new:
                found.append(f"{path}/{key}: in the file, the program does not give it")
            else:
                differences(old[key], new[key], f"{path}/{key}", found)
    elif isinstance(old, list) and isinstance(new, list):
        if len(old) != len(new):
            found.append(f"{path}: {len(old)} items in the file, {len(new)} from the program")
        else:
            for index, (a, b) in enumerate(zip(old, new)):
                differences(a, b, f"{path}[{index}]", found)
    elif old != new:
        found.append(f"{path}: the file has {json.dumps(old)[:120]}, the program gives {json.dumps(new)[:120]}")
    return found


def main():
    if not os.path.isfile(TALIA):
        sys.exit(f"Talia binary not found at {TALIA}; set TALIA_BIN.")
    checking = "--check" in sys.argv[1:]
    stale = []
    started = time.monotonic()
    for name, make, optional, indent in FILES:
        target = os.path.join(FIXTURES, name)
        exists = os.path.exists(target)
        if optional and not exists:
            continue
        current = json.load(open(target, encoding="utf-8")) if exists else {}
        made = make(current)
        if checking:
            found = differences(current, made) if exists else [": the file does not exist"]
            stale += [f"{name} {line}" for line in found[:SHOWN]]
            if len(found) > SHOWN:
                stale.append(f"{name}: {len(found) - SHOWN} more differences")
            continue
        with open(target, "w", encoding="utf-8") as out:
            if indent:
                out.write(layout(made) + "\n")
            else:
                out.write(json.dumps(made, separators=(",", ":")) + "\n")
    for line in SKIPPED:
        print(f"not checked: {line}")
    recorded = {name for name, *_ in FILES} | RECORDED_ELSEWHERE
    hand = sorted(name for name in os.listdir(FIXTURES) if name.endswith(".json") and name not in recorded)
    print(f"saved by hand, not checked: {', '.join(hand)}")
    if SKIPPED and os.environ.get("TALIA_REQUIRE_TOOLS") == "1":
        stale.append("a case needs a tool that is not installed (TALIA_REQUIRE_TOOLS=1)")
    seconds = time.monotonic() - started
    if stale:
        sys.exit(
            "stale fixtures of talia serve:\n  " + "\n  ".join(stale)
            + f"\nregenerate with:\n  TALIA_BIN={TALIA} python3 serve-ui/fixtures/record-served.py"
        )
    verb = "fresh" if checking else "written"
    print(f"served fixtures {verb} ({len(FILES)} entries) in {seconds:.1f} s")


if __name__ == "__main__":
    main()
