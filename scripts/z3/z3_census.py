#!/usr/bin/env python3
"""The Z3 census: every model of the repository on native and on Z3, compared job by job.

Run it after each change of src/symbolic/ (tests/README.md, "The Z3 census"):

    python3 scripts/z3/z3_census.py all --out target/z3-census
    python3 scripts/z3/z3_census.py all --out target/z3-census-new --against target/z3-census

Phases (each resumable: a model with a result is not run again; a batch stops
starting models at --deadline minutes, so run the phase again to go on):
  list      the models: every .tal under examples/ and tests/fixtures/, and the
            main.tal of each tests/generated/reference/ model
  native    `talia check` on native, per model
  z3        `talia check --engine symbolic --length L`, per model that has native
            jobs; L = max(2, min(--max-length, longest native trace + 1)): a lasso
            of k native steps needs a length of k + 1 on Z3
  classify  one class per job (below), to classes.tsv and summary.txt
  recheck   the jobs of the WRONG classes 1, 1r, 2, 3 again, each alone
            (--property, --scenario) on native and on Z3 at --max-length
  diff      with --against DIR: each job whose class or Z3 answer changed
  all       the phases in this order

Classes (per job; native against Z3):
  1   native Counterexample within L, Z3 BoundedHolds      WRONG (false hold)
  1r  native Witness within L, Z3 BoundedUnreachable        WRONG
  2   native ToolError, Z3 BoundedHolds                     WRONG (missed error)
  3   native Holds or Unreachable, Z3 Counterexample, Witness or ToolError  WRONG
  4   both an error, another text or place
  5   Z3 refuses ("not supported")
  6   Z3 timeout, unknown or stopped at a limit
  7   agree
  D   native Deadlock, Z3 no deadlock: decided (Z3 reports no deadlock)
  V   native under a view that is not safe: Z3 checks without the view
  S   after recheck: the job alone holds on native; its error came from another job
      of the shared native search: decided
  L   the native trace is longer than L
  N   native did not decide (timeout, memory limit, not checked)
  R   to review by hand
  K   after recheck: a known, documented difference (KNOWN in this script)
Each run has a time limit (--native-timeout, --z3-timeout, plus 10 s for the
process) and a memory limit (--memory-limit, passed to talia).
"""
import argparse, collections, glob, json, os, signal, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

WRONG = ("1", "1r", "2", "3")
# Known and documented differences: class K after recheck, with the reason.
KNOWN = {
    "tests/fixtures/contracts/view_division.tal": "Z3 never evaluates the view",
}


def flat(path):
    return path.replace("/", "__")


def load(path):
    try:
        raw = open(path).read()
        return json.loads(raw[raw.index("{"):])
    except (OSError, ValueError):
        return None


def steps(job):
    trace = job.get("trace")
    if isinstance(trace, dict) and isinstance(trace.get("steps"), list):
        return len(trace["steps"]) - 1, trace.get("end") is not None
    return None, False


def error_of(job):
    error = job.get("error")
    return error if isinstance(error, str) else json.dumps(error) if error else ""


def run(cmd, out, limit):
    """Runs cmd with stdout to out.json, stderr to out.err, the code and command to out.rc."""
    with open(out + ".json", "w") as stdout, open(out + ".err", "w") as stderr:
        process = subprocess.Popen(cmd, stdout=stdout, stderr=stderr, start_new_session=True)
        try:
            rc = process.wait(timeout=limit)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            rc = 124
    with open(out + ".rc", "w") as handle:
        handle.write(f"{rc}\n{' '.join(cmd)}\n")


def models(args):
    lines = open(os.path.join(args.out, "files.txt"))
    return [line.strip() for line in lines if line.strip() and args.filter in line]


def phase_list(args):
    files = sorted(glob.glob("examples/**/*.tal", recursive=True))
    files += sorted(glob.glob("tests/fixtures/**/*.tal", recursive=True))
    files += sorted(glob.glob("tests/generated/reference/*/main.tal"))
    with open(os.path.join(args.out, "files.txt"), "w") as handle:
        handle.write("".join(f + "\n" for f in files))
    print(f"list: {len(files)} models")


def length_for(args, model):
    data = load(os.path.join(args.out, "native", flat(model) + ".json"))
    longest = 0
    for job in (data or {}).get("jobs", []):
        k, _ = steps(job)
        if k is not None:
            longest = max(longest, k)
    return max(2, min(args.max_length, longest + 1))


def phase_engine(args, phase):
    folder = os.path.join(args.out, phase)
    os.makedirs(folder, exist_ok=True)
    deadline = time.time() + args.deadline * 60

    def one(model):
        out = os.path.join(folder, flat(model))
        if os.path.exists(out + ".rc"):
            return "skip"
        if time.time() > deadline:
            return "late"
        memory = ["--memory-limit", str(args.memory_limit)]
        if phase == "native":
            cmd = [args.talia, "check", model, "--json", "--timeout", str(args.native_timeout),
                   "--workers", "2"] + memory
            limit = args.native_timeout + 10
        else:
            native = load(os.path.join(args.out, "native", flat(model) + ".json"))
            if not native or not native.get("jobs"):
                return "no native jobs"
            cmd = [args.talia, "check", model, "--json", "--engine", "symbolic", "--length",
                   str(length_for(args, model)), "--timeout", str(args.z3_timeout)] + memory
            limit = args.z3_timeout + 10
        run(cmd, out, limit)
        return "run"

    with ThreadPoolExecutor(args.parallel) as pool:
        results = list(pool.map(one, models(args)))
    print(phase, dict(collections.Counter(results)))


def classify(n, z, length, view_warning):
    na, za = n["actual"], z["actual"]
    nk, _ = steps(n)
    nerr, zerr = error_of(n), error_of(z)
    if na in ("NotChecked", "NotRun") and n.get("reason") == "not selected":
        return "skip"
    if za == "ToolError" and "not supported" in zerr:
        return "5"
    if "interrupted" in zerr or "memory limit" in zerr:
        return "6"
    if na == "ToolError" and ("memory limit" in nerr or "interrupted" in nerr):
        return "N"
    if (na == "ToolError" and "is not safe" in nerr) or (na == "Holds" and view_warning):
        return "V"
    if na == "Deadlock" and za in ("BoundedHolds", "Holds"):
        return "D"
    if za in ("Timeout", "Unknown", "NotChecked", "NotRun") or "incomplete" in zerr \
            or "timeout" in zerr.lower():
        return "6"
    if na in ("Timeout", "NotChecked", "NotRun"):
        return "N"
    if na in ("Counterexample", "Witness"):
        if nk is not None and nk + 1 > length:
            return "L"
        if za == na:
            return "7"
        if za in ("BoundedHolds", "Holds"):
            return "1"
        if za in ("BoundedUnreachable", "Unreachable"):
            return "1r"
        return "R"
    if na == "ToolError":
        if za == "ToolError":
            return "7" if nerr == zerr else "4"
        if za in ("BoundedHolds", "Holds", "BoundedUnreachable"):
            return "2"
        return "R"
    if na in ("Holds", "Unreachable"):
        if za in ("BoundedHolds", "Holds", "BoundedUnreachable", "Unreachable"):
            return "7"
        if za in ("Counterexample", "ToolError", "Witness", "Deadlock"):
            return "3"
    if na == "Deadlock" and za == "Deadlock":
        return "7"
    return "R"


def phase_classify(args):
    per_class, per_model = collections.Counter(), collections.Counter()
    rows = []
    for rc_path in sorted(glob.glob(os.path.join(args.out, "native", "*.rc"))):
        name = os.path.basename(rc_path)[:-3]
        model = name.replace("__", "/")
        native = load(os.path.join(args.out, "native", name + ".json"))
        if not native or not native.get("jobs"):
            per_model["no native jobs"] += 1
            continue
        z_base = os.path.join(args.out, "z3", name)
        if not os.path.exists(z_base + ".rc"):
            per_model["z3 not run"] += 1
            continue
        rc_line = open(z_base + ".rc").read().split("\n")
        length = int(rc_line[1].split("--length ")[1].split()[0])
        z3 = load(z_base + ".json")
        zjobs = {}
        if z3 and z3.get("jobs"):
            per_model["compared"] += 1
            zjobs = {(j["scenario"], j["spec"], j["property"]): j for j in z3["jobs"]}
        else:
            per_model["z3 gave no report"] += 1
        view = any(w.get("kind") == "view_hides_state" for w in native.get("warnings", []))
        for job in native["jobs"]:
            key = (job["scenario"], job["spec"], job["property"])
            zjob = zjobs.get(key)
            if zjob is None:
                err = open(z_base + ".err").read().strip().replace("\n", " | ")[-200:]
                cls = "6" if rc_line[0] == "124" else "5" if "not supported" in err else "R"
                za, zerr = "-", err
            else:
                cls = classify(job, zjob, length, view)
                za, zerr = zjob["actual"], error_of(zjob)
            if cls == "skip":
                continue
            per_class[cls] += 1
            rows.append([cls, model, "/".join(map(str, key)), job["actual"], za, f"L={length}",
                         error_of(job)[:200], zerr[:200]])
    with open(os.path.join(args.out, "classes.tsv"), "w") as handle:
        handle.write("".join("\t".join(r) + "\n" for r in rows))
    summary = f"models: {dict(per_model)}\njobs per class: {dict(sorted(per_class.items()))}\n"
    open(os.path.join(args.out, "summary.txt"), "w").write(summary)
    print(summary, end="")


def phase_recheck(args):
    path = os.path.join(args.out, "classes.tsv")
    rows = [line.rstrip("\n").split("\t") for line in open(path)]
    todo = [r for r in rows if r[0] in WRONG]
    folder = os.path.join(args.out, "recheck")
    os.makedirs(folder, exist_ok=True)

    def alone(row):
        model, (scenario, spec, prop) = row[1], row[2].split("/", 2)
        select = ["--property", prop, "--scenario", scenario]
        out = os.path.join(folder, flat(model) + "__" + flat(prop).replace("<", "").replace(">", ""))
        memory = ["--memory-limit", str(args.memory_limit)]
        run([args.talia, "check", model, "--json", "--timeout", str(args.native_timeout),
             "--workers", "2"] + select + memory, out + ".native", args.native_timeout + 10)
        run([args.talia, "check", model, "--json", "--engine", "symbolic", "--length",
             str(args.max_length), "--timeout", str(args.z3_timeout)] + select + memory,
            out + ".z3", args.z3_timeout + 10)
        answers = []
        for engine in ("native", "z3"):
            data = load(out + f".{engine}.json") or {}
            job = next((j for j in data.get("jobs", []) if j["property"] == prop
                        and j["scenario"] == scenario), None)
            answers.append(job)
        n, z = answers
        if n is None or z is None:
            return row + ["R", "no job alone"]
        if n["actual"] == "Holds" and row[3] != "Holds":
            return row + ["S" if z["actual"] in ("BoundedHolds", "Holds") else "3",
                          f"alone: native {n['actual']}, Z3 {z['actual']}"]
        if model in KNOWN:
            return row + ["K", KNOWN[model]]
        return row + [classify(n, z, args.max_length, False),
                      f"alone: native {n['actual']}, Z3 {z['actual']} {error_of(z)[:120]}"]

    with ThreadPoolExecutor(args.parallel) as pool:
        results = list(pool.map(alone, todo))
    with open(os.path.join(args.out, "recheck.tsv"), "w") as handle:
        handle.write("".join("\t".join(r) + "\n" for r in results))
    final = collections.Counter(r[-2] for r in results)
    print(f"recheck: {len(todo)} jobs; after: {dict(final)}")
    for r in results:
        if r[-2] in WRONG:
            print("WRONG", "\t".join(r))


def phase_diff(args):
    if not args.against:
        print("diff: no --against folder")
        return

    def table(folder):
        rows = {}
        path = os.path.join(folder, "classes.tsv")
        for line in open(path) if os.path.exists(path) else []:
            r = line.rstrip("\n").split("\t") + [""] * 8
            rows[(r[1], r[2])] = (r[0], r[4], r[7])
        return rows

    old, new = table(args.against), table(args.out)
    changed = 0
    for key in sorted(set(old) | set(new)):
        a, b = old.get(key), new.get(key)
        if a is None or b is None or a[0] != b[0] or a[1] != b[1]:
            changed += 1
            print(f"{key[0]}\t{key[1]}\t{a}\t->\t{b}")
    print(f"diff: {changed} jobs changed of {len(set(old) | set(new))}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("phases", nargs="+",
                        choices=["list", "native", "z3", "classify", "recheck", "diff", "all"])
    parser.add_argument("--talia", default="target/release/talia")
    parser.add_argument("--out", default="target/z3-census")
    parser.add_argument("--against", help="an earlier --out folder, for diff")
    parser.add_argument("--parallel", type=int, default=8)
    parser.add_argument("--native-timeout", type=int, default=20)
    parser.add_argument("--z3-timeout", type=int, default=60)
    parser.add_argument("--memory-limit", type=int, default=4000, help="MB, per run")
    parser.add_argument("--max-length", type=int, default=12)
    parser.add_argument("--filter", default="", help="only the models whose path holds this text")
    parser.add_argument("--deadline", type=float, default=27, help="minutes per phase")
    args = parser.parse_args()
    os.makedirs(args.out, exist_ok=True)
    phases = ["list", "native", "z3", "classify", "recheck", "diff"] if "all" in args.phases \
        else args.phases
    for phase in phases:
        if phase == "list":
            if not os.path.exists(os.path.join(args.out, "files.txt")):
                phase_list(args)
        elif phase in ("native", "z3"):
            phase_engine(args, phase)
        elif phase == "classify":
            phase_classify(args)
        elif phase == "recheck":
            phase_recheck(args)
        else:
            phase_diff(args)


if __name__ == "__main__":
    sys.exit(main())
