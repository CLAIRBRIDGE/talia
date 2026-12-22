import contextlib
import importlib.util
import io
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


RUNNER = Path(__file__).resolve().parents[1] / "symbolic-seeds" / "run.py"
SPEC = importlib.util.spec_from_file_location("symbolic_seeds_run", RUNNER)
run = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(run)

SESSION = run.Session("m.tal", "main__p", Path("main__p.smt2"), ("unsat", "sat", "unsat"))
MS = 1_000_000


def row(seeds, question="3", outcome="timeout", reason="a quantifier over a finite set: a reason."):
    return {"Model": "m.tal", "Job": "main__p", "Question": question, "Seeds": seeds,
            "Outcome": outcome, "Reason": reason}


def ledger(*rows):
    return run.Ledger(run.exception_cases(list(rows)))


def quiet(function, *args, **kwargs):
    with contextlib.redirect_stdout(io.StringIO()):
        return function(*args, **kwargs)


def emulate(outcomes, allowed):
    answers = []
    for number, result in enumerate(outcomes, 1):
        if result in run.DEFINITIVE:
            answers.append([result, "1000", ""])
            continue
        answers.append(["unknown", "1000", f'(:reason-unknown "{result}")'])
        if number not in allowed:
            return answers, True
    return answers, False


def fake_replay(book, plans, calls):
    def replay_one(seed, session, text):
        calls.append((seed, session.job))
        outcomes = plans(seed, session, sum(call == (seed, session.job) for call in calls))
        return emulate(outcomes, run.allowed_questions(book.exceptions, session, seed))
    return replay_one


def sleeper(folder):
    path = Path(folder) / "replay"
    path.write_text("#!/bin/sh\nexec sleep 30\n", encoding="utf-8")
    path.chmod(0o755)
    return path


class SymbolicSeedRunner(unittest.TestCase):
    def setUp(self):
        run.STOPPING.clear()

    def test_prepare_builds_both_programs_once_and_never_overwrites(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            output = root / "seed"
            cli = root / "cargo-talia"
            cli.write_bytes(b"cli")
            cli.chmod(0o755)

            def build(directory, deadline, profile, features):
                self.assertEqual((profile, features), ("test-fast", "test-hooks"))
                return cli, sleeper(directory)

            with patch.object(run, "build_replay", side_effect=build) as build_mock, \
                    patch.object(run, "validate") as validate, patch.object(run.os, "chdir"), \
                    patch("sys.argv", ["run.py", "--prepare-dir", str(output)]):
                self.assertEqual(run.main(), 0)
                with self.assertRaises(FileExistsError):
                    run.prepare_binaries(output, "test-fast", "test-hooks")
                build_mock.assert_called_once()
                validate.assert_not_called()
            self.assertEqual((output / "talia").read_bytes(), b"cli")
            self.assertEqual(run.seed_binaries(output), (output / "talia", output / "replay"))

    def test_prepared_programs_still_capture_and_check_every_seed(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            sleeper(root).rename(root / "talia")
            sleeper(root)
            with patch.dict(os.environ, TALIA_SEED_BIN_DIR=str(root)), \
                    patch.object(run, "build_replay") as build, \
                    patch.object(run, "table", side_effect=[[{}], [], []]), \
                    patch.object(run, "capture", return_value=[SESSION]) as capture, \
                    patch.object(run, "prepare", return_value=""), \
                    patch.object(run, "replay", return_value=emulate(SESSION.reference, [])) as replay:
                quiet(run.validate, root, 1, "test-fast", "test-hooks")
                build.assert_not_called()
                self.assertEqual(capture.call_args.args[0], root / "talia")
                self.assertEqual([call.args[:2] for call in replay.call_args_list],
                                 [(root / "replay", seed) for seed in range(run.SEEDS)])

    def test_incompatible_or_incomplete_programs_never_fall_back_to_building(self):
        with tempfile.TemporaryDirectory() as folder, patch.dict(os.environ, TALIA_SEED_BIN_DIR=folder), \
                patch.object(run, "build_replay") as build:
            root = Path(folder)
            for profile, features in [("release-hooks", "test-hooks"), ("test-fast", "")]:
                with self.assertRaisesRegex(ValueError, "test-fast.*test-hooks"):
                    run.validate(root, 1, profile, features)
            for name in ("talia", "replay"):
                path = root / name
                for state in ("missing", "not executable"):
                    if state == "not executable":
                        path.write_bytes(b"stub")
                        path.chmod(0o644)
                    with self.assertRaisesRegex(ValueError, f"executable file at .*/{name}$"):
                        run.validate(root, 1, "test-fast", "test-hooks")
                path.chmod(0o755)
            build.assert_not_called()

    def test_a_reversed_answer_fails_with_model_job_question_and_seed(self):
        with self.assertRaisesRegex(ValueError, r"m\.tal: main__p: question 2, seed 7: unsat; seed 0: sat"):
            run.read_answers(SESSION, 7, 3, "unsat\t5\t\nunsat\t5\t\n", "")

    def test_a_short_replay_fails(self):
        with self.assertRaisesRegex(ValueError, "question 2, seed 1: replay printed 1 answers; expected 3"):
            run.read_answers(SESSION, 1, 0, "unsat\t5\t\n", "")

    def test_an_unlisted_non_answer_fails(self):
        with self.assertRaisesRegex(ValueError, "question 1, seed 4: timeout; expected unsat$"):
            ledger().record(SESSION, 1, 4, "timeout", 30_000 * MS)

    def test_a_non_answer_at_a_seed_that_is_not_listed_fails(self):
        with self.assertRaisesRegex(ValueError, "seed 5: timeout; expected unsat .the question is listed"):
            ledger(row("8,11")).record(SESSION, 3, 5, "timeout", 30_000 * MS)

    def test_a_listed_non_answer_with_another_outcome_fails(self):
        with self.assertRaisesRegex(ValueError, "seed 8: .incomplete quantifiers.; expected timeout"):
            ledger(row("8,11")).record(SESSION, 3, 8, "(incomplete quantifiers)", MS)

    def test_a_listed_question_that_answers_at_every_seed_fails(self):
        book = ledger(row("8,11"))
        for seed in range(run.SEEDS):
            book.record(SESSION, 3, seed, "unsat", MS)
        errors, notes = book.finish()
        self.assertEqual(errors, ["m.tal: main__p: question 3: listed exception, "
                                  "but the question answered at every seed"])
        self.assertEqual(len(notes), 2)

    def test_a_listed_question_that_is_not_replayed_fails(self):
        errors, _ = ledger(row("8")).finish()
        self.assertEqual(errors, ["m.tal: main__p: question 3: listed exception, "
                                  "but the question was not replayed"])

    def test_a_listed_seed_that_answers_is_a_note_when_another_listed_seed_stops(self):
        book = ledger(row("8,11"))
        for seed in range(run.SEEDS):
            result = "timeout" if seed == 11 else "unsat"
            quiet(book.record, SESSION, 3, seed, result, MS)
        errors, notes = book.finish()
        self.assertEqual(errors, [])
        self.assertEqual(notes, ["m.tal: main__p: question 3: listed seed 8 answered in this run"])

    def test_seed_zero_and_bad_rows_cannot_be_listed(self):
        for bad in (row("0"), row("0,3"), row(str(run.SEEDS)), row("3,3"), row("3", reason=" "),
                    row("3", outcome="")):
            with self.assertRaisesRegex(ValueError, "invalid or duplicate exception"):
                run.exception_cases([bad])
        with self.assertRaisesRegex(ValueError, "invalid or duplicate exception"):
            run.exception_cases([row("3"), row("4")])

    def test_denied_io_sampling_still_checks_the_child_and_report(self):
        model = {"Model": "m.tal", "Length": "2", "Options": ""}
        read = Path.read_text

        def deny_sample(path, *args, **kwargs):
            if path.name == "io":
                raise PermissionError
            return read(path, *args, **kwargs)

        with tempfile.TemporaryDirectory() as directory, patch.object(Path, "read_text", deny_sample):
            root = Path(directory)
            child = root / "checker"
            child.write_text("#!/bin/sh\necho '{\"jobs\":[]}'\n")
            child.chmod(0o755)
            with patch.object(run, "sessions", return_value=[SESSION]) as sessions:
                self.assertEqual(run.capture(child, model, root / "ok", {}, set(), run.Deadline(5)), [SESSION])
                sessions.assert_called_once_with("m.tal", [], root / "ok", {}, set())
            self.assertIn("permission denied", (root / "ok" / "io.log").read_text())
            child.write_text("#!/bin/sh\nexit 2\n")
            with self.assertRaisesRegex(ValueError, "Talia exited 2"):
                run.capture(child, model, root / "bad", {}, set(), run.Deadline(5))

    def test_an_empty_model_list_fails(self):
        with self.assertRaisesRegex(ValueError, "models.tsv lists no model"):
            run.model_rows([])

    def test_an_expected_save_failure_that_does_not_happen_fails(self):
        expected = run.capture_errors([
            {"Model": "a.tal", "Job": "a__types", "Message": "refused", "Reason": "A reason."},
            {"Model": "b.tal", "Job": "b__types", "Message": "refused", "Reason": "A reason."},
        ])
        self.assertEqual(run.unused_capture_errors(expected, {("a.tal", "a__types")}),
                         ["b.tal: b__types: expected save failure did not happen; "
                          "remove it from capture-errors.tsv"])
        with self.assertRaisesRegex(ValueError, "invalid or duplicate expected save failure"):
            run.capture_errors([{"Model": "a.tal", "Job": "j", "Message": "m", "Reason": ""}])

    def test_slow_questions_need_both_thresholds(self):
        book = ledger()
        quiet(book.record, SESSION, 1, 0, "unsat", 4 * MS)
        quiet(book.record, SESSION, 1, 5, "unsat", 8_000 * MS)
        quiet(book.record, SESSION, 2, 0, "sat", 20 * MS)
        quiet(book.record, SESSION, 2, 5, "sat", 1_900 * MS)
        quiet(book.record, SESSION, 3, 0, "unsat", 1 * MS)
        quiet(book.record, SESSION, 3, 5, "unsat", 900 * MS)
        self.assertEqual(book.slow(), [("m.tal", "main__p", 1, 5, 8_000 * MS, 0, 4 * MS)])

    def test_a_stopped_replay_returns_its_answers_up_to_the_stop(self):
        stdout = 'unsat\t5\t\nunknown\t5\t(:reason-unknown "timeout")\n'
        answers, stopped = run.read_answers(SESSION, 2, run.STOPPED, stdout, "")
        self.assertTrue(stopped)
        self.assertEqual(len(answers), 2)

    def test_a_job_where_every_question_stops_ends_after_the_first_confirmed_stop(self):
        book = ledger()
        calls = []
        replay_one = fake_replay(book, lambda seed, session, call: ["timeout"] * 3, calls)
        with self.assertRaisesRegex(ValueError, r"main__p: question 1, seed 2: timeout; expected unsat$"):
            quiet(run.check_seed, 2, [SESSION], {SESSION: ""}, book, replay_one)
        self.assertEqual(calls, [(2, "main__p"), (2, "main__p")])

    def test_a_non_answer_that_is_not_a_timeout_fails_without_a_second_replay(self):
        book = ledger()
        calls = []
        plan = lambda seed, session, call: ["unsat", "incomplete quantifiers", "unsat"]
        with self.assertRaisesRegex(ValueError, "question 2, seed 4: incomplete quantifiers"):
            run.check_seed(4, [SESSION], {SESSION: ""}, book, fake_replay(book, plan, calls))
        self.assertEqual(calls, [(4, "main__p")])

    def test_a_timeout_under_load_that_answers_alone_passes(self):
        book = ledger()
        calls = []
        plan = lambda seed, session, call: (["unsat", "timeout", "unsat"] if call == 1
                                            else list(session.reference))
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            run.check_seed(3, [SESSION], {SESSION: ""}, book, fake_replay(book, plan, calls))
        self.assertEqual(calls, [(3, "main__p"), (3, "main__p")])
        self.assertIn("question 2, seed 3: timeout while other replays ran", output.getvalue())
        self.assertEqual(sorted(number for _, _, number in book.times), [1, 2, 3])

    def test_a_listed_non_answer_does_not_stop_the_replay(self):
        book = ledger(row("3", question="2", outcome="incomplete quantifiers"))
        calls = []
        plan = lambda seed, session, call: ["unsat", "incomplete quantifiers", "unsat"]
        quiet(run.check_seed, 3, [SESSION], {SESSION: ""}, book, fake_replay(book, plan, calls))
        self.assertEqual(calls, [(3, "main__p")])
        self.assertEqual(book.stopped, {("m.tal", "main__p", 2): {3}})

    def test_a_replay_that_does_not_end_names_its_model_job_and_seed(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(run, "CHILD_LIMIT_S", 1):
            with self.assertRaisesRegex(ValueError, "^m.tal: main__p: seed 2: the replay did not end within 1 s$"):
                run.replay(sleeper(folder), 2, SESSION, "", [], run.Deadline(60))

    def test_the_total_bound_ends_the_run_with_a_named_message(self):
        message = "^the unit's limit of 1200 s ended the run while replaying m.tal: main__p at seed 2$"
        with tempfile.TemporaryDirectory() as folder, patch.object(run, "CHILD_LIMIT_S", 0.2):
            clock = iter([0, 10, 1300]).__next__
            with self.assertRaisesRegex(ValueError, message):
                run.replay(sleeper(folder), 2, SESSION, "", [], run.Deadline(1200, clock))
        with self.assertRaisesRegex(ValueError, "ended the run while saving SMT-LIB for m.tal"):
            run.Deadline(1200, iter([0, 1200]).__next__).remaining("saving SMT-LIB for m.tal")

    def test_the_total_bound_that_ends_during_the_build_names_the_build(self):
        message = "^the unit's limit of 1680 s ended the run while building Talia$"
        with tempfile.TemporaryDirectory() as folder, \
             patch.object(run, "CARGO", [str(sleeper(folder))]), \
             patch.object(run, "CHILD_LIMIT_S", 0.2):
            clock = iter([0, 10, 2000]).__next__
            with self.assertRaisesRegex(ValueError, message):
                run.build_replay(Path(folder), run.Deadline(run.UNIT_LIMIT_S, clock))

    def test_a_compile_that_does_not_end_or_a_failed_build_is_named(self):
        with tempfile.TemporaryDirectory() as folder:
            with self.assertRaisesRegex(ValueError, "^compiling the replay helper did not end within 1 s$"):
                run.run_bounded([sleeper(folder)], "compiling the replay helper", run.Deadline(60), 1)
        with self.assertRaisesRegex(ValueError, "^building Talia ended with exit 1$"):
            run.run_bounded(["false"], "building Talia", run.Deadline(60))

    def test_a_saved_text_must_carry_the_limit_of_the_saved_run(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "main__p.smt2"
            session = run.Session("m.tal", "main__p", path, ("unsat",))
            path.write_text("(set-option :timeout 6000)\n(check-sat)\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, r"saved time limits \['6000'\] ms; expected 30000"):
                run.prepare(session)
            path.write_text("(check-sat)\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, r"saved time limits \[\] ms"):
                run.prepare(session)
            path.write_text("(set-option :timeout 30000)\n(check-sat)\n", encoding="utf-8")
            self.assertEqual(run.prepare(session), "(set-option :timeout 30000)\0(check-sat)")

    def test_the_workers_follow_the_cpus_and_the_memory(self):
        self.assertEqual(run.replay_workers(28, None), 28)
        self.assertEqual(run.replay_workers(28, 6000), 9)
        self.assertEqual(run.replay_workers(28, 100_000), 28)
        self.assertEqual(run.replay_workers(28, 100), 1)
        self.assertEqual(run.capture_workers(9, 6000), 2)
        self.assertEqual(run.capture_workers(9, None), 9)
        self.assertEqual(run.capture_workers(9, 1000), 1)

    def test_timeout_and_canceled_map_to_timeout(self):
        self.assertEqual(run.outcome("sat", ""), "sat")
        self.assertEqual(run.outcome("unknown", '(:reason-unknown "timeout")'), "timeout")
        self.assertEqual(run.outcome("unknown", '(:reason-unknown "canceled")'), "timeout")
        self.assertEqual(run.outcome("unknown", '(:reason-unknown "(incomplete quantifiers)")'),
                         "(incomplete quantifiers)")
        self.assertEqual(run.outcome("unknown", ""), "unknown")

    def test_tracked_tables_are_valid(self):
        run.model_rows(run.table("models.tsv"))
        run.capture_errors(run.table("capture-errors.tsv"))
        run.exception_cases(run.table("exceptions.tsv"))

    def test_comment_lines_are_skipped_in_tables(self):
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "t.tsv").write_text("# A note.\nA\tB\n1\t2\n", encoding="utf-8")
            self.assertEqual(run.table("t.tsv", Path(folder), ["A", "B"]), [{"A": "1", "B": "2"}])

    def test_a_bad_header_or_row_names_the_file_and_line(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "t.tsv"
            path.write_text("# A note.\n#A\tB\n1\t2\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "^t.tsv:3: expected the header A B$"):
                run.table("t.tsv", Path(folder), ["A", "B"])
            path.write_text("A\tB\n1\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "^t.tsv:2: expected 2 tab-separated fields$"):
                run.table("t.tsv", Path(folder), ["A", "B"])
            path.write_text("# Only a note.\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "^t.tsv: no header line$"):
                run.table("t.tsv", Path(folder), ["A", "B"])


if __name__ == "__main__":
    unittest.main()
