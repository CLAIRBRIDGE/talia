"""Runner contract checks; these never start Talia, TLC, or any subprocess."""

import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.tlc import tlc_regression as runner
from scripts.tlc.tlc_inventory import JAVA_ROOT, java_evidence


class RunnerContract(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.out = Path(self.tmp.name)
        self.source = self.out / "model.tal"
        self.source.write_text("invariant Inv { True }\ntemporal Live { eventually { True } }\n")
        self.model = {"id": "case", "sources": [str(self.source)],
                      "expected": {"verdict": "holds", "distinct_states": 2}}

    def capture(self, jobs=None, *, rc=0, output=None, error="", timed_out=False):
        directory = self.out / "native"
        directory.mkdir(exist_ok=True)
        runner.write_json(directory / "case.json", {"rc": rc, "wall": 0.1, "timed_out": timed_out})
        runner.write_json(directory / "case.out", {"format": "talia-check-v1", "jobs": jobs or []})
        if output is not None:
            (directory / "case.out").write_text(output)
        (directory / "case.err").write_text(error)
        return runner.parse_talia(self.out, self.model, "native")

    @staticmethod
    def job(actual="Holds", states=2, **extras):
        return {"engine": "native", "property": "Inv", "actual": actual,
                "expected": "Holds", "states": states, **extras}

    def test_exit_zero_without_jobs_is_an_error(self):
        self.assertEqual(self.capture()["verdict"], "error")

    def test_exit_code_alone_cannot_hide_a_counterexample(self):
        result = self.capture([self.job("Counterexample")], rc=0)
        self.assertEqual(result["verdict"], "invariant")
        self.assertEqual(result["violated_properties"], ["Inv"])

    def test_budget_stop_preserves_states_reached(self):
        result = self.capture([self.job("NotChecked", states=None,
                                      incomplete={"budget": "max_millis", "states": 17,
                                                  "transitions": 22, "elapsed_ms": 60000})])
        self.assertEqual((result["verdict"], result["states"]), ("cutoff", 17))

    def test_unselected_jobs_do_not_make_a_completed_check_fail(self):
        result = self.capture([self.job(), self.job("NotChecked", states=None, reason="not selected")])
        self.assertEqual((result["verdict"], result["states"]), ("holds", 2))

    def test_zero_is_a_real_distinct_state_count(self):
        self.assertEqual(self.capture([self.job(states=0)])["states"], 0)

    def test_expected_static_error_needs_the_right_diagnostic(self):
        self.model["expected"] = {"verdict": "error", "phase": "static", "error_pattern": "argument"}
        good = self.capture(rc=2, output="", error="Foo expects 1 argument, got 2")
        bad = self.capture(rc=2, output="", error="out of memory")
        self.assertTrue(runner.expected_match(self.model["expected"], good))
        self.assertFalse(runner.expected_match(self.model["expected"], bad))

    def test_missing_executable_cannot_pass_a_negative_test(self):
        self.model["expected"] = {"verdict": "error", "phase": "static", "error_pattern": "module|argument"}
        result = self.capture(rc=127, output="", error="module argument: command not found")
        self.assertFalse(runner.expected_match(self.model["expected"], result))

    def test_two_agreeing_engines_can_both_be_wrong(self):
        wrong = {"verdict": "holds", "states": 3}
        outcome, reasons = runner.compare(self.model, wrong, wrong, None)
        self.assertEqual(outcome, "differ")
        self.assertTrue(any("expected 2 distinct states" in reason for reason in reasons))

    def test_reported_original_count_is_checked_on_expected_errors(self):
        self.model["expected"] = {"verdict": "error", "phase": "static"}
        result = {"verdict": "error", "states": None, "expected_static_error": True}
        outcome, _ = runner.compare(self.model, result, result,
                                     {"verdict": "error", "states": 0})
        self.assertEqual(outcome, "differ")

    def test_selected_property_uses_its_distinct_states(self):
        self.model["comparison_property"] = "Inv"
        result = self.capture([self.job(states=22, property="<structural>"),
                               self.job("Counterexample", states=12)])
        self.assertEqual(result["states"], 12)
        self.assertEqual(result["structural_states"], 22)

    def test_transition_and_generated_counts_do_not_determine_agreement(self):
        native = {"verdict": "holds", "states": 2, "transitions": 8}
        tlc = {"verdict": "holds", "states": 2, "generated": 13}
        original = {"verdict": "holds", "states": 2, "generated": 21}
        outcome, reasons = runner.compare(self.model, native, tlc, original)
        self.assertEqual((outcome, reasons), ("agree", []))

    def test_matching_ports_are_compared_to_original_tlc(self):
        result = {"verdict": "holds", "states": 2}
        outcome, reasons = runner.compare(self.model, result, result, {"verdict": "holds", "states": 3})
        self.assertEqual(outcome, "differ")
        self.assertTrue(any("versus original" in reason for reason in reasons))

    def test_observed_original_failure_kind_must_match(self):
        self.model["expected"]["verdict"] = "counterexample"
        result = {"verdict": "invariant", "states": 2}
        outcome, reasons = runner.compare(self.model, result, result,
                                          {"verdict": "temporal", "states": 2})
        self.assertEqual(outcome, "differ")
        self.assertTrue(any("failure kind" in reason for reason in reasons))

    def test_temporal_safety_log_takes_precedence_over_exit_code(self):
        directory = self.out / "upstream"
        directory.mkdir()
        runner.write_json(directory / "case.json", {"rc": 12, "wall": 0.1, "timed_out": False})
        (directory / "case.out").write_text(
            "Error: Temporal property Live was violated.\n4 states generated, 2 distinct states found\n")
        result = runner.original_result(self.out, self.model)
        self.assertEqual((result["verdict"], result["property"], result["states"]), ("temporal", "Live", 2))

    def test_engine_error_is_separate_from_verdict_difference(self):
        result = {"verdict": "error", "states": None, "detail": "division by zero"}
        outcome, _ = runner.compare(self.model, result, {"verdict": "holds", "states": 2}, None)
        self.assertEqual(outcome, "Talia error")

    def test_same_failure_kind_on_different_properties_is_a_difference(self):
        self.model["expected"]["verdict"] = "invariant"
        native = {"verdict": "invariant", "states": 2, "violated_properties": ["left"]}
        tlc = {"verdict": "invariant", "states": 2, "violated_properties": ["right"]}
        outcome, reasons = runner.compare(self.model, native, tlc, None)
        self.assertEqual(outcome, "differ")
        self.assertIn("engines violate different properties", reasons)

    def test_documented_failure_frontiers_require_exact_counts_on_every_engine(self):
        self.model["expected"] = {
            "verdict": "invariant", "distinct_states": None,
            "engine_distinct_states": {"native": 22, "tlc": 12, "upstream": 12},
            "count_difference_reason": "Native completes the successor frontier; TLC stops at the first failing state.",
        }
        native = {"verdict": "invariant", "states": 22, "violated_properties": ["Inv"]}
        tlc = {"verdict": "invariant", "states": 12, "violated_properties": ["Inv"]}
        original = {"verdict": "invariant", "states": 12, "property": "Inv"}
        self.assertEqual(runner.compare(self.model, native, tlc, original), ("agree", []))
        for index in range(3):
            changed = [dict(native), dict(tlc), dict(original)]
            changed[index]["states"] += 1
            outcome, reasons = runner.compare(self.model, *changed)
            self.assertEqual(outcome, "differ")
            self.assertTrue(any("expected" in reason and "distinct states" in reason for reason in reasons))
        self.assertEqual(runner.compare(self.model, native, {**tlc, "violated_properties": ["Other"]}, original)[0], "differ")
        self.assertEqual(runner.compare(self.model, native, {**tlc, "verdict": "holds"}, original)[0], "differ")

    def test_temporal_violation_is_not_flattened_to_safety(self):
        result = self.capture([self.job("Counterexample", property="Live")])
        self.assertEqual(result["verdict"], "temporal")

    def test_counterexample_expectation_accepts_a_temporal_safety_formula(self):
        expected = {"verdict": "counterexample", "exit_status": "VIOLATION_SAFETY"}
        self.assertTrue(runner.expected_match(expected, {"verdict": "temporal"}))
        self.assertFalse(runner.expected_match(expected, {"verdict": "error"}))

    def test_agreeing_ports_must_violate_the_original_property(self):
        self.model["expected"]["verdict"] = "invariant"
        result = {"verdict": "invariant", "states": 2, "violated_properties": ["Wrong"]}
        outcome, reasons = runner.compare(self.model, result, result,
                                           {"verdict": "invariant", "states": 2, "property": "Inv"})
        self.assertEqual(outcome, "differ")
        self.assertTrue(any("original violates Inv" in reason for reason in reasons))

    def test_a_failed_expected_holds_job_prevents_agreement(self):
        self.model["expected"]["verdict"] = "invariant"
        result = {"verdict": "invariant", "states": 2,
                  "job_expectation_mismatches": ["Other: expected Holds, got Counterexample"]}
        outcome, reasons = runner.compare(self.model, result, result, None)
        self.assertEqual(outcome, "differ")
        self.assertTrue(any("Other" in reason for reason in reasons))

    def test_commented_java_stats_are_not_golden_results(self):
        source = self.out / JAVA_ROOT / "DummyTest.java"
        source.parent.mkdir(parents=True)
        source.write_text('''
public class DummyTest extends ModelCheckerTestCase {
  private final String url = "https://example.com/docs";
  public DummyTest() { super("Dummy"); }
  @Test public void test() {
    // assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "9", "99", "0"));
    assertFalse(recorder.recordedWithStringValues(EC.TLC_STATS, "9", "88", "0"));
    assertTrue(recorder.recordedWithStringValues(EC.TLC_STATS, "3", "2", "0"));
  }
}
''')
        evidence = java_evidence(self.out)["Dummy"]
        self.assertEqual(evidence[0]["distinct_states"], [2])


if __name__ == "__main__":
    unittest.main()
