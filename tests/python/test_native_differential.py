from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

from scripts.conformance.differential_support import (SIMPLE_MODEL, SIMPLE_PROPERTIES, SIMPLE_SCENARIOS,
                                          SIMPLE_UNFAIR, run_check, verify_simple)
from scripts.conformance.validate_native_differential import (
    classify_jobs, compare_jobs, discover_bundles, model_bundles, port_entry_exclusion,
)


class NativeDifferentialTests(unittest.TestCase):
    def test_gate_covers_corpus_contracts_and_example_ports(self):
        bundles = model_bundles()
        scopes = {scope for label, _ in bundles for scope in label.split('+')}
        sources = {source for _, bundle in bundles for source in bundle}
        self.assertEqual(scopes, {'corpus', 'contract', 'example'})
        self.assertIn('tests/fixtures/contracts/deadlock.tal', sources)
        self.assertIn('examples/public/drafts/simple-fair.tal', sources)
        self.assertIn('examples/public/drafts/simple-execution.tal', sources)
        self.assertNotIn('examples/public/drafts/simple.tal', sources)
        self.assertTrue(all(len(entries) == 1 for _, entries in bundles))
        self.assertIn('examples/public/ports/locks_auxiliary_vars/lock_hs.tal', sources)
        self.assertNotIn('examples/public/ports/locks_auxiliary_vars/peterson_core.tal', sources)
        self.assertIn('examples/public/drafts/approvals.tal', sources)
        self.assertIn('examples/public/drafts/handshake.tal', sources)
        self.assertIn('examples/public/ports/DieHard/model.tal', sources)
        self.assertIn('examples/public/ports/MissionariesAndCannibals/scenarios.tal', sources)
        self.assertNotIn('examples/public/ports/MissionariesAndCannibals/model.tal', sources)
        self.assertIn('examples/public/ports/Paxos/model.tal', sources)
        _, skipped = discover_bundles()
        self.assertTrue(skipped)
        self.assertTrue(all(item['source'] not in sources for item in skipped))
        self.assertIsNotNone(port_entry_exclusion([{'compare': False}], 30.0))
        self.assertIsNotNone(port_entry_exclusion([{'stops_at_failure': True, 'comparison_properties': ['p']}], 30.0))
        self.assertIsNone(port_entry_exclusion([{'stops_at_failure': True}], 30.0))
        self.assertIsNotNone(port_entry_exclusion([{'original_tlc': {'seconds': 35.0}}], 30.0))
        self.assertIsNone(port_entry_exclusion([{'original_tlc': {'seconds': 18.0}}], 30.0))
        self.assertIsNone(port_entry_exclusion([{'original_tlc': {'seconds': 35.0}}], None))
        self.assertTrue({
            'tests/fixtures/contracts/integer_big_literal.tal',
            'tests/fixtures/contracts/integer_big_scenario_parameter.tal',
            'tests/fixtures/contracts/integer_add_overflow.tal',
            'tests/fixtures/contracts/integer_multiply_overflow.tal',
            'tests/fixtures/contracts/integer_max_boundary.tal',
            'tests/fixtures/contracts/integer_i64_overflow.tal',
        }.issubset(sources))

    def test_gate_compares_outcome_states_and_defined_trace_length(self):
        def job(engine, actual='Holds', states=3, steps=None):
            return {
                'property': 'safe',
                'scenario': 'main',
                'spec': 'main',
                'engine': engine,
                'actual': actual,
                'states': states,
                'trace': None if steps is None else {'steps': [{}] * steps},
            }

        self.assertEqual(compare_jobs([job('tlc'), job('native')]), [])
        for native, field in [
            (job('native', actual='Counterexample'), 'actual'),
            (job('native', states=4), 'states'),
            (job('native', steps=2), 'trace length'),
        ]:
            differences = compare_jobs([job('tlc'), native])
            self.assertEqual(len(differences), 1)
            self.assertIn(field, differences[0])
        lasso = lambda engine, steps: dict(job(engine, actual='Counterexample', steps=steps),
                                           trace={'steps': [{}] * steps, 'end': {'kind': 'loop', 'step': 0}})
        self.assertEqual(compare_jobs([lasso('tlc', 4), lasso('native', 1)]), [])
        # TLC stops early at a witness, so its state count is not comparable.
        self.assertEqual(
            compare_jobs([job('tlc', actual='Witness', states=2, steps=1),
                          job('native', actual='Witness', states=4, steps=1)]),
            [])

    def test_tlc_integer_limit_is_classified_only_with_native_warning(self):
        tlc = {
            'property': '<structural>',
            'scenario': 'main',
            'spec': 'main',
            'engine': 'tlc',
            'actual': 'ToolError',
            'error': "TLC can't handle a number this big",
            'states': None,
            'trace': None,
        }
        native = dict(tlc, engine='native', actual='Holds', error=None, states=2)
        warnings = [{'kind': 'outside_tlc_range'}]
        differences, cannot_check, unresolved, comparable, _, _ = classify_jobs([tlc, native], warnings)
        self.assertEqual(differences, [])
        self.assertEqual(cannot_check, ['<structural>@main/main'])
        self.assertEqual((unresolved, comparable), ([], 0))

        differences, cannot_check, _, _, _, _ = classify_jobs([tlc, native], [])
        self.assertEqual(cannot_check, [])
        self.assertEqual(len(differences), 1)
        self.assertIn('without an outside_tlc_range native warning', differences[0])

    def test_matching_timeouts_are_not_comparable(self):
        tlc = dict(property='safe', scenario='main', spec='main', engine='tlc', actual='Timeout')
        differences, unsupported, unresolved, comparable, _, _ = classify_jobs([tlc, dict(tlc, engine='native')])
        self.assertEqual((differences, unsupported, comparable), ([], [], 0))
        self.assertEqual([record['property'] for record in unresolved], ['safe'])

    def test_expected_semantic_error_requires_the_manifest_diagnostic(self):
        tlc = dict(property='safe', scenario='main', spec='main', engine='tlc',
                   actual='ToolError', error='model.tal:4:7: invalid divisor')
        native = dict(tlc, engine='native')
        contract = dict(name='bad', outcomes={'safe': 'Error'}, error='4:7: invalid divisor')
        differences, _, _, comparable, controls, _ = classify_jobs([tlc, native], contracts=[contract])
        self.assertEqual((differences, comparable), ([], 0))
        self.assertEqual([control['name'] for control in controls], ['bad'])
        native['error'] = 'missing executable'
        self.assertIn('did not produce its diagnostic', classify_jobs([tlc, native], contracts=[contract])[0][0])

    def test_temporal_verdicts_compare_even_when_graph_units_differ(self):
        tlc = dict(property='live', scenario='main', spec='main', engine='tlc',
                   actual='Holds', states=20, symmetry={'not_applied': 'temporal property', 'group_size': 2})
        native = dict(tlc, engine='native', states=11, symmetry={'group_size': 2, 'orbits': 11})
        differences, _, _, comparable, _, stats = classify_jobs([tlc, native])
        self.assertEqual((differences, comparable), ([], 1))
        self.assertEqual((stats[0]['tlc'], stats[0]['native']), (20, 11))
        self.assertIn('actual differs', compare_jobs([tlc, dict(native, actual='Counterexample')])[0])
        tlc['symmetry'] = {'group_size': 2, 'orbits': 20}
        self.assertIn('states differs', compare_jobs([tlc, native])[0])

    def test_simple_requires_source_bytes_and_all_scheduled_controls(self):
        with TemporaryDirectory() as temp:
            root = Path(temp) / 'alias'
            checkout = Path(temp) / 'checkout'
            checkout.mkdir()
            root.symlink_to(checkout, target_is_directory=True)
            sources = []
            for file in (SIMPLE_MODEL, SIMPLE_UNFAIR):
                path = root / file
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(file)
                sources.append({'file': str(path), 'text': file})
            jobs = []
            for scenario in SIMPLE_SCENARIOS:
                for prop in SIMPLE_PROPERTIES:
                    live = prop == 'everyone_eventually_finishes'
                    outcome = 'Counterexample' if live else 'Holds'
                    jobs.append(dict(property=prop, scenario=scenario, spec='main', engine='native',
                                     expected=outcome, actual=outcome, trace={'end': {'kind': 'stuttering'}} if live else None,
                                     source={'file': SIMPLE_UNFAIR if prop == '<structural>' else SIMPLE_MODEL}))
            selection = dict(scenario=[], property=[], selected=12, total=12)
            report = dict(sources=sources, jobs=jobs, selection=selection)
            self.assertEqual(set(verify_simple(report, root, SIMPLE_UNFAIR, ('native',))), {SIMPLE_MODEL, SIMPLE_UNFAIR})
            jobs[-1]['actual'] = 'Holds'
            with self.assertRaisesRegex(ValueError, 'liveness control'):
                verify_simple(report, root, SIMPLE_UNFAIR, ('native',))
            jobs.pop()
            with self.assertRaisesRegex(ValueError, 'inventory'):
                verify_simple(report, root, SIMPLE_UNFAIR, ('native',))
            sources[0]['text'] = 'different model'
            with self.assertRaisesRegex(ValueError, 'source bytes'):
                verify_simple(report, root, SIMPLE_UNFAIR, ('native',))

    def test_checker_retains_failed_setup_and_report_exits(self):
        with TemporaryDirectory() as temp:
            root = Path(temp)
            failed = [sys.executable, '-c', 'raise SystemExit(2)']
            with self.assertRaisesRegex(RuntimeError, 'checker exited 2'):
                run_check(root, failed, root / 'setup', 5)
            self.assertEqual((root / 'setup/exit').read_text(), '2\n')
            reported = [sys.executable, '-c',
                        'print(\'{"format":"talia-check-v1","jobs":[{}]}\'); raise SystemExit(1)']
            self.assertEqual(run_check(root, reported, root / 'report', 5)[1], 1)
            self.assertEqual((root / 'report/exit').read_text(), '1\n')


if __name__ == '__main__':
    unittest.main()
