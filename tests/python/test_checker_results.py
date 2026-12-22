import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import subprocess

from scripts.conformance.check_compiled import (
    LIVENESS_GUARD, TAUTOLOGY, classify, readable, retry_tautology, run_tlc, stopped_at_tautology,
)
from scripts.conformance.validate_contracts import grade_jobs
from scripts.conformance.validate_simple import compare_graphs


def message(code, severity, body):
    return f'@!@!@STARTMSG {code}:{severity} @!@!@\n{body}\n@!@!@ENDMSG {code} @!@!@\n'


class ResultTests(unittest.TestCase):
    def test_readable_names_preserve_string_values_and_source_paths(self):
        manifest = {'module': 'Model', 'source_map': [], 'declarations': [{'name': 'count', 'generated': 'v_count'}]}
        output = '/\\ v_count = "v_count"\nTalia /models/v_count.tal:3:2: error\n'
        self.assertEqual(readable(output, manifest), '/\\ count = "v_count"\nTalia /models/v_count.tal:3:2: error\n')

    def test_concurrent_tlc_jobs_do_not_share_extracted_modules(self):
        temporary_directories = []

        def execute(command, **kwargs):
            setting = next((arg for arg in command if arg.startswith('-Djava.io.tmpdir=')), None)
            self.assertIsNotNone(setting, 'TLC would use the shared process temp directory')
            directory = Path(setting.split('=', 1)[1])
            self.assertTrue(directory.is_dir())
            self.assertNotIn(directory, temporary_directories)
            # SANY extracts standard modules by filename; another job must not replace this one.
            (directory / 'Integers.tla').write_text('first job module', encoding='utf-8')
            temporary_directories.append(directory)
            return subprocess.CompletedProcess(command, 0, stdout=b'')

        with tempfile.TemporaryDirectory() as directory, patch('scripts.conformance.check_compiled.subprocess.run', side_effect=execute):
            for name in ('first', 'second'):
                run_tlc('Model.tla', 'Model.cfg', Path(directory) / name, 'java', 'tlc.jar')
            self.assertEqual(len(temporary_directories), 2)
            self.assertTrue(all((path / 'Integers.tla').read_text(encoding='utf-8') == 'first job module' for path in temporary_directories))

    def job(self, kind='invariant', expected='Counterexample'):
        return {'kind': kind, 'expected': expected, 'operator': 'target'}

    def test_expected_violation_must_name_the_right_invariant(self):
        output = message(2110, 1, 'Invariant target is violated.') + message(2121, 1, 'The behavior up to this point is:')
        self.assertEqual(classify(12, output, self.job()), ('Counterexample', True))
        self.assertEqual(classify(12, output.replace('target', 'TaliaTypeOK'), self.job()), ('Error', False))
        self.assertEqual(classify(255, output, self.job()), ('Error', False))

    def test_reachability_keeps_witness_and_unreachable_distinct(self):
        violation = message(2107, 1, 'Invariant target is violated by the initial state:')
        success = message(2193, 0, 'Model checking completed. No error has been found.') + message(2186, 0, 'Finished')
        self.assertEqual(classify(12, violation, self.job('reach', 'Witness')), ('Witness', True))
        self.assertEqual(classify(0, success, self.job('reach', 'Unreachable')), ('Unreachable', True))
        self.assertEqual(classify(0, success, self.job('reach', 'Witness')), ('Unreachable', False))

    def test_tool_errors_cannot_satisfy_temporal_expectations(self):
        violation = message(2116, 1, 'Temporal properties were violated.') + message(2264, 1, 'The following behavior constitutes a counter-example:')
        self.assertEqual(classify(13, violation, self.job('temporal')), ('Counterexample', True))
        self.assertEqual(classify(13, violation + message(2132, 1, 'Assertion failed'), self.job('temporal')), ('Error', False))
        self.assertEqual(classify(255, message(1000, 1, 'Socket unavailable'), self.job('temporal')), ('Error', False))

    def test_2253_requests_a_retry_but_is_not_a_verdict(self):
        job = self.job('temporal', 'Holds')
        output = message(2253, 1, TAUTOLOGY) + message(2186, 0, 'Finished')
        result = {'returncode': 77, 'timeout': False, 'output': output}
        self.assertTrue(stopped_at_tautology(result, job))
        self.assertEqual(classify(77, output, job), ('Error', False))
        for invalid in (
            dict(result, returncode=1), dict(result, timeout=True),
            dict(result, output=message(2253, 1, TAUTOLOGY)),
            dict(result, output=output.replace(TAUTOLOGY, 'Socket unavailable')),
            dict(result, output=output + message(2132, 1, 'Assertion failed')),
        ):
            with self.subTest(invalid=invalid):
                self.assertFalse(stopped_at_tautology(invalid, job))
        self.assertFalse(stopped_at_tautology(result, self.job('invariant')))

    def test_guarded_retry_keeps_config_and_attributes_only_the_selected_property(self):
        job = self.job('temporal', 'Holds')
        original_source = f'---- MODULE Model ----\nvars == <<x>>\nlabel == "{LIVENESS_GUARD}"\n====\n'
        original_config = 'SPECIFICATION spec_main\nINVARIANT TaliaTypeOK\nPROPERTY target\n'

        def run(module, config, *args):
            self.assertEqual(module.read_text(), original_source.replace(
                '\n====', f'\n{LIVENESS_GUARD} == <>(vars = vars)\n===='))
            self.assertEqual(config.read_text(), original_config + f'PROPERTY {LIVENESS_GUARD}\n')
            self.assertEqual((module.parent / 'Nested.tla').read_text(), 'nested module')
            return {'returncode': status, 'timeout': False, 'output': output}

        for status, output, actual in [
            (0, message(2193, 0, 'Done') + message(2186, 0, 'Finished'), 'Holds'),
            (12, message(2110, 1, 'Invariant line 23, col 14 of module Model is violated.'),
             'Counterexample'),
            (12, message(2110, 1, 'Invariant TaliaTypeOK is violated.'), 'Error'),
            (77, message(2253, 1, TAUTOLOGY) + message(2186, 0, 'Finished'), 'Error'),
            (0, message(2186, 0, 'Finished'), 'Error'),
        ]:
            with self.subTest(actual=actual), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                module = root / 'Model.tla'
                module.write_text(original_source)
                (root / 'Nested.tla').write_text('nested module')
                config = root / 'Model.cfg'
                config.write_text(original_config)
                with patch('scripts.conformance.check_compiled.run_tlc', side_effect=run):
                    result = retry_tautology(module, config, root, job, 'java', 'jar', 'bfs', 60)
                self.assertEqual((result['actual'], result['matched']), (actual, actual == 'Holds'))
                self.assertEqual(module.read_text(), original_source)
                self.assertEqual(config.read_text(), original_config)

    def test_guarded_retry_refuses_multiple_original_properties(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            config = root / 'Model.cfg'
            config.write_text('PROPERTIES target extra\n')
            with self.assertRaisesRegex(ValueError, 'exactly the selected PROPERTY'):
                retry_tautology(root / 'Model.tla', config, root, self.job('temporal'),
                                'java', 'jar', 'bfs', 60)

    def test_contract_fault_must_be_in_the_targeted_job_log(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            structural, target = root / 'types', root / 'p'
            structural.mkdir()
            target.mkdir()
            case = {'name': 'fault', 'outcomes': {'<structural>': 'Holds', 'p': 'Error'},
                    'error': 'model.tal:6:17: argument is outside its declared range'}
            jobs = [
                {'name': 'types', 'kind': 'structural', 'property': '<structural>',
                 'scenario': 'main', 'actual': 'Holds', 'directory': structural},
                {'name': 'p', 'kind': 'invariant', 'property': 'p',
                 'scenario': 'main', 'actual': 'Error', 'directory': target, 'returncode': 13},
            ]
            fault = message(2132, 1, case['error'])
            finish = message(2186, 0, 'Finished')
            (structural / 'tlc.log').write_text(fault + finish)
            (target / 'tlc.log').write_text(message(1000, 1, 'socket failure') + finish + case['error'])
            self.assertFalse(grade_jobs(case, jobs)[1])
            (target / 'tlc.log').write_text(fault)
            self.assertFalse(grade_jobs(case, jobs)[1])
            (target / 'tlc.log').write_text(fault + finish)
            self.assertTrue(grade_jobs(case, jobs)[1])
            self.assertFalse(grade_jobs(case, [jobs[0], dict(jobs[1], returncode=-9)])[1])
            self.assertFalse(grade_jobs(case, jobs[1:])[1])

    def test_a_later_scenario_cannot_hide_an_earlier_failure(self):
        case = {'name': 'scenarios', 'outcomes': {'p': 'Holds'}}
        job = {'kind': 'invariant', 'property': 'p', 'actual': 'Holds'}
        early = dict(job, name='early__p', scenario='early', actual='Counterexample')
        late = dict(job, name='late__p', scenario='late')
        self.assertFalse(grade_jobs(case, [early, late])[1])
        case['jobs'] = {'p@early': 'Counterexample'}
        self.assertTrue(grade_jobs(case, [early, late])[1])
        case['tautology_jobs'] = ['p@late']
        self.assertFalse(grade_jobs(case, [early, late])[1])

    def test_deadlock_is_a_distinct_expected_outcome(self):
        output = message(2114, 1, 'Deadlock reached.') + message(2121, 1, 'The behavior up to this point is:')
        self.assertEqual(classify(11, output, self.job(expected='Deadlock')), ('Deadlock', True))
        self.assertEqual(classify(11, output, self.job(expected='Holds')), ('Deadlock', False))

    def test_incomplete_output_cannot_count_as_holds(self):
        self.assertEqual(classify(0, 'Model checking completed.', self.job(expected='Holds')), ('Error', False))
        self.assertEqual(classify(0, message(2193, 0, 'Success'), self.job(expected='Holds')), ('Error', False))

    def test_graph_comparison_checks_edges_not_only_state_counts(self):
        phase_prefix = 'simple__Phase_Simple__'

        def graph(generated, include_edge=True):
            names = ('v_published', 'v_observed', 'v_phase') if generated else ('x', 'y', 'pc')
            values = ([(flag, 'FALSE', phase_prefix + phase)
                       for flag, phase in [('FALSE', 'Publish'), ('TRUE', 'Observe')]]
                      if generated else [('0', '0', '"a"'), ('1', '0', '"b"')])
            lines = ['strict digraph DiskGraph {']
            for i, state in enumerate(values, 1):
                label = '\n'.join(f'/\\ {name} = (0 :> {value})' for name, value in zip(names, state))
                style = ',style = filled' if i == 1 else ''
                lines.append(f'{i} [label={json.dumps(label)}{style}];')
            if include_edge:
                lines.append('1 -> 2;')
            return '\n'.join(lines + ['}'])

        with tempfile.TemporaryDirectory() as directory:
            build = Path(directory)
            reference, generated = build / 'reference.dot', build / 'generated.dot'
            (build / 'manifest.json').write_text(json.dumps({'declarations': [
                {'name': field, 'generated': 'v_' + field}
                for field in ('published', 'observed', 'phase')
            ]}))
            reference.write_text(graph(False), encoding='utf-8')
            generated.write_text(graph(True), encoding='utf-8')
            self.assertTrue(compare_graphs(reference, generated, 1, build, phase_prefix)['equivalent'])
            generated.write_text(graph(True, include_edge=False), encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'transitions differ'):
                compare_graphs(reference, generated, 1, build, phase_prefix)


if __name__ == '__main__':
    unittest.main()
