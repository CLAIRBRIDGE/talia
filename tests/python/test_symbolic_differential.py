import unittest

from scripts.conformance.validate_symbolic_differential import TEMPORAL_UNSUPPORTED, compare


def job(engine, actual, steps=None, prop='safe', kind='invariant'):
    return {
        'property': prop,
        'kind': kind,
        'scenario': 'main',
        'spec': 'main',
        'engine': engine,
        'actual': actual,
        'trace': None if steps is None else {'steps': [{}] * steps},
    }


class SymbolicDifferentialTests(unittest.TestCase):
    def test_timeout_is_inconclusive_not_a_difference(self):
        jobs = [job('symbolic', 'BoundedHolds'), job('symbolic', 'BoundedHolds', prop='other'),
                job('apalache', 'Timeout'), job('apalache', 'BoundedHolds', prop='other')]
        differences, inconclusive, unsupported, definite = compare(jobs)
        self.assertEqual(differences, [])
        self.assertEqual(unsupported, [])
        self.assertEqual(definite, 1)
        self.assertEqual([entry['property'] for entry in inconclusive], ['safe'])
        self.assertEqual(inconclusive[0]['apalache'], 'Timeout')

    def test_bundle_without_a_definite_comparison_fails(self):
        differences, inconclusive, _, definite = compare(
            [job('symbolic', 'Timeout'), job('apalache', 'Timeout')])
        self.assertEqual(definite, 0)
        self.assertEqual(len(inconclusive), 1)
        self.assertEqual(differences, ['no definite symbolic/Apalache comparison'])
        differences, _, _, _ = compare(
            [job('symbolic', 'NotChecked'), job('apalache', 'NotChecked')])
        self.assertIn('unexpected non-verdict', differences[0])

    def test_temporal_job_apalache_does_not_check_is_not_compared(self):
        left = job('symbolic', 'Counterexample', steps=3, prop='live')
        right = dict(job('apalache', 'NotChecked', prop='live'), error=TEMPORAL_UNSUPPORTED)
        del left['kind'], right['kind']
        jobs = [job('symbolic', 'BoundedHolds'), left, job('apalache', 'BoundedHolds'), right]
        differences, inconclusive, unsupported, definite = compare(jobs)
        self.assertEqual(differences, [])
        self.assertEqual(inconclusive, [])
        self.assertEqual(definite, 1)
        self.assertEqual([item['property'] for item in unsupported], ['live'])
        del right['error']
        self.assertIn('unexpected non-verdict', compare(jobs)[0][0])

    def test_definite_disagreement_still_fails(self):
        differences, _, _, _ = compare([job('symbolic', 'BoundedHolds'),
                                     job('apalache', 'Counterexample', steps=2)])
        self.assertEqual(len(differences), 1)
        self.assertIn('outcome differs', differences[0])
        differences, _, _, _ = compare([job('symbolic', 'Witness', steps=3),
                                     job('apalache', 'Witness', steps=4)])
        self.assertIn('shortest trace length differs', differences[0])

    def test_agreement_does_not_override_an_expected_counterexample(self):
        jobs = [dict(job(engine, 'BoundedHolds'), expected='Counterexample', bound=10)
                for engine in ('symbolic', 'apalache')]
        differences, _, _, comparable = compare(jobs, 10)
        self.assertEqual(comparable, 1)
        self.assertEqual(len(differences), 2)
        self.assertTrue(all('expected Counterexample' in difference for difference in differences))
        jobs[1]['bound'] = 9
        self.assertIn('engine bounds', compare(jobs, 10)[0][0])


if __name__ == '__main__':
    unittest.main()
