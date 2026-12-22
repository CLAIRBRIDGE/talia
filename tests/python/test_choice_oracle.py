import unittest

from scripts.conformance.validate_choices import expected_graph, family, successors


class ChoiceOracleTests(unittest.TestCase):
    def test_disabled_paths_have_no_explicit_next_edges(self):
        case = {'kind': 'guarded', 'left': 'never', 'right': 'never'}
        initial = (False, False, True)
        self.assertEqual(expected_graph(case, initial[:2]), ({initial}, set(), {initial}))

    def test_independent_enabled_paths_form_the_square(self):
        case = {'kind': 'guarded', 'left': 'always', 'right': 'always'}
        states, edges, initial = expected_graph(case, (False, False))
        self.assertEqual(len(states), 4)
        self.assertEqual(len(edges), 8)
        self.assertEqual(initial, {(False, False, True)})
        self.assertNotIn(((False, False, True), (True, True, True)), edges)

    def test_outer_guard_disables_the_whole_choice(self):
        case = {'kind': 'guarded', 'left': 'always', 'right': 'always', 'outer': True}
        self.assertEqual(successors(case, (False, True, True)), set())
        self.assertEqual(successors(case, (True, False, True)), {(False, False, True), (True, True, True)})

    def test_empty_and_boolean_finite_domains(self):
        self.assertEqual(successors({'kind': 'finite', 'domain': []}, (False, False, True)), set())
        self.assertEqual(successors({'kind': 'finite', 'domain': [False, True]}, (False, False, True)),
                         {(False, False, True), (True, False, True)})

    def test_family_size_is_explicit_and_names_unique(self):
        cases = family()
        self.assertEqual(len(cases), 24)
        self.assertEqual(len({case['name'] for case in cases}), 24)


if __name__ == '__main__':
    unittest.main()
