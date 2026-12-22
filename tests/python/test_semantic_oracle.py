import json
from pathlib import Path
import tempfile
import unittest

from scripts.conformance.validate_semantics import differences, expected_graph, read_graph


class SemanticOracleTests(unittest.TestCase):
    def test_swap_has_two_states_and_two_opposite_edges(self):
        before, after = (False, True, True), (True, False, True)
        self.assertEqual(expected_graph(('y', 'x'), (False, True)),
                         ({before, after}, {(before, after), (after, before)}, {before}))

    def test_partial_copy_then_self_loop_preserves_omitted_cells(self):
        before, after = (False, True, True), (True, True, True)
        self.assertEqual(expected_graph(('y', 'omit'), (False, True)),
                         ({before, after}, {(before, after), (after, after)}, {before}))

    def test_empty_update_is_an_explicit_self_loop(self):
        state = (False, True, True)
        self.assertEqual(expected_graph(('omit', 'omit'), (False, True)),
                         ({state}, {(state, state)}, {state}))

    def test_comparison_detects_missing_edges_and_wrong_initial_state(self):
        states, edges, initial = expected_graph(('y', 'x'), (False, True))
        self.assertEqual(set(differences((states, edges, initial), (states, set(), states))),
                         {'transitions', 'initial_states'})

    def test_dot_reader_decodes_values_and_rejects_unknown_endpoints(self):
        label = json.dumps('/\\ v_x = FALSE\n/\\ v_y = TRUE\n/\\ v_z = TRUE')
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'graph.dot'
            path.write_text(f'strict digraph {{\n1 [label={label},style = filled];\n1 -> 1;\n}}', encoding='utf-8')
            self.assertEqual(read_graph(path), expected_graph(('omit', 'omit'), (False, True)))
            path.write_text(path.read_text(encoding='utf-8').replace('1 -> 1', '1 -> 2'), encoding='utf-8')
            with self.assertRaisesRegex(ValueError, 'unknown endpoint'):
                read_graph(path)


if __name__ == '__main__':
    unittest.main()
