from pathlib import Path
import unittest

from scripts.conformance.jugs_graph import Graph, check_trace, compare, read_graph, state_values, trace

FIXTURES = Path(__file__).parents[1] / 'fixtures/graphs'


class JugsGraphTests(unittest.TestCase):
    def test_graph_mapping_ignores_fingerprints_order_and_duplicate_edges(self):
        reference = read_graph(FIXTURES / 'jugs-reference.dot', False)
        generated = read_graph(FIXTURES / 'jugs-generated.dot', True)
        self.assertEqual(compare(reference, generated),
                         {'states': 2, 'transitions': 3, 'initial_states': 1, 'equivalent': True})

    def test_same_states_with_a_missing_edge_are_not_equivalent(self):
        reference = read_graph(FIXTURES / 'jugs-reference.dot', False)
        missing = Graph(reference.states, {((0, 0), (0, 0)), ((4, 3), (4, 3))}, reference.initial)
        with self.assertRaisesRegex(ValueError, 'edges differ'):
            compare(reference, missing)

    def test_changed_initial_state_is_not_equivalent(self):
        reference = read_graph(FIXTURES / 'jugs-reference.dot', False)
        changed = Graph(reference.states, reference.edges, {(4, 3)})
        with self.assertRaisesRegex(ValueError, 'initial differ'):
            compare(reference, changed)

    def test_state_parser_keeps_integers_and_rejects_duplicate_or_unknown_fields(self):
        self.assertEqual(state_values('/\\ big = -1\n/\\ small = 30', False), (-1, 30))
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            state_values('/\\ big = 0\n/\\ big = 1\n/\\ small = 0', False)
        with self.assertRaisesRegex(ValueError, 'expected exactly'):
            state_values('/\\ big = 0\n/\\ small = 0\n/\\ extra = 0', False)

    def test_only_state_messages_are_decoded_as_trace_steps(self):
        output = ('@!@!@STARTMSG 2216:4 @!@!@\n'
                  '1: <Initial predicate>\n/\\ v_big = 0\n/\\ v_small = 0\n'
                  '@!@!@ENDMSG 2216 @!@!@\n')
        self.assertEqual(trace(output, True), [(0, 0)])
        with self.assertRaisesRegex(ValueError, 'did not supply'):
            trace('tool failed', True)

    def test_witness_must_follow_graph_and_be_shortest(self):
        graph = read_graph(FIXTURES / 'jugs-reference.dot', False)
        target = lambda state: state[0] == 4
        self.assertEqual(check_trace([(0, 0), (4, 3)], graph, target)['steps'], 1)
        with self.assertRaisesRegex(ValueError, 'not shortest'):
            check_trace([(0, 0), (0, 0), (4, 3)], graph, target)
        with self.assertRaisesRegex(ValueError, 'outside'):
            check_trace([(0, 0), (4, 0)], graph, target)
        with self.assertRaisesRegex(ValueError, 'intended target'):
            check_trace([(0, 0)], graph, target)


if __name__ == '__main__':
    unittest.main()
