import unittest

from scripts.conformance.validate_emitted_syntax import accepted


class SanyResultTests(unittest.TestCase):
    def test_requires_completed_semantic_analysis_of_the_actual_module(self):
        self.assertTrue(accepted(0, 'Semantic processing of module Model\n', 'Model'))
        self.assertFalse(accepted(0, 'Parsing file Model.tla\n', 'Model'))
        self.assertFalse(accepted(0, 'Semantic processing of module Integers\n', 'Model'))

    def test_semantic_errors_and_timeouts_cannot_pass(self):
        processed = 'Semantic processing of module Model\n'
        self.assertFalse(accepted(0, processed + '*** Errors: 1\n', 'Model'))
        self.assertFalse(accepted(0, processed + '*** Abort messages: 1\n', 'Model'))
        self.assertFalse(accepted(None, processed, 'Model'))
        self.assertFalse(accepted(255, processed, 'Model'))


if __name__ == '__main__':
    unittest.main()
