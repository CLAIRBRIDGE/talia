import unittest

from scripts.conformance.validate_backend_parity import legacy_domain_failure, legacy_ordering_failure


class LegacyOrderingControlTests(unittest.TestCase):
    diagnostic = ("Semantic processing of module Model\n"
                  "*** Errors: 1\nUnknown operator: `def_workers'.\n")

    def test_completed_known_ordering_failure_is_required(self):
        self.assertTrue(legacy_domain_failure(
            {'returncode': 0, 'accepted': False}, self.diagnostic))

    def test_timeout_or_process_failure_cannot_satisfy_the_control(self):
        for code in (None, 1, 255):
            with self.subTest(returncode=code):
                self.assertFalse(legacy_domain_failure(
                    {'returncode': code, 'accepted': False}, self.diagnostic))

    def test_unrelated_error_or_success_cannot_satisfy_the_control(self):
        result = {'returncode': 0, 'accepted': False}
        for output in ('', self.diagnostic.replace('def_workers', 'another_name'),
                       self.diagnostic.replace('*** Errors: 1', '*** Errors: 2')):
            with self.subTest(output=output):
                self.assertFalse(legacy_domain_failure(result, output))
        self.assertFalse(legacy_domain_failure(
            {'returncode': 0, 'accepted': True}, self.diagnostic))

    def test_generalized_ordering_failure_accepts_only_generated_names(self):
        result = {'returncode': 0, 'accepted': False}
        output = ("Semantic processing of module Model\nSemantic errors:\n\n"
                  "*** Errors: 2\n\n"
                  "Unknown operator: `def_countdown'.\n"
                  "Unknown operator: `local_generated_7'.\n")
        self.assertTrue(legacy_ordering_failure(result, output))
        self.assertFalse(legacy_ordering_failure(
            result, output.replace('def_countdown', 'user_operator')))
        self.assertFalse(legacy_ordering_failure(
            result, output.replace('*** Errors: 2', '*** Errors: 3')))


if __name__ == '__main__':
    unittest.main()
