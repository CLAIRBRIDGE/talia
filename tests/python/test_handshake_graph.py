import unittest

from scripts.conformance.validate_handshake import decode


class HandshakeMappingTests(unittest.TestCase):
    def test_state_mapping_preserves_the_boolean_payload(self):
        self.assertEqual(decode('/\\ c = 0\n/\\ x = TRUE\n/\\ p = 1'), (1, 0, True))
        fields = ('v_handshake__p', 'v_handshake__c', 'v_handshake__x')
        self.assertEqual(decode('/\\ v_handshake__p = 1\n/\\ v_handshake__c = 0\n/\\ v_handshake__x = TRUE',
                                fields), (1, 0, True))

    def test_integer_boolean_confusion_cannot_pass(self):
        with self.assertRaisesRegex(ValueError, 'wrong type'):
            decode('/\\ p = TRUE\n/\\ c = 0\n/\\ x = TRUE')
        with self.assertRaisesRegex(ValueError, 'wrong type'):
            decode('/\\ p = 0\n/\\ c = 0\n/\\ x = 1')

    def test_extra_or_duplicate_fields_cannot_be_ignored(self):
        with self.assertRaisesRegex(ValueError, 'unexpected'):
            decode('/\\ p = 0\n/\\ c = 0\n/\\ x = FALSE\n/\\ extra = 1')
        with self.assertRaisesRegex(ValueError, 'unsupported'):
            decode('/\\ p = 0\n/\\ p = 1\n/\\ c = 0\n/\\ x = FALSE')


if __name__ == '__main__':
    unittest.main()
