import copy
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from scripts.conformance.verify_public_sources import MANIFEST, verify


class ProvenanceTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.manifest = copy.deepcopy(json.loads(MANIFEST.read_text(encoding='utf-8')))
        self.manifest['files'] = self.manifest['files'][:1]
        self.manifest['adaptations'] = []
        source = self.manifest['files'][0]
        self.data = (MANIFEST.parent / source['path']).read_bytes()
        self.local = self.root / source['path']
        self.local.parent.mkdir()
        self.local.write_bytes(self.data)
        self.path = self.root / 'sources.json'

    def save(self):
        self.path.write_text(json.dumps(self.manifest), encoding='utf-8')

    def test_archived_public_bytes_match_both_hashes(self):
        self.assertTrue(verify()['passed'])

    def test_corruption_cannot_pass_the_local_gate(self):
        self.save()
        self.local.write_bytes(self.data + b'\n')
        with self.assertRaisesRegex(ValueError, 'bytes changed'):
            verify(self.path)

    def test_moving_url_and_unpinned_revision_are_rejected(self):
        self.manifest['files'][0]['source_url'] = 'https://raw.githubusercontent.com/tlaplus/Examples/master/file'
        self.save()
        with self.assertRaisesRegex(ValueError, 'not pinned'):
            verify(self.path)
        self.manifest['upstream_git_commit'] = None
        self.save()
        with self.assertRaisesRegex(ValueError, 'immutable Git commit'):
            verify(self.path)

    def test_duplicate_and_parent_paths_are_rejected(self):
        self.manifest['files'].append(copy.deepcopy(self.manifest['files'][0]))
        self.save()
        with self.assertRaisesRegex(ValueError, 'duplicate'):
            verify(self.path)
        self.manifest['files'][0]['path'] = '../outside'
        self.save()
        with self.assertRaisesRegex(ValueError, 'unsafe source path'):
            verify(self.path)

    def test_online_gate_binds_raw_bytes_to_the_commit_tree(self):
        self.save()
        source = self.manifest['files'][0]
        revision = {'sha': self.manifest['upstream_git_commit'], 'tree': {'sha': 'a' * 40}}
        tree = {'sha': 'a' * 40, 'truncated': False, 'tree': [
            {'path': source['upstream_path'], 'type': 'blob', 'sha': source['git_blob_sha1']}]}

        def responses(raw=self.data):
            return [io.BytesIO(json.dumps(revision).encode()), io.BytesIO(json.dumps(tree).encode()), io.BytesIO(raw)]

        with patch('scripts.conformance.verify_public_sources.urlopen', side_effect=responses()):
            self.assertTrue(verify(self.path, online=True)['passed'])
        with patch('scripts.conformance.verify_public_sources.urlopen', side_effect=responses(b'changed upstream bytes')):
            with self.assertRaisesRegex(ValueError, 'raw bytes differ'):
                verify(self.path, online=True)
        tree['tree'][0]['sha'] = '0' * 40
        with patch('scripts.conformance.verify_public_sources.urlopen', side_effect=responses()):
            with self.assertRaisesRegex(ValueError, 'recorded blob'):
                verify(self.path, online=True)


if __name__ == '__main__':
    unittest.main()
