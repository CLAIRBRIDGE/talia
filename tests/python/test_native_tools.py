import os
from pathlib import Path
import unittest
from unittest.mock import patch

from scripts.build.native_tools import cargo_binary, executable_name, lean_default, target_is_windows


class NativeToolsTests(unittest.TestCase):
    def test_native_executable_suffix(self):
        self.assertEqual(executable_name('talia', windows=True), 'talia.exe')
        self.assertEqual(executable_name('talia', windows=False), 'talia')
        self.assertEqual(executable_name('talia', target_triple='x86_64-pc-windows-msvc'), 'talia.exe')
        self.assertEqual(executable_name('talia', target_triple='aarch64-apple-darwin'), 'talia')
        self.assertTrue(target_is_windows('x86_64-pc-windows-msvc'))
        self.assertFalse(target_is_windows('x86_64-unknown-linux-gnu'))

    def test_build_paths_honor_target_dir_and_profile(self):
        root = Path('/project')
        with patch.dict(os.environ, {'CARGO_TARGET_DIR': 'build cache'}):
            self.assertEqual(cargo_binary(root, 'talia', 'release'), root / 'build cache/release' / executable_name('talia'))
        isolated = Path.cwd() / 'isolated'
        self.assertEqual(cargo_binary(root, 'pilot', target=isolated),
                         isolated / 'debug' / executable_name('pilot'))
        self.assertEqual(
            cargo_binary(root, 'talia', 'release', target=isolated,
                         target_triple='x86_64-pc-windows-msvc'),
            isolated / 'x86_64-pc-windows-msvc/release/talia.exe')

    def test_lean_default_uses_the_linux_bundle_on_linux(self):
        root = Path('/project')
        with patch.dict(os.environ, {}, clear=True), \
             patch('scripts.build.native_tools.sys.platform', 'linux'), \
             patch.object(Path, 'is_file', return_value=True):
            self.assertEqual(
                lean_default(root),
                str(root / '.tools/lean-4.24.0-linux/bin/lean'),
            )


if __name__ == '__main__':
    unittest.main()
