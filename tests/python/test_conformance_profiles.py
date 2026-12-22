from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from scripts.conformance.check_conformance import ROOT, steps


class ProfileCommandTests(unittest.TestCase):
    def test_profiles_isolate_rust_tests_and_discover_all_python_modules(self):
        for profile in ('fast', 'expanded', 'release'):
            with self.subTest(profile=profile):
                commands = dict(steps(profile, Path('out'), 'java', 'lean'))
                self.assertEqual(commands["ci-scripts"], ["bun", "scripts/ci/test_scripts.ts"])
                self.assertEqual(commands['rust'], [
                    'cargo', 'nextest', 'run', '--release', '--locked', '--offline', '--profile', 'full',
                ])
                self.assertEqual(commands['tooling'], [
                    sys.executable, '-B', '-m', 'unittest', 'discover', '-s', 'tests/python',
                ])

    def test_planned_python_options_exist_on_each_real_cli(self):
        # A profile can otherwise fail late, after spending minutes checking models.
        with tempfile.TemporaryDirectory() as directory:
            for name, command in steps('release', Path(directory), 'java', 'lean'):
                if command[0] != sys.executable or not command[1].endswith('.py'):
                    continue
                options = [arg for arg in command[2:] if arg.startswith('--')]
                if not options:
                    continue
                result = subprocess.run([*command[:2], '--help'], cwd=ROOT,
                                        capture_output=True, text=True, encoding='utf-8', timeout=30)
                self.assertEqual(result.returncode, 0, f'{name}: {result.stderr}')
                for option in options:
                    self.assertIn(option, result.stdout, f'{name}: unsupported planned option {option}')


if __name__ == '__main__':
    unittest.main()
