import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from experiments.emitter import certify as scalar_certify
from scripts.conformance.check_compiled import ROOT
from scripts.conformance.validate_backend_faults import (
    MUTATIONS, PRUNE_TEMP_ENV, V1_104_MUTATIONS, cleanup_backend_target,
    create_fresh_out_dir, evaluate_mutant, latest_build_mtime_ns,
    prune_temp_enabled, remove_owned_dir, remove_owned_file,
    require_unique_binary, write_fresh_source)


class BackendFaultTests(unittest.TestCase):
    def test_v1_104_keeps_all_fourteen_gap_controls(self):
        self.assertEqual(len(V1_104_MUTATIONS), 14)
        self.assertTrue(V1_104_MUTATIONS.issubset({mutation.name for mutation in MUTATIONS}))

    def test_mutations_have_unique_anchors_and_existing_models(self):
        names = [mutation.name for mutation in MUTATIONS]
        self.assertEqual(len(names), len(set(names)))
        for mutation in MUTATIONS:
            with self.subTest(name=mutation.name):
                source = (ROOT / mutation.path).read_text(encoding='utf-8')
                self.assertEqual(source.count(mutation.before), 1)
                self.assertNotEqual(mutation.before, mutation.after)
                self.assertTrue((ROOT / mutation.source).is_file())
                if mutation.check == 'compile_error':
                    self.assertIsNone(mutation.property)
                    self.assertIsNotNone(mutation.text)
                elif mutation.check == 'declaration_source':
                    self.assertIsNotNone(mutation.declaration)
                    self.assertNotEqual(mutation.correct_line, mutation.mutant_line)
                else:
                    self.assertIsNotNone(mutation.property)
                    self.assertIsNotNone(mutation.outcome)
                if mutation.check == 'expectation':
                    self.assertIsNotNone(mutation.mutant_expected)

    def test_fresh_source_advances_past_build_floor_without_future_timestamp(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'rules.isle'
            path.write_bytes(b'original')
            real_mtime = path.stat().st_mtime_ns
            clock = [real_mtime + 60_000_000_000]
            sleeps = []

            def fake_now():
                return clock[0]

            def fake_sleep(seconds):
                sleeps.append(seconds)
                clock[0] += int(seconds * 1_000_000_000)

            build_floor = real_mtime + 60_000_000_000
            mutated_ns = write_fresh_source(
                path, b'mutated', build_floor, now_ns=fake_now, sleep=fake_sleep)
            self.assertGreater(mutated_ns, build_floor)
            self.assertEqual(path.stat().st_mtime_ns, mutated_ns)
            self.assertLessEqual(mutated_ns, clock[0])
            self.assertTrue(sleeps)

            after_build_floor = mutated_ns + 5_000_000_000
            clock[0] = after_build_floor
            restored_ns = write_fresh_source(
                path, b'original', after_build_floor, now_ns=fake_now, sleep=fake_sleep)
            self.assertGreater(restored_ns, after_build_floor)
            self.assertGreater(restored_ns, mutated_ns)
            self.assertLessEqual(restored_ns, clock[0])

    def test_latest_build_mtime_includes_build_script_and_fingerprint_stamps(self):
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory) / 'cargo-target'
            binary = target / 'debug/talia'
            invoked = target / 'debug/build/talia-abc/invoked.timestamp'
            fingerprint = target / 'debug/.fingerprint/talia-abc/dep-lib-talia'
            for file in (binary, invoked, fingerprint):
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(b'x')
            os.utime(binary, ns=(10_000_000_000, 10_000_000_000))
            os.utime(invoked, ns=(20_000_000_000, 20_000_000_000))
            os.utime(fingerprint, ns=(15_000_000_000, 15_000_000_000))
            self.assertEqual(latest_build_mtime_ns(target, binary), 20_000_000_000)

    def test_unique_binary_guard_rejects_control_or_duplicate_mutant_hash(self):
        seen = {'aaa': 'control'}
        with self.assertRaisesRegex(ValueError, 'reused stale compiler binary identical to control'):
            require_unique_binary('reversed_implication', 'aaa', seen)
        require_unique_binary('drop_guard', 'bbb', seen)
        with self.assertRaisesRegex(ValueError, 'reused stale compiler binary identical to drop_guard'):
            require_unique_binary('reversed_implication', 'bbb', seen)

    def test_scalar_certify_stages_vendor_as_symlink_preserving_submodule_git(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / 'root'
            (root / '.git').mkdir(parents=True)
            (root / 'target').mkdir(parents=True)
            (root / 'pkg').mkdir(parents=True)
            (root / 'pkg/file.txt').write_text('ok\n', encoding='utf-8')
            submodule = root / 'vendor' / 'dep'
            submodule.mkdir(parents=True)
            (submodule / '.git').write_text('gitdir: ../../.git/modules/dep\n', encoding='utf-8')
            staged = Path(directory) / 'mutant-project'
            scalar_certify.stage_isolated_project(root, staged)
            self.assertFalse((staged / '.git').exists())
            self.assertFalse((staged / 'target').exists())
            self.assertTrue((staged / 'pkg/file.txt').is_file())
            self.assertTrue((staged / 'vendor').is_symlink())
            self.assertEqual((staged / 'vendor').resolve(), (root / 'vendor').resolve())
            self.assertTrue((staged / 'vendor' / 'dep' / '.git').is_file())

    def test_scalar_certify_mutations_enforce_unique_binaries_and_restore_pristine(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            root = base / 'root'
            project = base / 'project'
            target = base / 'main-target'
            out = base / 'out'
            out.mkdir()
            for tree in (root, project):
                (tree / 'mod').mkdir(parents=True)
                (tree / 'mod/a.txt').write_text('alpha before_one before_two', encoding='utf-8')
                (tree / 'mod/b.txt').write_text('beta before_three', encoding='utf-8')
            control = target / 'debug/talia'
            control.parent.mkdir(parents=True)
            control.write_bytes(b'control-bin')
            mutations = [
                ('drop_preservation', 'mod/a.txt', 'before_one', 'after_one'),
                ('discard_rhs', 'mod/a.txt', 'before_two', 'after_two'),
                ('unprimed_helper', 'mod/b.txt', 'before_three', 'after_three'),
            ]

            def check_ok(mutant, exporter, source, destination, lean, should_accept):
                return {'name': destination.name, 'matched': not should_accept}

            def build_reusing_control(proj, tgt, log):
                return control

            with self.assertRaisesRegex(ValueError, 'reused stale compiler binary identical to control'):
                scalar_certify.run_main_mutations(
                    root, project, target, control, control, root / 'mod/a.txt', out, Path('lean'),
                    mutations=mutations, build=build_reusing_control, check_fn=check_ok)
            self.assertEqual((project / 'mod/a.txt').read_bytes(), (root / 'mod/a.txt').read_bytes())

            builds = [b'bin-one', b'bin-two', b'bin-two']

            def build_duplicate_mutant(proj, tgt, log):
                control.write_bytes(builds.pop(0))
                return control

            with self.assertRaisesRegex(ValueError, 'reused stale compiler binary identical to discard_rhs'):
                scalar_certify.run_main_mutations(
                    root, project, target, control, control, root / 'mod/a.txt', out, Path('lean'),
                    mutations=mutations, build=build_duplicate_mutant, check_fn=check_ok)
            self.assertEqual((project / 'mod/a.txt').read_bytes(), (root / 'mod/a.txt').read_bytes())
            self.assertEqual((project / 'mod/b.txt').read_bytes(), (root / 'mod/b.txt').read_bytes())

            control.write_bytes(b'control-bin')
            distinct = [b'bin-one', b'bin-two', b'bin-three']
            seen_mtimes = []

            def build_distinct(proj, tgt, log):
                seen_mtimes.append(max((proj / 'mod/a.txt').stat().st_mtime_ns,
                                       (proj / 'mod/b.txt').stat().st_mtime_ns))
                control.write_bytes(distinct.pop(0))
                return control

            records = scalar_certify.run_main_mutations(
                root, project, target, control, control, root / 'mod/a.txt', out, Path('lean'),
                mutations=mutations, build=build_distinct, check_fn=check_ok)
            self.assertEqual([r['name'] for r in records], ['drop_preservation', 'discard_rhs', 'unprimed_helper'])
            self.assertEqual(seen_mtimes, sorted(seen_mtimes))
            self.assertEqual(len(set(seen_mtimes)), 3)
            self.assertEqual((project / 'mod/a.txt').read_bytes(), (root / 'mod/a.txt').read_bytes())
            self.assertEqual((project / 'mod/b.txt').read_bytes(), (root / 'mod/b.txt').read_bytes())

    def test_scalar_certify_mutations_have_unique_anchors(self):
        names = [name for name, _, _, _ in scalar_certify.MUTATIONS]
        self.assertEqual(len(names), len(set(names)))
        for name, rel, before, after in scalar_certify.MUTATIONS:
            with self.subTest(name=name):
                source = (ROOT / rel).read_text(encoding='utf-8')
                self.assertEqual(source.count(before), 1)
                self.assertNotEqual(before, after)

    def test_prune_temp_env_is_strict_opt_in(self):
        self.assertFalse(prune_temp_enabled({}))
        for value in ('', '0', 'false', 'true', 'yes'):
            with self.subTest(value=value):
                self.assertFalse(prune_temp_enabled({PRUNE_TEMP_ENV: value}))
        self.assertTrue(prune_temp_enabled({PRUNE_TEMP_ENV: '1'}))

    def test_create_fresh_out_dir_rejects_existing_dirs_and_symlinks(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            fresh = create_fresh_out_dir(base / 'fresh-out')
            self.assertTrue(fresh.is_dir())
            with self.assertRaises(FileExistsError):
                create_fresh_out_dir(base / 'fresh-out')
            dangling = base / 'dangling-out'
            dangling.symlink_to(base / 'nonexistent-target')
            with self.assertRaises(FileExistsError):
                create_fresh_out_dir(dangling)

    def test_evaluate_mutant_prunes_only_after_recording_hash_and_detection(self):
        compile_err_mutation = next(m for m in MUTATIONS if m.name == 'primed_read')
        tlc_mutation = next(m for m in MUTATIONS if m.name == 'drop_guard')
        args = argparse.Namespace(java='java', jar=Path('tla2tools.jar'))

        with tempfile.TemporaryDirectory() as directory:
            out = create_fresh_out_dir(Path(directory) / 'out')
            binary = out / 'primed_read-compiler'
            payload = b'unique-primed-read-binary'
            expected_sha = hashlib.sha256(payload).hexdigest()
            binary.write_bytes(payload)

            seen_during_run = []

            def fake_detected_run(command, capture_output, timeout):
                seen_during_run.append(Path(command[0]).is_file())
                return subprocess.CompletedProcess(
                    command, 2, b'', f'error: {compile_err_mutation.text}\n'.encode('utf-8'))

            with patch('scripts.conformance.validate_backend_faults.subprocess.run', side_effect=fake_detected_run):
                local_record = evaluate_mutant(
                    compile_err_mutation, binary, None, 'mut-sha', out, args, prune_binary=False)
            self.assertTrue(local_record['detected'])
            self.assertEqual(local_record['binary_sha256'], expected_sha)
            self.assertTrue(binary.is_file())

            with patch('scripts.conformance.validate_backend_faults.subprocess.run', side_effect=fake_detected_run):
                ci_record = evaluate_mutant(
                    compile_err_mutation, binary, None, 'mut-sha', out, args, prune_binary=True)
            self.assertEqual(seen_during_run, [True, True])
            self.assertTrue(ci_record['detected'])
            self.assertEqual(ci_record['binary_sha256'], expected_sha)
            self.assertIn(compile_err_mutation.text, ci_record['evidence'])
            self.assertTrue((out / 'primed_read-compile.log').is_file())
            self.assertFalse(binary.exists())

            missed_binary = out / 'primed_read-compiler'
            missed_binary.write_bytes(b'missed-binary')
            missed_sha = hashlib.sha256(b'missed-binary').hexdigest()

            def fake_missed_run(command, capture_output, timeout):
                return subprocess.CompletedProcess(command, 0, b'', b'')

            with patch('scripts.conformance.validate_backend_faults.subprocess.run', side_effect=fake_missed_run):
                missed_record = evaluate_mutant(
                    compile_err_mutation, missed_binary, None, 'mut-sha', out, args, prune_binary=True)
            self.assertFalse(missed_record['detected'])
            self.assertEqual(missed_record['binary_sha256'], missed_sha)
            self.assertTrue(missed_binary.is_file())

            failed_binary = out / 'drop_guard-compiler'
            failed_binary.write_bytes(b'failed-compile-binary')

            def fake_compile_failure(command, capture_output, timeout):
                return subprocess.CompletedProcess(command, 1, b'', b'compile failed')

            with patch('scripts.conformance.validate_backend_faults.subprocess.run', side_effect=fake_compile_failure):
                with self.assertRaisesRegex(ValueError, 'mutant did not produce a model'):
                    evaluate_mutant(
                        tlc_mutation, failed_binary, None, 'mut-sha', out, args, prune_binary=True)
            self.assertTrue(failed_binary.is_file())

    def test_owned_cleanup_limits_deletion_to_run_created_paths_and_backend_target(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            outside_dir = base / 'outside-dir'
            outside_dir.mkdir()
            outside_file = outside_dir / 'keep.txt'
            outside_file.write_text('keep\n', encoding='utf-8')
            out = create_fresh_out_dir(base / 'run-out')
            target = out / 'cargo-target'
            (target / 'debug').mkdir(parents=True)
            (target / 'debug/talia').write_bytes(b'bin')
            control = out / 'control-compiler'
            control.write_bytes(b'control')
            report = out / 'faults.json'
            report.write_text('{}\n', encoding='utf-8')
            symlink_file = out / 'link-file'
            symlink_file.symlink_to(outside_file)
            symlink_dir = out / 'link-dir'
            symlink_dir.symlink_to(outside_dir)

            with self.assertRaises(ValueError):
                remove_owned_dir(out, out)
            with self.assertRaises(ValueError):
                remove_owned_file(outside_file, out)
            with self.assertRaises(ValueError):
                remove_owned_dir(outside_dir, out)
            with self.assertRaises(ValueError):
                remove_owned_file(symlink_file, out)
            with self.assertRaises(ValueError):
                remove_owned_dir(symlink_dir, out)
            with self.assertRaises(ValueError):
                remove_owned_file(symlink_dir / 'keep.txt', out)
            self.assertTrue(outside_file.is_file())
            self.assertTrue(outside_dir.is_dir())

            cleanup_backend_target(target, out, prune=False)
            self.assertTrue(target.is_dir())
            cleanup_backend_target(target, out, prune=True)
            self.assertFalse(target.exists())
            self.assertTrue(control.is_file())
            self.assertTrue(report.is_file())

    def test_scalar_cleanup_removes_main_target_only_on_passed_ci_run_preserving_binaries(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            outside_target = base / 'shared-target'
            outside_target.mkdir()
            out = create_fresh_out_dir(base / 'scalar-out')
            main_target = out / 'main-target'
            (main_target / 'debug').mkdir(parents=True)
            (main_target / 'debug/talia').write_bytes(b'bin')
            evidence_files = [
                out / 'certification.json',
                out / 'swap_preserve/compiler',
                out / 'main_cli/talia',
                out / 'drop_preservation/talia',
            ]
            for file in evidence_files:
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(b'keep')

            scalar_certify.cleanup_scalar_target(main_target, out, True, prune=False)
            self.assertTrue(main_target.is_dir())

            scalar_certify.cleanup_scalar_target(main_target, out, False, prune=True)
            self.assertTrue(main_target.is_dir())

            with self.assertRaises(ValueError):
                scalar_certify.cleanup_scalar_target(outside_target, out, True, prune=True)
            self.assertTrue(outside_target.is_dir())

            scalar_certify.cleanup_scalar_target(main_target, out, True, prune=True)
            self.assertFalse(main_target.exists())
            for file in evidence_files:
                self.assertTrue(file.is_file(), f'missing preserved scalar artifact: {file}')

    def test_qualification_sets_prune_env_only_on_supplement_step(self):
        workflow = (ROOT / '.github/workflows/gate-platform.yml').read_text(encoding='utf-8')
        self.assertEqual(workflow.count(PRUNE_TEMP_ENV), 1)
        steps = workflow.split('\n      - ')
        holders = [step for step in steps if PRUNE_TEMP_ENV in step]
        self.assertEqual(len(holders), 1)
        self.assertIn('name: Run supplemental conformance', holders[0])
        self.assertIn(f"{PRUNE_TEMP_ENV}: '1'", holders[0])
        self.assertIn('--out artifacts/conformance', holders[0])


if __name__ == '__main__':
    unittest.main()
