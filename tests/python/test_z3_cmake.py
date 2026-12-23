import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import textwrap
import unittest
import zipfile
from unittest.mock import patch

from scripts.z3 import z3_cmake, z3_r2

ROOT = Path(__file__).resolve().parents[2]
SETUP_ACTION = ROOT / ".github/actions/setup-talia/action.yml"
REUSE_ACTION = ROOT / ".github/actions/reuse-z3/action.yml"
PINNED_CACHE_SHA = "55cc8345863c7cc4c66a329aec7e433d2d1c52a9"


def action_step_run(path, marker):
    text = path.read_text(encoding="utf-8")
    idx = text.index(marker)
    rest = text[idx:]
    match = re.search(r"(?m)^([ ]+)run: \|\n((?:\1[ ]+.*\n|\n)+)", rest)
    assert match is not None, f"no run block after {marker} in {path}"
    return textwrap.dedent(match.group(2))


CONFIGURE = ["/w/vendor/z3-build", "-B", "@B@", "-DZ3_BUILD_LIBZ3_SHARED=false",
             "-DCMAKE_INSTALL_PREFIX=@P@", "-DCMAKE_CXX_COMPILER=/usr/bin/c++",
             "-DCMAKE_BUILD_TYPE=Release"]


class Z3CmakeTests(unittest.TestCase):
    def setUp(self):
        self.temp = Path(tempfile.mkdtemp())
        self.addCleanup(lambda: shutil.rmtree(self.temp, ignore_errors=True))
        self.build = self.temp / "build"
        self.prefix = self.temp / "out"
        self.args = [arg.replace("@B@", str(self.build)).replace("@P@", str(self.prefix))
                     for arg in CONFIGURE]

    def save(self, key):
        saved = self.temp / "cache" / hashlib.sha256(key.encode()).hexdigest()
        (saved / "lib").mkdir(parents=True)
        (saved / "include").mkdir()
        (saved / "lib/libz3.a").write_bytes(b"archive")
        (saved / "include/z3.h").write_text("header")
        (saved / "KEY").write_text(key)
        digest = hashlib.sha256(b"archive").hexdigest()
        (saved / "libz3.a.sha256").write_text(f"{digest}  lib/libz3.a\n")
        return saved

    def test_the_configure_call_is_read(self):
        source, build, defines, generator = z3_cmake.configure_parts(self.args)
        self.assertEqual((source, build, generator), (Path("/w/vendor/z3-build"), self.build, None))
        self.assertEqual(z3_cmake.prefix_of(defines), str(self.prefix))

    def test_a_saved_z3_with_the_same_key_is_installed_and_no_cmake_runs(self):
        self.save("key\n")
        with patch.dict(os.environ, TALIA_PREBUILT_Z3_DIR=str(self.temp / "cache")), \
                patch.object(z3_cmake, "key_of", return_value="key\n"), \
                patch.object(z3_cmake, "run_real") as real, patch("sys.stderr"):
            self.assertEqual(z3_cmake.main(self.args), 0)
            self.assertEqual(z3_cmake.main(["--build", str(self.build), "--target", "install"]), 0)
        real.assert_not_called()
        self.assertEqual((self.prefix / "lib/libz3.a").read_bytes(), b"archive")
        self.assertEqual((self.prefix / "include/z3.h").read_text(), "header")

    def test_any_other_key_or_no_folder_builds_from_source(self):
        self.save("other key\n")
        for environ, key in (({}, "key\n"),
                             ({"TALIA_PREBUILT_Z3_DIR": str(self.temp / "cache")}, "key\n"),
                             ({"TALIA_PREBUILT_Z3_DIR": str(self.temp / "cache")}, None)):
            with self.subTest(environ=environ, key=key), patch.dict(os.environ, environ), \
                    patch.object(z3_cmake, "key_of", return_value=key), \
                    patch.object(z3_cmake, "run_real", return_value=0) as real, patch("sys.stderr"):
                os.environ.pop("TALIA_PREBUILT_Z3_DIR", None) if not environ else None
                self.assertEqual(z3_cmake.main(self.args), 0)
                build = ["--build", str(self.build), "--target", "install"]
                self.assertEqual(z3_cmake.main(build), 0)
                self.assertEqual([call.args[0] for call in real.call_args_list], [self.args, build])
                self.assertFalse((self.prefix / "lib").exists())

    def test_the_dist_profile_always_builds_z3_from_source(self):
        self.save("key\n")
        dist = self.temp / "target/dist/build/z3-sys-0/out"
        args = [arg.replace(str(self.prefix), str(dist)) for arg in self.args]
        with patch.dict(os.environ, TALIA_PREBUILT_Z3_DIR=str(self.temp / "cache")), \
                patch.object(z3_cmake, "key_of", return_value="key\n"), \
                patch.object(z3_cmake, "run_real", return_value=0) as real, patch("sys.stderr"):
            self.assertEqual(z3_cmake.main(args), 0)
        real.assert_called_once_with(args)
        self.assertFalse((self.build / z3_cmake.MARK).exists())
        for prefix, profile in (("/t/dist/build/z3-sys-1/out", "dist"),
                                ("/t/x86_64-unknown-linux-gnu/dist/build/z3-sys-1/out", "dist"),
                                ("/t/release/build/z3-sys-1/out", "release")):
            self.assertEqual(z3_cmake.profile_of(prefix), profile)

    def test_a_changed_saved_archive_builds_from_source_with_a_message(self):
        saved = self.save("key\n")
        (saved / "lib/libz3.a").write_bytes(b"changed")
        with patch.dict(os.environ, TALIA_PREBUILT_Z3_DIR=str(self.temp / "cache")), \
                patch.object(z3_cmake, "key_of", return_value="key\n"), \
                patch.object(z3_cmake, "run_real", return_value=0) as real, \
                patch("sys.stderr") as err:
            self.assertEqual(z3_cmake.main(self.args), 0)
        real.assert_called_once_with(self.args)
        self.assertFalse((self.build / z3_cmake.MARK).exists())
        self.assertIn("not", "".join(call.args[0] for call in err.write.call_args_list))

    def test_the_key_holds_the_entry_cmake_file(self):
        z3 = self.temp / "vendor/z3"
        (self.temp / "vendor/z3-build").mkdir(parents=True)
        z3.mkdir()
        (z3 / "CMakeLists.txt").write_text("project(Z3)")
        entry = self.temp / "vendor/z3-build/CMakeLists.txt"
        keys = []
        for text in ("add_subdirectory(../z3 z3)", "set(Z3_X ON)\nadd_subdirectory(../z3 z3)"):
            entry.write_text(text)
            with patch.object(z3_cmake.subprocess, "run") as run:
                run.side_effect = [type("R", (), {"stdout": "\nabc\n"})(),
                                   type("R", (), {"stdout": ""})()]
                with patch.object(z3_cmake, "first_line", return_value="v"):
                    keys.append(z3_cmake.key_of(entry.parent, [], None))
        self.assertNotEqual(keys[0], keys[1])
        self.assertIn("z3-build/CMakeLists.txt", keys[0])

    def test_an_unpacked_z3_cannot_use_the_enclosing_repository_commit(self):
        source = self.temp / "vendor/z3-build"
        source.mkdir(parents=True)
        (source / "CMakeLists.txt").write_text("add_subdirectory(../z3 z3)")
        z3 = source.parent / "z3"
        z3.mkdir()
        (z3 / "CMakeLists.txt").write_text("project(Z3)")
        with patch.object(z3_cmake.subprocess, "run") as run:
            run.return_value.stdout = "vendor/z3/\nabc\n"
            self.assertIsNone(z3_cmake.key_of(source, [], None))
            run.assert_called_once_with(
                ["git", "-C", str(z3), "rev-parse", "--show-prefix", "HEAD"],
                capture_output=True, text=True, check=True,
            )

    def test_the_key_needs_a_clean_vendor_z3(self):
        self.assertIsNone(z3_cmake.key_of(self.temp / "z3-build", [], None))


    def test_cache_publish_needs_a_writable_directory_and_reports_rename_errors(self):
        script = self.temp / "build/z3-sys-test"
        prefix = script / "out"
        (prefix / "lib").mkdir(parents=True)
        (prefix / "lib/libz3.a").write_bytes(b"archive")
        (prefix / "include").mkdir()
        (script / "stderr").write_text(
            f'running: cd "{prefix}" && "cmake" "{self.temp / "vendor/z3-build"}" '
            f'-B "{prefix / "build"}" -DCMAKE_INSTALL_PREFIX="{prefix}" -DCMAKE_BUILD_TYPE=Release\n'
        )
        rename = Path.rename

        def require_writable(folder, target):
            if not folder.stat().st_mode & 0o200:
                raise PermissionError("read-only directory")
            return rename(folder, target)

        cache = self.temp / "cache"
        with patch.object(z3_cmake, "key_of", return_value="test"):
            with patch.object(Path, "rename", side_effect=PermissionError("denied")):
                with self.assertRaises(PermissionError):
                    z3_cmake.save_from(script, cache)
            self.assertEqual(list(cache.iterdir()), [])
            with patch.object(Path, "rename", require_writable):
                z3_cmake.save_from(script, cache)
        saved = cache / hashlib.sha256(b"test").hexdigest()
        self.assertTrue(z3_cmake.archive_intact(saved))
        self.assertFalse(saved.stat().st_mode & 0o222)

    def test_publisher_and_reader_round_trip_both_profiles(self):
        source = self.temp / "vendor/z3-build"
        license_file = source.parent / "z3/LICENSE.txt"
        license_file.parent.mkdir(parents=True)
        license_file.write_text("license")
        for profile in ("debug", "release"):
            key = f"-DCMAKE_BUILD_TYPE={profile.title()}\n"
            entry = self.save(key)
            (entry / "private").write_text("excluded")
            remote = self.temp / "object.zip"
            pins = self.temp / "pins.json"

            def transfer(name, checksum, archive, *, upload=False):
                if upload:
                    shutil.copyfile(archive, remote)
                    pins.write_text(json.dumps({name: checksum}))
                else:
                    shutil.copyfile(remote, archive)

            restored = self.temp / "restored"
            with patch.object(z3_r2, "identity", return_value=profile), \
                    patch.object(z3_r2, "PINS", pins), patch.object(z3_r2, "transfer", transfer):
                z3_r2.publish(source, profile, entry.parent)
                z3_r2.restore(source, profile, restored)
            target = restored / entry.name
            self.assertTrue(z3_cmake.cache_entry_intact(target))
            self.assertEqual((target / "LICENSE.txt").read_text(), "license")
            self.assertFalse((target / "private").exists())
            shutil.rmtree(entry)

    @patch.dict("os.environ", GITHUB_ACTIONS="false")
    def test_unpinned_or_unavailable_build_falls_back(self):
        pins = self.temp / "pins.json"
        cache = self.temp / "restored"
        with patch.object(z3_r2, "PINS", pins), patch.object(z3_r2, "identity", return_value="key"), \
                patch.object(z3_r2, "transfer", side_effect=subprocess.CalledProcessError(22, "curl")) as fetch:
            pins.write_text("{}")
            z3_r2.restore(self.temp, "release", cache)
            pins.write_text(json.dumps({"other": "a" * 64}))
            z3_r2.restore(self.temp, "release", cache)
            fetch.assert_not_called()
            pins.write_text(json.dumps({"key": "a" * 64}))
            status = z3_r2.restore(self.temp, "release", cache)
            self.assertIn("Restore failed", status)
            fetch.assert_called_once()
        self.assertFalse(cache.exists())

    def test_archive_requires_independent_pin_and_safe_layout(self):
        entry = self.save("key")
        archive = self.temp / "package.zip"
        license_file = self.temp / "LICENSE.txt"
        license_file.write_text("test")
        checksum = z3_r2.package(entry, license_file, archive)
        cache = self.temp / "cache2"
        with self.assertRaisesRegex(ValueError, "checksum mismatch"):
            z3_r2.install(archive, "0" * 64, cache)
        with zipfile.ZipFile(archive, "a") as z:
            z.writestr("../escape", "bad")
        with self.assertRaisesRegex(ValueError, "layout"):
            z3_r2.install(archive, z3_cmake.file_digest(archive), cache)
        self.assertNotEqual(checksum, z3_cmake.file_digest(archive))
        self.assertFalse((cache / "escape").exists())

    def test_transfer_keeps_secret_out_of_argv_and_environment(self):
        with patch.dict(os.environ, R2_ACCOUNT_ID="a"*32, R2_ACCESS_KEY_ID="b"*32,
                        R2_SECRET_ACCESS_KEY="c"*64), patch.object(subprocess, "run") as run:
            z3_r2.transfer("linux/x86_64/release", "d"*64, self.temp / "download")
            self.assertNotIn("c"*64, str(run.call_args.args))
            self.assertNotIn("R2_SECRET_ACCESS_KEY", run.call_args.kwargs["env"])
            self.assertNotIn("--upload-file", run.call_args.args[0])

    def test_cache_workflow_boundaries(self):
        setup = SETUP_ACTION.read_text()
        self.assertIn(f"uses: actions/cache@{PINNED_CACHE_SHA}", setup)
        self.assertIn("!target/**/build/z3-sys-*", setup)
        self.assertNotIn("actions/cache/restore", setup)
        self.assertNotIn("actions/cache/save", REUSE_ACTION.read_text())
        for name in ["ci", "gate-platform"]:
            text = (ROOT / f".github/workflows/{name}.yml").read_text()
            self.assertNotIn("z3_r2.py publish", text)
            if name == "ci":
                self.assertNotIn("Z3_R2_", text)
                self.assertEqual(text.count("z3_r2.py restore-public release"), text.count('z3-cache: "true"'))
                continue
            steps = text.split("- name: Restore pinned Z3 from private R2")[1:]
            self.assertEqual(len(steps), text.count('z3-cache: "true"'))
            self.assertTrue(steps)
            for step in steps:
                guard = step.splitlines()[1]
                self.assertIn("github.ref_protected", guard)
                self.assertIn("vars.TALIA_Z3_TRUSTED_REF", guard)
                self.assertNotIn("pull_request", guard)
                self.assertIn("github.event_name == 'push'", guard)
                self.assertIn("github.event_name == 'workflow_dispatch'", guard)
        publisher = (ROOT / ".github/workflows/z3-publish.yml").read_text()
        self.assertIn("z3-publish", publisher)
        self.assertIn("github.ref_protected", publisher)
        self.assertNotIn("pull_request", publisher)
        self.assertNotIn("push:", publisher)
        pins = json.loads(z3_r2.PINS.read_text())
        self.assertIsInstance(pins, dict)
        for name, checksum in pins.items():
            self.assertRegex(name, r"^(linux|darwin)/[a-zA-Z0-9_]+/(release|debug)/[a-f0-9]{64}$")
            self.assertRegex(checksum, r"^[a-f0-9]{64}$")

    def test_publisher_checks_credentials_before_build(self):
        path = ROOT / ".github/workflows/z3-publish.yml"
        workflow = path.read_text()
        self.assertLess(workflow.index("Check publisher configuration"), workflow.index("cargo +"))
        check = action_step_run(path, "Check publisher configuration")
        values = dict(ACCOUNT="a" * 32, ACCESS="b" * 32, SECRET="c" * 64)
        for key in [None, *values]:
            with self.subTest(missing=key):
                env = {k: v for k, v in values.items() if k != key}
                result = subprocess.run(["bash", "-c", check], env=env, capture_output=True, text=True)
                self.assertEqual(result.returncode, int(key is not None))
                for value in values.values():
                    self.assertNotIn(value, result.stdout + result.stderr)

    @unittest.skipUnless(shutil.which("act"), "requires nektos/act")
    def test_publisher_inputs_with_act(self):
        workflow = (ROOT / ".github/workflows/z3-publish.yml").read_text()
        step = workflow.split("    steps:\n", 1)[1].split("      - uses:", 1)[0]
        self.assertEqual(step.count("      - name:"), 1)
        (self.temp / "probe.yml").write_text(
            "on: workflow_dispatch\njobs:\n  check:\n    runs-on: ubuntu-latest\n    steps:\n" + step
        )
        cmd = ["act", "workflow_dispatch", "-W", "probe.yml", "-P", "ubuntu-latest=-self-hosted",
               "--action-offline-mode", "--no-cache-server", "--var", "Z3_R2_ACCOUNT_ID=" + "a" * 32,
               "-s", "Z3_R2_ACCESS_KEY_ID=" + "b" * 32, "-s", "Z3_R2_SECRET_ACCESS_KEY=" + "c" * 64]
        for missing in (False, True):
            with self.subTest(missing_secret=missing):
                result = subprocess.run(cmd[:-2] if missing else cmd, cwd=self.temp, timeout=30,
                                        env={"HOME": str(self.temp), "PATH": os.environ["PATH"]},
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, int(missing), result.stdout + result.stderr)
                if missing:
                    self.assertIn("Check the Z3 account ID", result.stdout + result.stderr)

if __name__ == "__main__":
    unittest.main()
