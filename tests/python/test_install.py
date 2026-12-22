import hashlib
import os
import re
from pathlib import Path
import shlex
import shutil
import signal
import subprocess
import tarfile
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
INSTALLER = ROOT / "scripts/install.sh"
# Check the installer's default against the package version, without running Cargo.
PACKAGE = (ROOT / "Cargo.toml").read_text(encoding="utf-8").split("[package]", 1)[1].split("\n[", 1)[0]
FIXTURE_VERSION = re.search(r'^version = "([^"]+)"$', PACKAGE, re.MULTILINE).group(1)
X86 = "x86_64-unknown-linux-gnu"
ARM64 = "aarch64-unknown-linux-gnu"
MAC = "aarch64-apple-darwin"


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


class Installer(unittest.TestCase):
    def setUp(self):
        sandbox = tempfile.TemporaryDirectory(prefix="test-talia-install-")
        self.addCleanup(sandbox.cleanup)
        self.sandbox = Path(sandbox.name)
        self.release = self.sandbox / "release"
        self.bin = self.sandbox / "bin"
        self.tmp = self.sandbox / "tmp"
        self.home = self.sandbox / "home with spaces"
        for directory in (self.release, self.bin, self.tmp, self.home):
            directory.mkdir()
        self.root = self.home / ".local/opt/talia"
        self.env = dict(os.environ, HOME=str(self.home), TMPDIR=str(self.tmp),
                        TALIA_RELEASE_BASE_URL=self.release.as_uri(),
                        PATH=f"{self.bin}{os.pathsep}{os.environ['PATH']}")
        self.env.pop("TALIA_INSTALL_ROOT", None)
        self.env.pop("TALIA_BIN_DIR", None)
        self.link = self.home / ".local/bin/talia"
        self.env.pop("TALIA_VERSION", None)
        self.stub("uname", 'case "$1" in -s) echo Linux;; -m) echo x86_64;; *) exit 2;; esac')
        self.stub("getconf", '[ "$1" = GNU_LIBC_VERSION ] || exit 2\nprintf "glibc 2.31\\n"')

    def stub(self, name, body):
        path = self.bin / name
        path.write_text("#!/bin/sh\n" + body + "\n", encoding="utf-8")
        path.chmod(0o755)

    def package(self, target=X86, real=False):
        archive_dir = os.environ.get("TALIA_INSTALL_TEST_ARCHIVE_DIR")
        if real and archive_dir:
            archive_dir = Path(archive_dir)
            archive, = archive_dir.glob(f"talia-*-{target}.tar.gz")
            version = archive.name.removeprefix("talia-").removesuffix(f"-{target}.tar.gz")
            name = archive.name.removesuffix(".tar.gz")
            release = self.release / f"v{version}"
            release.mkdir()
            shutil.copyfile(archive, release / archive.name)
            shutil.copyfile(archive_dir / "SHA256SUMS", release / "SHA256SUMS")
            self.env["TALIA_VERSION"] = version
            return release / archive.name, self.root / name, version

        version = FIXTURE_VERSION
        release = self.release / f"v{version}"
        release.mkdir()
        name = f"talia-{version}-{target}"
        archive = release / f"{name}.tar.gz"
        staging = self.sandbox / "staging"
        staging.mkdir()
        path = staging / "talia"
        path.write_text(f'#!/bin/sh\nprintf "Talia {version} (Rust/Pest)\\n"\n', encoding="utf-8")
        path.chmod(0o755)
        (staging / "LICENSE-MIT").write_text("fixture\n", encoding="utf-8")
        with tarfile.open(archive, "w:gz", format=tarfile.PAX_FORMAT) as bundle:
            bundle.add(staging, arcname=name)
        (release / "SHA256SUMS").write_text(
            f"{'0' * 64}  unrelated.tar.gz\n{sha256(archive)}  {archive.name}\n", encoding="utf-8")
        return archive, self.root / name, version

    def install(self):
        return subprocess.run(
            [*shlex.split(os.environ.get("TALIA_INSTALL_TEST_SHELL", "sh")), str(INSTALLER)],
            env=self.env, text=True, capture_output=True, timeout=60,
            preexec_fn=lambda: signal.signal(signal.SIGINT, signal.SIG_DFL),
        )

    def assert_clean(self):
        self.assertEqual(list(self.home.iterdir()), [])
        self.assertEqual(list(self.tmp.iterdir()), [])

    def test_install_links_and_a_second_run_only_links(self):
        _, destination, version = self.package(real=True)
        result = self.install()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(str(destination), result.stdout)
        self.assertIn("is not on PATH", result.stdout)
        self.assertTrue(self.link.is_symlink())
        self.assertEqual(os.readlink(self.link), str(destination / "talia"))
        self.assert_only_the_install(destination)
        self.assertFalse((destination / "z3").exists())
        self.assertTrue((destination / "LICENSE-MIT").is_file())
        installed_version = subprocess.run(
            [destination / "talia", "--version"], env=self.env, text=True,
            capture_output=True, check=True, timeout=30,
        )
        self.assertEqual(installed_version.stdout.strip(), f"Talia {version} (Rust/Pest)")
        if os.environ.get("TALIA_INSTALL_TEST_ARCHIVE_DIR"):
            print(f"Installed executable reports: {installed_version.stdout.strip()}")
        original = sha256(destination / "talia")
        self.stub("curl", "echo unexpected network request >&2\nexit 2")
        result = self.install()
        self.link.unlink()
        self.env["PATH"] = f"{self.link.parent}{os.pathsep}{self.env['PATH']}"
        result = self.install()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("already installed", result.stdout)
        self.assertIn("was not checked again", result.stdout)
        self.assert_only_the_install(destination)
        self.assertNotIn("is not on PATH", result.stdout)
        self.assertNotIn("unexpected network request", result.stderr)
        self.assertEqual(os.readlink(self.link), str(destination / "talia"))
        self.assertEqual(sha256(destination / "talia"), original)
        self.assertEqual(list(self.tmp.iterdir()), [])

    def assert_only_the_install(self, destination):
        local = self.home / ".local"
        self.assertEqual(list(self.home.iterdir()), [local])
        self.assertEqual(sorted(local.iterdir()), [local / "bin", local / "opt"])
        self.assertEqual(list((local / "opt").iterdir()), [self.root])
        self.assertEqual(list(self.root.iterdir()), [destination])
        self.assertEqual(list(self.link.parent.iterdir()), [self.link])
        self.assertEqual(list(self.tmp.iterdir()), [])

    def test_copy_that_others_can_write_is_not_linked(self):
        _, destination, _ = self.package()
        self.stub("curl", "echo unexpected network request >&2\nexit 2")
        destination.mkdir(parents=True)
        planted = destination / "talia"
        planted.write_text("#!/bin/sh\necho planted\n")
        for folder_mode, program_mode in ((0o775, 0o755), (0o755, 0o757)):
            destination.chmod(folder_mode)
            planted.chmod(program_mode)
            result = self.install()
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("others can write it; it was not linked", result.stderr)
            self.assertIn(str(destination), result.stderr)
            self.assertNotIn("unexpected network request", result.stderr)
            self.assertFalse(self.link.exists() or self.link.is_symlink())
            self.assertEqual(planted.read_text(), "#!/bin/sh\necho planted\n")

    def test_link_moves_to_the_new_version_and_a_file_is_not_replaced(self):
        _, destination, _ = self.package()
        self.link.parent.mkdir(parents=True)
        old = self.root / "talia-0.9.0-x/talia"
        self.link.symlink_to(old)
        result = self.install()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(os.readlink(self.link), str(destination / "talia"))
        self.assertIn(f"replaced the link that pointed to:\n  {old}\n", result.stdout)
        self.assertIn(f"Add it to PATH in the file that your shell reads at its start:\n  {self.link.parent}\n",
                      result.stdout)
        self.link.unlink()
        self.link.write_text("the user's own file\n")
        result = self.install()
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("is not a link; it was not changed", result.stderr)
        self.assertIn(str(destination / "talia"), result.stdout)
        self.assertEqual(self.link.read_text(), "the user's own file\n")
        self.assertEqual(list(self.link.parent.iterdir()), [self.link])

    def test_existing_directory_without_executable_is_refused(self):
        _, destination, _ = self.package()
        destination.mkdir(parents=True)
        self.stub("curl", "echo unexpected network request >&2\nexit 2")
        result = self.install()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("nothing was overwritten", result.stderr)
        self.assertNotIn("unexpected network request", result.stderr)
        self.assertFalse(self.link.exists())

    def test_wrong_checksum_leaves_nothing(self):
        archive, _, _ = self.package(real=True)
        with archive.open("ab") as stream:
            stream.write(b"corrupt")
        self.stub("tar", 'echo unpacked-before-verification >&2\nexit 2')
        result = self.install()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("SHA-256 checksum mismatch", result.stderr)
        self.assertNotIn("unpacked-before-verification", result.stderr)
        self.assert_clean()

    def test_interrupt_before_publication_allows_retry(self):
        _, destination, _ = self.package()
        self.env["TEST_DESTINATION"] = str(destination)
        for command in ("mkdir", "cp"):
            executable = shlex.quote(shutil.which(command))
            self.stub(command, f"""{executable} "$@" || exit
for last do :; done
case "$last" in
    "$TEST_DESTINATION"|"${{TEST_DESTINATION%/*}}"/.talia-stage.*/*)
        echo injected-interrupt >&2
        kill -INT "$PPID" ;;
esac""")
        result = self.install()
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("injected-interrupt", result.stderr)
        self.assertFalse(destination.exists())
        self.assertEqual(list(self.root.iterdir()), [])
        self.assertEqual(list(self.tmp.iterdir()), [])
        for command in ("mkdir", "cp"):
            (self.bin / command).unlink()
        result = self.install()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(os.access(destination / "talia", os.X_OK))

    def test_concurrent_destination_is_not_removed_or_overwritten(self):
        _, destination, _ = self.package()
        self.env["TEST_DESTINATION"] = str(destination)
        mv = shlex.quote(shutil.which("mv"))
        self.stub("mv", f"""mkdir "$TEST_DESTINATION" || exit
printf 'other installer\\n' > "$TEST_DESTINATION/talia" || exit
exec {mv} "$@"
""")
        result = self.install()
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("nothing was overwritten", result.stderr)
        self.assertEqual((destination / "talia").read_text(), "other installer\n")
        self.assertEqual(list(destination.iterdir()), [destination / "talia"])
        self.assertEqual(list(self.root.iterdir()), [destination])
        self.assertEqual(list(self.tmp.iterdir()), [])

    def test_unsupported_platform(self):
        self.stub("uname", 'case "$1" in -s) echo Darwin;; -m) echo x86_64;; *) exit 2;; esac')
        result = self.install()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unsupported platform: Darwin x86_64", result.stderr)
        self.assert_clean()

    def test_linux_glibc_below_floor(self):
        for machine in ("x86_64", "aarch64", "arm64"):
            self.stub("uname", f'case "$1" in -s) echo Linux;; -m) echo {machine};; *) exit 2;; esac')
            for version in ("2.9", "2.30"):
                with self.subTest(machine=machine, version=version):
                    self.stub("getconf", f'printf "glibc {version}\\n"')
                    result = self.install()
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(
                        f"Linux requires glibc 2.31 or newer, but the system reports glibc {version}.",
                        result.stderr,
                    )
                    self.assert_clean()

    def test_linux_arm64_archive_installs_at_glibc_2_31(self):
        _, destination, _ = self.package(ARM64)
        for machine in ("aarch64", "arm64"):
            with self.subTest(machine=machine):
                self.stub("uname", f'case "$1" in -s) echo Linux;; -m) echo {machine};; *) exit 2;; esac')
                result = self.install()
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertTrue(os.access(destination / "talia", os.X_OK))
                self.assertFalse((destination / "z3").exists())
                shutil.rmtree(destination)

    def test_macos_arm64_archive_name(self):
        self.stub("uname", 'case "$1" in -s) echo Darwin;; -m) echo arm64;; *) exit 2;; esac')
        self.stub("getconf", "echo unexpected Linux glibc check >&2\nexit 2")
        _, destination, _ = self.package(MAC)
        result = self.install()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(os.access(destination / "talia", os.X_OK))
