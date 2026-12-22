#!/usr/bin/env python3
"""A cmake for the bundled Z3 build of z3-sys that installs a prebuilt Z3 when one exists.

    CMAKE=scripts/z3/z3_cmake.py TALIA_PREBUILT_Z3_DIR=DIR cargo build ...
    z3_cmake.py --save-from target/PROFILE/build/z3-sys-HASH DIR

The cmake crate runs `$CMAKE SOURCE -B BUILD -D...` and then `$CMAKE --build BUILD --target
install`. When SOURCE is vendor/z3-build, vendor/z3 has no change, and DIR holds a Z3 saved under
the same key, the first call records the prebuilt folder in BUILD and the second copies its
lib/ and include/ to the install prefix. The key is the text of: the vendor/z3 commit, the sha256
of vendor/z3-build/CMakeLists.txt, every -D argument but the install prefix and the compiler
launchers, the generator, the first line of `--version` of each named compiler and of cmake, and
the machine. The saved libz3.a must have the sha256 saved beside it; else Z3 builds from source.
A hooks job with TALIA_GATE_Z3_KEY requires the verified same-run library and fails on a miss.
In every other case each call
runs the real cmake (TALIA_REAL_CMAKE, default the cmake on PATH that is not this script), so
Z3 builds from source as before.

.cargo/config.toml names this script as CMAKE (a caller's CMAKE wins); with no
TALIA_PREBUILT_Z3_DIR it only runs the real cmake. A build of the `dist` profile (the shipped
binaries; its install prefix is under target/[TRIPLE/]dist/) always builds Z3 from source.

`--save-from` saves the installed Z3 of a finished source build of z3-sys (its build-script
folder) under the key of its recorded configure command, and makes the saved folder read-only.
"""

import errno
import hashlib
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import stat
import subprocess
import sys
import tempfile

MARK = "talia-prebuilt-z3"
SKIP = ("-DCMAKE_INSTALL_PREFIX=", "-DCMAKE_C_COMPILER_LAUNCHER=", "-DCMAKE_CXX_COMPILER_LAUNCHER=")


def real_cmake():
    if os.environ.get("TALIA_REAL_CMAKE"):
        return os.environ["TALIA_REAL_CMAKE"]
    me = Path(__file__).resolve()
    for folder in os.environ.get("PATH", "").split(os.pathsep):
        candidate = Path(folder) / "cmake"
        if candidate.is_file() and os.access(candidate, os.X_OK) and candidate.resolve() != me:
            return str(candidate)
    return "cmake"


def first_line(command):
    try:
        out = subprocess.run(command, capture_output=True, text=True, timeout=60).stdout
    except (OSError, subprocess.SubprocessError):
        return "none"
    return out.splitlines()[0] if out else "none"


def configure_parts(args):
    """(source, build, defines, generator) of a configure call, or None."""
    source = build = generator = None
    defines = []
    i = 0
    while i < len(args):
        arg = args[i]
        if arg in ("-B", "-G", "-S") and i + 1 < len(args):
            value = args[i + 1]
            if arg == "-B":
                build = value
            elif arg == "-G":
                generator = value
            else:
                source = value
            i += 2
            continue
        if arg.startswith("-D"):
            defines.append(arg)
        elif not arg.startswith("-") and source is None:
            source = arg
        i += 1
    if not source or not build:
        return None
    return Path(source), Path(build), defines, generator


def key_of(source, defines, generator):
    """The key text, or None when vendor/z3 is not a clean checkout."""
    z3 = source.resolve().parent / "z3"
    if source.resolve().name != "z3-build" or not (z3 / "CMakeLists.txt").is_file():
        return None
    try:
        identity = subprocess.run(
            ["git", "-C", str(z3), "rev-parse", "--show-prefix", "HEAD"],
            capture_output=True, text=True, check=True,
        ).stdout.splitlines()
        if len(identity) != 2 or identity[0]:
            return None
        commit = identity[1]
        changes = subprocess.run(["git", "-C", str(z3), "status", "--porcelain"], capture_output=True,
                                 text=True, check=True).stdout
    except (OSError, subprocess.CalledProcessError):
        return None
    if not commit or changes:
        return None
    kept = sorted(d for d in defines if not d.startswith(SKIP))
    entry = hashlib.sha256((source.resolve() / "CMakeLists.txt").read_bytes()).hexdigest()
    lines = [f"z3 {commit}", f"z3-build/CMakeLists.txt {entry}",
             f"generator {generator or 'default'}", f"machine {platform.machine()}",
             f"cmake {first_line([real_cmake(), '--version'])}"]
    lines += [f"system {platform.system()}", f"libc {platform.libc_ver()}"]
    if platform.system() == "Darwin":
        lines.append(f"sdk {first_line(['xcrun', '--show-sdk-version'])}")
        lines.append("deployment " + os.environ.get("MACOSX_DEPLOYMENT_TARGET", "default"))
    lines += kept
    for define in kept:
        name, _, value = define[2:].partition("=")
        if name.endswith("_COMPILER") and value:
            lines.append(f"{name} {first_line([value, '--version'])}")
    return "\n".join(lines) + "\n"


def file_digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024**2), b""):
            h.update(block)
    return h.hexdigest()


def archive_intact(saved):
    """Whether the saved libz3.a has the sha256 saved beside it."""
    try:
        expected = (saved / "libz3.a.sha256").read_text(encoding="utf-8").split()[0]
        actual = file_digest(saved / "lib/libz3.a")
    except (OSError, IndexError):
        actual, expected = "unreadable", "a sha256"
    if actual != expected:
        print(f"z3_cmake: {saved}/lib/libz3.a has sha256 {actual}, not {expected}; "
              "building from source", file=sys.stderr)
        return False
    return True


def cache_entry_intact(folder):
    """Ignore unfinished saves that configure() cannot address by key."""
    try:
        key = (folder / "KEY").read_bytes()
    except OSError:
        return False
    return folder.name == hashlib.sha256(key).hexdigest() and archive_intact(folder)


def prefix_of(defines):
    return next((d.split("=", 1)[1] for d in defines if d.startswith("-DCMAKE_INSTALL_PREFIX=")), None)


def copy_tree(source, target):
    for path in sorted(source.rglob("*")):
        destination = target / path.relative_to(source)
        if path.is_dir():
            destination.mkdir(parents=True, exist_ok=True)
        else:
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists():
                destination.unlink()
            shutil.copyfile(path, destination)
            destination.chmod(0o644)


def run_real(args):
    if os.environ.get("TALIA_GATE_Z3_KEY"):
        parts = configure_parts(args)
        if (parts and parts[0].name == "z3-build") or (
                "--build" in args and any("z3-sys-" in arg for arg in args)):
            raise SystemExit("Z3 handoff failed the full CMake check. Refusing a source rebuild.")
    cmake = real_cmake()
    if os.name != "posix":
        return subprocess.call([cmake, *args])
    sys.stdout.flush()
    sys.stderr.flush()
    try:
        os.execvp(cmake, [cmake, *args])
    except OSError as error:
        print(f"z3_cmake: cannot execute {cmake}: {error}", file=sys.stderr)
        return 127 if error.errno == errno.ENOENT else 126


def profile_of(prefix):
    """The Cargo profile of an install prefix TARGET/[TRIPLE/]PROFILE/build/z3-sys-HASH/out."""
    parts = Path(prefix).parts
    return parts[-4] if len(parts) >= 4 and parts[-3] == "build" else None


def report(message):
    print(f"z3_cmake: {message}", file=sys.stderr)


def fields(key):
    """Only report hashes and known labels. A define can contain private data."""
    result = {}
    for line in key.splitlines():
        label = line.partition("=" if line.startswith("-D") else " ")[0]
        if not re.fullmatch(r"(-D)?(CMAKE|Z3)_[A-Z0-9_]+", label) and label not in {
                "z3", "z3-build/CMakeLists.txt", "machine", "system", "generator", "cmake",
                "libc", "sdk", "deployment"}:
            label = "additional inputs"
        result.setdefault(label, []).append(line)
    return {k: hashlib.sha256("\n".join(v).encode()).hexdigest() for k, v in result.items()}


def difference(saved, key):
    """Explain a full-key rejection without relaxing compatibility."""
    if saved.exists():
        return "invalid key, library digest or headers"
    if saved.parent.is_dir():
        for folder in sorted(saved.parent.iterdir()):
            if not re.fullmatch("[a-f0-9]{64}", folder.name):
                continue
            try:
                other = fields((folder / "KEY").read_text(encoding="utf-8"))
            except (OSError, ValueError):
                continue
            wanted = fields(key)
            changed = sorted(k for k in wanted.keys() | other.keys() if wanted.get(k) != other.get(k))
            return f"candidate {folder.name} differs in {', '.join(changed) or 'key bytes'}"
    return "no local candidate"


def configure(args):
    parts = configure_parts(args)
    cache = os.environ.get("TALIA_PREBUILT_Z3_DIR")
    if parts:
        source, build, defines, generator = parts
        prefix = prefix_of(defines)
        (build / MARK).unlink(missing_ok=True)
        if prefix and profile_of(prefix) == "dist":
            report("Dist requires Z3 from source.")
            return run_real(args)
        if not cache:
            if source.name == "z3-build":
                report("Building from source. Prebuilt Z3 is disabled.")
            return run_real(args)
        key = key_of(source, defines, generator)
        saved = Path(cache) / hashlib.sha256(key.encode()).hexdigest() if key else None
        required = os.environ.get("TALIA_GATE_Z3_KEY")
        if required and source.name == "z3-build" and (not saved or saved.name != required):
            raise SystemExit("Z3 handoff does not match this source, toolchain or CMake configuration.")
        if key and prefix and saved and (saved / "KEY").is_file() \
                and (saved / "KEY").read_text(encoding="utf-8") == key \
                and (saved / "include/z3.h").is_file() and archive_intact(saved):
            build.mkdir(parents=True, exist_ok=True)
            (build / MARK).write_text(f"{saved}\n{prefix}\n", encoding="utf-8")
            print(f"z3_cmake: prebuilt Z3 {saved}", file=sys.stderr)
            return 0
        if required and source.name == "z3-build":
            raise SystemExit("Z3 handoff failed the library, headers or key check.")
        if key:
            report(f"CMake miss for {saved.name} ({difference(saved, key)}). Building from source.")
        elif source.name == "z3-build":
            report("Building from source. No clean Z3 checkout for a cache key.")
    return run_real(args)


def build_step(args):
    build = Path(args[args.index("--build") + 1])
    mark = build / MARK
    if mark.is_file():
        saved, prefix = mark.read_text(encoding="utf-8").split("\n")[:2]
        required = os.environ.get("TALIA_GATE_Z3_KEY")
        if required and (Path(saved) != Path(os.environ["TALIA_PREBUILT_Z3_DIR"]) / required
                         or not cache_entry_intact(Path(saved))):
            raise SystemExit("Z3 handoff library changed after configuration.")
        for folder in ("lib", "include"):
            copy_tree(Path(saved) / folder, Path(prefix) / folder)
        print(f"z3_cmake: installed the prebuilt Z3 {saved} into {prefix}", file=sys.stderr)
        report(f"CMake installed prebuilt Z3 for key {Path(saved).name}.")
        return 0
    return run_real(args)


def read_only(folder):
    for path in sorted(folder.rglob("*"), reverse=True) + [folder]:
        path.chmod(path.stat().st_mode & ~(stat.S_IWUSR | stat.S_IWGRP | stat.S_IWOTH))


def recorded_install(script_folder):
    """Identify the source build recorded by the finished z3-sys build script."""
    script_folder = Path(script_folder)
    lines = [line for line in (script_folder / "stderr").read_text(encoding="utf-8").splitlines()
             if line.startswith("running:") and "-DCMAKE_INSTALL_PREFIX=" in line]
    if not lines:
        raise SystemExit(f"z3_cmake: no configure command in {script_folder / 'stderr'}")
    command = shlex.split(lines[-1].split("&&", 1)[1])
    while command and "=" in command[0] and not command[0].startswith("-"):
        command.pop(0)
    parts = configure_parts(command[1:])
    if not parts:
        raise SystemExit("z3_cmake: cannot read the configure command")
    source, build, defines, generator = parts
    if (build / MARK).is_file():
        raise SystemExit("z3_cmake: that Z3 was itself installed from a prebuilt folder")
    key = key_of(source, defines, generator)
    if not key:
        raise SystemExit("z3_cmake: vendor/z3 is not a clean checkout")
    prefix = Path(prefix_of(defines))
    return source, prefix, defines, key


def save_from(script_folder, cache):
    """Save the Z3 that a finished build script of z3-sys installed."""
    _, prefix, _, key = recorded_install(script_folder)
    target = Path(cache).resolve() / hashlib.sha256(key.encode()).hexdigest()
    if target.exists():
        print(f"z3_cmake: {target} exists")
        return 0
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
        partial = Path(scratch) / "entry"
        for folder in ("lib", "include"):
            shutil.copytree(prefix / folder, partial / folder)
        (partial / "KEY").write_text(key, encoding="utf-8")
        digest = file_digest(prefix / "lib/libz3.a")
        (partial / "libz3.a.sha256").write_text(f"{digest}  lib/libz3.a\n", encoding="utf-8")
        try:
            partial.rename(target)
        except OSError as error:
            if error.errno not in (errno.EEXIST, errno.ENOTEMPTY) or not cache_entry_intact(target):
                raise
            print(f"z3_cmake: {target} was saved by another process")
            return 0
    read_only(target)
    print(f"z3_cmake: saved {target} (libz3.a sha256 {digest})")
    return 0


def main(args):
    if args[:1] == ["--save-from"] and len(args) == 3:
        return save_from(args[1], args[2])
    try:
        if "--build" in args:
            return build_step(args)
        if "-B" in args:
            return configure(args)
    except (OSError, ValueError) as error:
        report(f"CMake cache error ({type(error).__name__}). Running the real CMake.")
        mark = configure_parts(args)
        if mark:
            (mark[1] / MARK).unlink(missing_ok=True)
    return run_real(args)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
