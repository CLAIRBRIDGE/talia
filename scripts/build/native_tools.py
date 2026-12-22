"""Native executable names used by Cargo build and packaging scripts."""

import os
from pathlib import Path
import shutil
import sys


def target_is_windows(target_triple):
    return target_triple is not None and '-windows-' in target_triple


def executable_name(name, windows=None, target_triple=None):
    if windows is None:
        windows = target_is_windows(target_triple) if target_triple else os.name == 'nt'
    return name + ('.exe' if windows else '')


def cargo_binary(project, name, profile='debug', target=None, target_triple=None):
    project = Path(project)
    target = Path(target or os.environ.get('CARGO_TARGET_DIR', 'target'))
    if not target.is_absolute():
        target = project / target
    if target_triple:
        target /= target_triple
    return target / profile / executable_name(name, target_triple=target_triple)


def lean_default(project):
    bundle = 'lean-4.24.0-linux' if sys.platform.startswith('linux') else 'lean-4.24.0-darwin_aarch64'
    local = Path(project) / f'.tools/{bundle}/bin/lean'
    return os.environ.get('TALIA_LEAN') or (str(local) if local.is_file() else shutil.which('lean') or 'lean')
