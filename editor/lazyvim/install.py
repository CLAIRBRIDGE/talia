#!/usr/bin/env python3
"""Install TLA+ and draft Talia highlighting without replacing customizations."""

import os
import hashlib
import tempfile
from pathlib import Path


PREVIOUS_VERSIONS = {
    "ftdetect/talia.lua": {
        "c8a7e364a24afa5a00924d87a2cb5b95181100ba4e27bf1b57a05656fb064ffd",
    },
    "ftplugin/talia.lua": {
        "6b91c590b743dbd1fe80d7c53832a1b9ecacb907f3a8280537ca23c31348f527",
    },
    "syntax/talia.vim": {
        "c08538f306b03f327c026289facc14ce48d401aa6035bd0527d20ac662499ef8",
        "53696badd7a414bf88164d2c033494fa438050c380184d1bbffbdac6fc25faa2",
    },
    "after/syntax/talia.vim": {
        "c8bbbcb518c1de19d93b2ef002a264e81c2016b9a3eb06c871ae9e488f16e3e6",
        "2468b0efed48779dd716b3df500a710edabbe29a7ead24d6ca5c8f9917a569d9",
        "5ce57b15c2958b204952b2febdd9214398fa09e9678e4e5ec777a000cd58d130",
        "9c4e0526ac7abaf29f3614320d19129786509d7777ee525f82a4bedb920e5f2f",
        "f5c8d62f8cbd088ba2f78dc45ae41d01d2be9a1823e8a7af603786b8e78d8351",
        "d309fa5037a74d27b888857c9fce3dfcde12fbc45c0a01ae2a5267ad3ac138c9",
        "9cd6b43d4a9b01e552471bc164b96d5fecf6b42ba64d5638a6f53784cbddd7c9",
        "3ecb623521c68e7bfbe43999f138215380242201a9c29696d941e49c257f9c97",
        "545bf24592924b33f1d96550020ccfb6197404ff5a54cc61403631e7e85d115d",
        "6bd1933475ec7661788fa0a6baeddab9ed33bbbbb74fbf3a5b410446f95c9fd4",
        "7b599badd60ca7fb9aeabdfdf4428d0303788f9d3d0b73f38c257ba39a51588c",
        "5137d5b073912dee7132b0ceaefd3cfbd1b22b5efe424b463560e51f4d8fb069",
        "5ff74fe19256686c6da1cafca1e6075d55595e44d3a720485750163198a28716",
        "e32f37b4d4de24637ba52e12ee62499231b80d1db70efcd814fd321dd74a1875",
        "57a839f2567adac613c63340c7d14b061ce23c58cd7fa751d0b5621bae34bfa7",
    },
}


def main():
    source = Path(__file__).resolve().parent
    config_home = Path(os.environ.get("XDG_CONFIG_HOME", Path.home() / ".config"))
    target = config_home / os.environ.get("NVIM_APPNAME", "nvim")
    paths = [
        Path("lua/plugins/tlaplus.lua"),
        Path("lua/plugins/talia-lsp.lua"),
        Path("after/ftplugin/tla.lua"),
        Path("after/queries/tlaplus/highlights.scm"),
        Path("ftdetect/talia.lua"),
        Path("ftplugin/talia.lua"),
        Path("syntax/talia.vim"),
        Path("after/syntax/talia.vim"),
    ]
    previous = {}
    for relative in paths:
        destination = target / relative
        if destination.is_symlink():
            raise SystemExit(f"Symlink left untouched: {destination}")
        if destination.exists():
            content = destination.read_bytes()
            previous[relative] = content
            digest = hashlib.sha256(content).hexdigest()
            if content != (source / relative).read_bytes() and digest not in PREVIOUS_VERSIONS.get(relative.as_posix(), set()):
                raise SystemExit(f"Existing customization left untouched: {destination}")
    for relative in paths:
        destination = target / relative
        content = (source / relative).read_bytes()
        if relative in previous:
            if destination.is_symlink() or destination.read_bytes() != previous[relative]:
                raise SystemExit(f"File changed during installation, left untouched: {destination}")
            if previous[relative] == content:
                print(f"Already installed: {destination}")
                continue
            digest = hashlib.sha256(previous[relative]).hexdigest()
            backup = destination.with_name(destination.name + ".backup-" + digest[:12])
            if backup.is_symlink():
                raise SystemExit(f"Backup symlink left untouched: {backup}")
            if backup.exists():
                if backup.read_bytes() != previous[relative]:
                    raise SystemExit(f"Different backup left untouched: {backup}")
            else:
                with backup.open("xb") as saved:
                    saved.write(previous[relative])
            with tempfile.NamedTemporaryFile(dir=destination.parent, delete=False) as staged:
                staged.write(content)
                staged_path = Path(staged.name)
            try:
                staged_path.chmod(destination.stat().st_mode & 0o777)
                if destination.is_symlink() or destination.read_bytes() != previous[relative]:
                    raise SystemExit(f"File changed during installation, left untouched: {destination}")
                os.replace(staged_path, destination)
            finally:
                staged_path.unlink(missing_ok=True)
            print(f"Updated: {destination} (backup: {backup.name})")
            continue
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as output:
            output.write(content)
        print(f"Installed: {destination}")
    print("Config installed. Restart LazyVim to detect .tal files; no parser download is needed for Talia.")
    print("For .tla files, run :TSInstall tlaplus if the TLA+ parser does not install automatically.")


if __name__ == "__main__":
    main()
