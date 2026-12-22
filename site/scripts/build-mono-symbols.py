#!/usr/bin/env python3
"""Builds the site's JetBrains Mono symbol WOFF2 subsets and copies upstream OFL.txt.

Source:
    JetBrains Mono v2.304 (SIL Open Font License 1.1)
    https://github.com/JetBrains/JetBrainsMono/releases/download/v2.304/JetBrainsMono-2.304.zip
    SHA-256: 6f6376c6ed2960ea8a963cd7387ec9d76e3f629125bc33d1fdcd7eb7012f7bbf

Usage:
    python3 site/scripts/build-mono-symbols.py --zip /path/to/JetBrainsMono-2.304.zip
    python3 site/scripts/build-mono-symbols.py --download
"""

import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import tempfile
import urllib.request
import zipfile
from fontTools.subset import Options, Subsetter
from fontTools.ttLib import TTFont

VERSION = "2.304"
URL = f"https://github.com/JetBrains/JetBrainsMono/releases/download/v{VERSION}/JetBrainsMono-{VERSION}.zip"
EXPECTED_SHA256 = "6f6376c6ed2960ea8a963cd7387ec9d76e3f629125bc33d1fdcd7eb7012f7bbf"

CODEPOINTS = [
    0x00AC,
    0x0394,
    0x2022,
    0x2026,
    0x2190,
    0x2191,
    0x2192,
    0x2193,
    0x2194,
    0x21D2,
    0x21D4,
    0x2200,
    0x2203,
    0x2205,
    0x2208,
    0x2209,
    0x2286,
    0x2500,
    0x2502,
    0x250C,
    0x2510,
    0x2514,
    0x2518,
    0x251C,
    0x2524,
    0x252C,
    0x2534,
    0x253C,
    0x25B6,
    0x25B7,
    0x25C0,
    0x25C1,
    0x2713,
    0x2717,
]

WEIGHTS = [
    ("fonts/ttf/JetBrainsMono-Regular.ttf", "jb-mono-symbols-400.woff2"),
    ("fonts/ttf/JetBrainsMono-Bold.ttf", "jb-mono-symbols-700.woff2"),
]


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def build_subset(ttf_path: str, out_woff2: str) -> None:
    font = TTFont(ttf_path)
    cmap = font.getBestCmap()
    missing = [cp for cp in CODEPOINTS if cp not in cmap]
    if missing:
        hexes = ", ".join(f"U+{cp:04X}" for cp in missing)
        sys.exit(f"Upstream {os.path.basename(ttf_path)} is missing codepoints: {hexes}")

    opts = Options()
    opts.name_IDs = [0, 1, 2, 4, 5, 13, 14]
    subsetter = Subsetter(opts)
    subsetter.populate(unicodes=CODEPOINTS)
    subsetter.subset(font)

    with tempfile.TemporaryDirectory() as tmp:
        sub_ttf = os.path.join(tmp, "subset.ttf")
        sub_woff2 = os.path.join(tmp, "subset.woff2")
        font.save(sub_ttf)
        subprocess.run(["woff2_compress", sub_ttf], check=True)
        with open(sub_woff2, "rb") as f:
            data = f.read()
        if not data.startswith(b"wOF2"):
            sys.exit(f"woff2_compress did not produce a WOFF2 file for {out_woff2}")
        with open(out_woff2, "wb") as f:
            f.write(data)
    print(f"Wrote {out_woff2} ({len(data)} bytes, {len(CODEPOINTS)} glyphs, real WOFF2)")


def main() -> None:
    parser = argparse.ArgumentParser(description="Build JetBrains Mono symbol WOFF2 subsets.")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--zip", dest="zip_path", help="Path to upstream JetBrainsMono-2.304.zip")
    group.add_argument("--download", action="store_true", help="Download upstream JetBrainsMono-2.304.zip")
    args = parser.parse_args()

    if not shutil.which("woff2_compress"):
        sys.exit("woff2_compress not found on PATH; install woff2 tools first.")

    fonts_dir = os.path.normpath(os.path.join(os.path.dirname(__file__), "..", "public", "fonts"))
    os.makedirs(fonts_dir, exist_ok=True)

    with tempfile.TemporaryDirectory() as tmp:
        zip_path = args.zip_path
        if args.download:
            zip_path = os.path.join(tmp, f"JetBrainsMono-{VERSION}.zip")
            urllib.request.urlretrieve(URL, zip_path)

        digest = sha256_file(zip_path)
        if digest != EXPECTED_SHA256:
            sys.exit(f"SHA-256 mismatch for {zip_path}: got {digest}, expected {EXPECTED_SHA256}")

        with zipfile.ZipFile(zip_path) as zf:
            ofl_bytes = zf.read("OFL.txt")
            ofl_out = os.path.join(fonts_dir, "OFL.txt")
            with open(ofl_out, "wb") as f:
                f.write(ofl_bytes)
            print(f"Wrote {ofl_out} ({len(ofl_bytes)} bytes)")

            for member, out_name in WEIGHTS:
                extracted = zf.extract(member, tmp)
                build_subset(extracted, os.path.join(fonts_dir, out_name))


if __name__ == "__main__":
    main()
