#!/usr/bin/env python3
"""Install the pinned TLC release used by the public reference checks."""

import argparse
import hashlib
from pathlib import Path
import sys
import urllib.request

URL = "https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar"
SHA256 = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88"
DESTINATION = Path(__file__).resolve().parents[2] / ".tools/tla2tools-1.7.4.jar"


def verify(data):
    digest = hashlib.sha256(data).hexdigest()
    if digest != SHA256:
        raise ValueError(f"TLC checksum mismatch: expected {SHA256}, got {digest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-file", type=Path, help="use an existing jar instead of downloading")
    args = parser.parse_args()
    try:
        if DESTINATION.exists():
            verify(DESTINATION.read_bytes())
            print(f"Pinned TLC already installed: {DESTINATION}")
            return 0
        if args.from_file:
            data = args.from_file.read_bytes()
        else:
            with urllib.request.urlopen(URL, timeout=60) as response:
                data = response.read()
        verify(data)
        DESTINATION.parent.mkdir(parents=True, exist_ok=True)
        with DESTINATION.open("xb") as output:
            output.write(data)
        print(f"Installed verified TLC: {DESTINATION}")
        return 0
    except (OSError, ValueError) as error:
        print(f"TLC setup failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
