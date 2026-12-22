#!/usr/bin/env bash
set -uo pipefail
cd "$(dirname "$0")/../.."
if grep -rn 'CARGO_TARGET_TMPDIR' tests/it; then
  echo "test-folders: use crate::support::test_folder(area) (tests/README.md, Adding a regression)"
  exit 1
fi
echo "test-folders: ok"
