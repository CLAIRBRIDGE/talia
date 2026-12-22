#!/usr/bin/env bash
# Builds the Lean reference program talia-ref and prints its absolute path, for
# the tests that read TALIA_REF_BIN (certificate::reference, generated::reference_agrees):
#
#   export TALIA_REF_BIN=$(bash scripts/lean/build_talia_ref.sh)
#
# lake is found next to TALIA_LEAN, else on PATH. The build runs under a memory cap of 25 GB,
# with no core file, and stops after 1700 s. Measured 2026-11-16 on the 9950X3D: 53 s and a
# peak of 1.5 GB. The output of lake goes to standard error.
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
lake=lake
if [ -n "${TALIA_LEAN:-}" ] && [ -x "$(dirname "$TALIA_LEAN")/lake" ]; then
  lake=$(dirname "$TALIA_LEAN")/lake
fi
command -v "$lake" >/dev/null 2>&1 || { echo "build_talia_ref: no lake (set TALIA_LEAN)" >&2; exit 2; }
(
  cd "$root/proofs" || exit 2
  ulimit -c 0
  ulimit -v 25000000 2>/dev/null || echo "build_talia_ref: no memory cap on this system" >&2
  PATH=$(dirname "$(command -v "$lake")"):$PATH timeout 1700 "$lake" build talia-ref >&2
) || { echo "build_talia_ref: the build of talia-ref failed" >&2; exit 1; }
bin=$root/proofs/.lake/build/bin/talia-ref
[ -x "$bin" ] || { echo "build_talia_ref: no $bin after the build" >&2; exit 1; }
echo "$bin"
