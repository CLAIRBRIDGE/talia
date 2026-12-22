#!/usr/bin/env bash
# Run one suite's model mutations on native. With no names, run all its mutants.
# STOPS_SUITE: stops (default) or result_logic; STOPS_OUT: output directory;
# STOPS_TALIA: binary; STOPS_WORKERS: workers per check; STOPS_JOBS: checks at once.
set -euo pipefail
root=$PWD
here="$(cd "$(dirname "$0")" && pwd)"
export STOPS_TALIA="${STOPS_TALIA:-$root/target/release/talia}"
export STOPS_SUITE="${STOPS_SUITE:-stops}"
export STOPS_OUT="${STOPS_OUT:-$root/out/mutations}"
export STOPS_WORKERS="${STOPS_WORKERS:-1}"
export STOPS_JOBS="${STOPS_JOBS:-1}"
export STOPS_GATE="${STOPS_GATE:-0}"
exec bun "$here/../../../scripts/testing/report_mutations.ts" -- "$@"
