#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
profile=${1:-test-fast}
if [[ -z ${STOPS_TALIA:-} ]]; then
    cargo build --locked --profile "$profile" --features test-hooks --bin talia
    if [[ $profile == dev || $profile == test ]]; then profile=debug; fi
    export STOPS_TALIA="${CARGO_TARGET_DIR:-target}/$profile/talia"
fi
exec bun scripts/testing/report_mutations.ts --all-suites
