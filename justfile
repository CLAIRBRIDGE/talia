set dotenv-load
set dotenv-filename := ".env.local"

# The CPUs of the test runs (a list such as 2-15,18-31) when TALIA_CPUS is set; else all CPUs.
export TALIA_CPUS := env_var_or_default("TALIA_CPUS", "")

# Check local toolchain pins, wasm target, and optional external checker paths.
doctor:
    #!/usr/bin/env bash
    set -euo pipefail
    printf 'rustc:   %s\n' "$(rustc --version)"
    printf 'cargo:   %s\n' "$(cargo --version)"
    printf 'just:    %s\n' "$(just --version)"
    printf 'bun:     %s\n' "$(command -v bun >/dev/null && bun --version || echo missing)"
    printf 'node:    %s\n' "$(command -v node >/dev/null && node --version || echo missing)"
    printf 'nextest: %s\n' "$(cargo nextest --version 2>/dev/null | head -n 1 || echo missing)"
    printf 'wasm32:  %s\n' "$(rustup target list --installed 2>/dev/null | grep -x wasm32-unknown-unknown || echo missing)"
    for v in TALIA_JAVA TALIA_TLC_JAR TALIA_TLC_PINNED TALIA_APALACHE TALIA_LEAN TALIA_Z3 TALIA_CPUS; do
        val="${!v:-}"
        printf '%-18s %s\n' "$v:" "${val:-<unset>}"
    done

# Check Rust formatting, Clippy warnings, file sizes, and comments.
check:
    cargo fmt --check
    cargo clippy --all-targets --locked -- -D warnings
    cargo clippy --all-targets --locked --features test-hooks -- -D warnings
    cargo check --all-targets --locked --features counters,test-hooks
    bash scripts/ci/check_file_sizes.sh
    bash scripts/ci/check_test_folders.sh
    bun scripts/ci/check_comments.ts
    bun scripts/ci/check_test_hooks.ts

# Run CI routing and selection on the host for a trusted checkout. No Docker or token required.
ci-local BASE="": lint-workflows test-ci-scripts
    #!/usr/bin/env bash
    set -euo pipefail
    base={{quote(BASE)}}
    if [ -n "$base" ]; then base=$(git rev-parse --verify --end-of-options "$base^{commit}"); fi
    workflow=$(mktemp -d)
    trap 'rm -f "$workflow/ci.yml"; rmdir "$workflow"' EXIT
    bun scripts/ci/local.ts > "$workflow/ci.yml"
    act workflow_dispatch -W "$workflow/ci.yml" -j classify -P ubuntu-24.04=-self-hosted \
        --no-cache-server --env-file /dev/null --secret-file /dev/null \
        --input provider=github --input "base=$base"

# Use the warm native Cargo target for the selected tests after a successful local preflight.
ci-local-test BASE="":
    #!/usr/bin/env bash
    set -euo pipefail
    base={{quote(BASE)}}
    if [ -n "$base" ]; then base=$(git rev-parse --verify --end-of-options "$base^{commit}"); fi
    just ci-local "$base"
    cargo build --profile ci-release --locked --bin talia
    export TALIA_BIN=target/ci-release/talia
    if [ -n "$base" ]; then just test-changed "$base"; else just test-unit all; fi

# Run the Rust and Python tests selected by paths changed since BASE.
test-changed BASE:
    bun scripts/testing/select_tests.ts --changed {{quote(BASE)}} --run

# The run before a merge (the join): the tests selected since BASE and the tool tests of each selected area.
test-join BASE:
    TALIA_REQUIRE_TOOLS=1 bun scripts/testing/select_tests.ts --changed {{quote(BASE)}} --run --join

# Run a Rust unit, a tool-specific Rust unit, or a Python test module.
test-unit UNIT:
    bun scripts/testing/select_tests.ts --unit {{quote(UNIT)}} --run

# Run the storage gate with the shared runner, using RUNNERS, BUILD, and OUT.
test-storage:
    test -n "$RUNNERS" && test -n "$BUILD" && test -n "$OUT"
    mkdir -p "$BUILD"
    git rev-parse HEAD 'HEAD^{tree}' > "$BUILD/source.before"
    CARGO_TARGET_DIR="$BUILD/target" cargo test --release --features test-hooks --locked --offline --lib --bins --test it --no-run --message-format json > "$BUILD/cargo.jsonl"
    python3 -IB "$RUNNERS/current/test.py" --scope storage --source "$PWD" --built-source "$BUILD/source.before" --cargo-messages "$BUILD/cargo.jsonl" --out "$OUT"

# Run release-mode tests, including the tests that use external tools (with the test hooks).
test-release:
    cargo nextest run --cargo-profile release-hooks --features test-hooks --locked --no-fail-fast --profile full

# Run the tests that set no hook on the shipped build (the default features, release), tool tests included.
test-default:
    cargo nextest run --release --locked --no-fail-fast --profile full

# Run the hook-only tests: the tests that the build with the test hooks lists and the shipped build does not. With
# `just test-default` it runs every test once. scripts/ci/hook_only_filter.ts makes the filter from the two listings.
test-hooks-only:
    mkdir -p target/hook-only
    cargo nextest list --release --locked --message-format json > target/hook-only/default.json
    cargo nextest list --cargo-profile release-hooks --features test-hooks --locked --message-format json > target/hook-only/featured.json
    cargo nextest run --cargo-profile release-hooks --features test-hooks --locked --no-fail-fast --profile full -E "$(bun scripts/ci/hook_only_filter.ts target/hook-only/default.json target/hook-only/featured.json)"

# Make the provenance receipt .github/provenance.json of HEAD for TIER (join or release), signed with the key of
# `git config user.signingkey`. Run it only after every command of the tier passed on this commit; a join receipt
# needs --base COMMIT, the base of `just test-join`. Then commit the receipt alone.
provenance-sign TIER *ARGS:
    bun scripts/release/provenance.ts sign {{quote(TIER)}} {{ARGS}}

# Check the provenance receipt of HEAD against .github/allowed_signers: valid for TIER or a higher tier.
provenance-verify TIER *ARGS:
    bun scripts/release/provenance.ts verify --min-tier {{quote(TIER)}} {{ARGS}}

# Run the local conformance profile (fast, expanded, or release) using configured TALIA_JAVA and TALIA_LEAN.
conformance PROFILE="release" OUT="":
    #!/usr/bin/env bash
    set -euo pipefail
    out={{quote(OUT)}}
    profile={{quote(PROFILE)}}
    if [ -z "$out" ]; then
        out="artifacts/conformance-$profile-$(date +%Y%m%d-%H%M%S)"
    fi
    bun scripts/conformance/check_conformance.ts --profile {{quote(PROFILE)}} --java "${TALIA_JAVA:-java}" --lean "${TALIA_LEAN:-lean}" --out "$out"

# Run the join provenance tier locally (check, test-join, wasm-check, check-release-hooks). Sign separately with `just provenance-sign join --base BASE`.
provenance-join BASE:
    just check
    just test-join {{quote(BASE)}}
    TALIA_BIN='' just wasm-check
    just check-release-hooks
    @echo "join tier passed; sign with: just provenance-sign join --base {{BASE}}"

# Run Linux x64 qualification once. Use a fresh output directory for the profile and platform report.
qualify-release CONFORMANCE_OUT="":
    bun scripts/release/qualify.ts local --out {{if CONFORMANCE_OUT == "" { "artifacts/conformance-release-$(date +%Y%m%d-%H%M%S)" } else { quote(CONFORMANCE_OUT) } }}

# Run Linux x64 scoped subsystem qualification against an anchored full-RQ base commit.
qualify-release-scoped BASE CONFORMANCE_OUT="":
    bun scripts/release/qualify.ts local --base {{quote(BASE)}} --out {{if CONFORMANCE_OUT == "" { "artifacts/scoped-release-$(date +%Y%m%d-%H%M%S)" } else { quote(CONFORMANCE_OUT) } }}

# Check that the shipped build (the default features) holds no TALIA_TEST_ name.
check-release-hooks:
    cargo build --release --locked --bin talia
    bun scripts/ci/check_test_hooks.ts --binary target/release/talia

# The wasm build that a browser loads: build talia.wasm (profile wasm-release), check that it holds no TALIA_TEST_
# name, run scripts/build/wasm_smoke.mjs on it, then compare its check JSON with a native talia binary (default: the
# shipped `release` build; set TALIA_BIN to reuse a ready binary such as `target/ci-release/talia`). Needs the target
# wasm32-unknown-unknown and Node.
wasm-check:
    #!/usr/bin/env bash
    set -euo pipefail
    cargo build --profile wasm-release --target wasm32-unknown-unknown --no-default-features --lib --locked
    bun scripts/ci/check_test_hooks.ts --binary target/wasm32-unknown-unknown/wasm-release/talia.wasm
    node scripts/build/wasm_smoke.mjs
    if [ -n "${TALIA_BIN:-}" ]; then
        talia="$(realpath "$TALIA_BIN")"
    else
        cargo build --release --locked --bin talia
        talia="$PWD/target/release/talia"
    fi
    TALIA_WASM_PARITY_CLI="$talia" node scripts/build/wasm_smoke.mjs

# Check the committed page, the Workbench in an insecure context and browser cleanup.
# Before the first run, install Playwright's Chromium as described in serve-ui/README.md.
test-serve-ui:
    #!/usr/bin/env bash
    set -euo pipefail
    if ! command -v bun >/dev/null; then
        echo "test-serve-ui: bun is not installed, so the page was not compared with its source"
        [ "${TALIA_REQUIRE_TOOLS:-}" != 1 ]
        exit
    fi
    just test-serve-ui-fixtures
    just test-serve-ui-browser

# Compare the recorded Workbench responses with the selected CLI.
test-serve-ui-fixtures:
    #!/usr/bin/env bash
    set -euo pipefail
    talia=""
    if [ -n "${TALIA_BIN:-}" ]; then
        talia="$(realpath "$TALIA_BIN")"
    elif [ -x "$PWD/target/test-fast/talia" ]; then
        talia="$PWD/target/test-fast/talia"
    elif [ "${TALIA_REQUIRE_TOOLS:-}" = 1 ]; then
        cargo build --profile test-fast --features test-hooks --locked --bin talia
        talia="$PWD/target/test-fast/talia"
    fi
    if [ -n "$talia" ]; then
        TALIA_BIN="$talia" python3 -B serve-ui/fixtures/record-actuals.py --check
        TALIA_BIN="$talia" python3 -B serve-ui/fixtures/record-served.py --check
    else
        echo "test-serve-ui: no talia binary at hand, so the recorded fixtures of serve-ui/fixtures were not checked"
    fi

# Run all Bun units and the Playwright pages. CI passes in the existing WASM build.
test-serve-ui-browser:
    #!/usr/bin/env bash
    set -euo pipefail
    if [ -z "${TALIA_WASM:-}" ] && ! cargo build --profile wasm-release --target wasm32-unknown-unknown --no-default-features --lib --locked; then
        echo "test-serve-ui: the page tests draw with talia.wasm, which could not be built (is the target wasm32-unknown-unknown installed?); build it, or set TALIA_WASM to a talia.wasm" >&2
        exit 1
    fi
    TALIA_WASM="$(realpath "${TALIA_WASM:-$PWD/target/wasm32-unknown-unknown/wasm-release/talia.wasm}")"
    export TALIA_WASM
    cd serve-ui
    bun install --frozen-lockfile
    bun run check

# Build the site (site/, talia.run) with this commit's talia and talia.wasm, and check it: the engine output that the
# site records (site/lib/recorded, site/lib/demo/data) is what talia gives today, talia.wasm gives the same output,
# every link inside the built site resolves, and the TypeScript and Biome checks pass. Needs Bun, Node and the target wasm32-unknown-unknown. Without bun it says so, and
# it fails only when TALIA_REQUIRE_TOOLS=1. The built site is site/out/, with site/public/talia/talia.wasm in it.
# The native talia is the program that the tests build (profile test-fast, with the test hooks), which a run of the
# tests has already built; TALIA_BIN names another one, such as the release program of a release candidate. The
# records are deterministic and their checks stop far below their clock bound, so the profile changes no output.
# talia.wasm is built with wasm-release, the build that the site deploys; TALIA_WASM names a ready one of this commit's
# sources (as for test-serve-ui), and then nothing is built for it.
site-check:
    #!/usr/bin/env bash
    set -euo pipefail
    if ! command -v bun >/dev/null; then
        echo "site-check: bun is not installed, so the site was not built or checked"
        [ "${TALIA_REQUIRE_TOOLS:-}" != 1 ]
        exit
    fi
    if [ -n "${TALIA_BIN:-}" ]; then
        talia="$(realpath "$TALIA_BIN")"
    else
        cargo build --profile test-fast --features test-hooks --locked --bin talia
        talia="$PWD/target/test-fast/talia"
    fi
    if [ -n "${TALIA_WASM:-}" ]; then
        wasm="$(realpath "$TALIA_WASM")"
    else
        cargo build --profile wasm-release --target wasm32-unknown-unknown --no-default-features --lib --locked
        wasm="$PWD/target/wasm32-unknown-unknown/wasm-release/talia.wasm"
    fi
    mkdir -p site/public/talia
    cp "$wasm" site/public/talia/talia.wasm
    cd site
    bun install --frozen-lockfile
    TALIA_BIN="$talia" bun run verify
    bun run types:check
    bun run lint

# Verify that every tracked file has a rule and check the expected units for sample paths.
test-selector:
    bun test ./scripts/testing

test-ci-scripts:
    bun scripts/ci/test_scripts.ts

lint-workflows:
    bun scripts/ci/lint_workflows.ts

test-ci: lint-workflows test-ci-scripts
    python3 -B -m unittest discover -s tests/python -p test_z3_cmake.py

# The fuzz harness is its own workspace with its own Cargo.lock. Its build folder is target/talia-fuzz; it must
# never be the root crate's folder `target`: two lockfiles in one folder break the root build.

# Fuzz, differential mode: run MODELS generated models on the talia binary BIN. Native is the reference; TLC, Z3
# and Apalache are compared with it, and OLD (a second binary, or "") with BIN. Prints the coverage table and one
# row for each cause. TALIA_FUZZ_CPUS is the CPU list (default 2-15,18-31), TALIA_FUZZ_OUT the output folder,
# TALIA_FUZZ_JOBS the models at a time (default: what fits in MemAvailable less 8 GiB, 3.5 GiB for each). Source the tool environment first (TALIA_TLC_JAR, TALIA_JAVA, TALIA_APALACHE).
fuzz-diff BIN OLD="" MODELS="100" SEED="0" *ARGS:
    TALIA_FUZZ_COMMIT="$(git rev-parse --short HEAD)$(git diff --quiet HEAD -- tools/talia-fuzz tests/generated || echo +changes)" cargo run --release --locked --offline --manifest-path tools/talia-fuzz/Cargo.toml --target-dir target/talia-fuzz --bin talia-fuzz -- diff --bin {{quote(BIN)}} --old {{quote(OLD)}} --models {{quote(MODELS)}} --seed {{quote(SEED)}} --cpus "${TALIA_FUZZ_CPUS:-2-15,18-31}" --out "${TALIA_FUZZ_OUT:-}" --jobs "${TALIA_FUZZ_JOBS:-}" {{ARGS}}

# Fuzz, crash mode: run parse, format, load, check and lowering in process with libFuzzer for SECONDS, on TARGET
# (crash_spec: generated models, without the Apalache lowering; crash_spec_apalache: the same with that stage,
# which is slow on nested mapped models, because the text for Apalache grows with the number of paths to each check; crash_text: raw bytes). The last line gives the inputs,
# the inputs each second and libFuzzer's edge coverage (`cov:`): a run with few inputs is a starved run.
# Each run starts from the first corpus in a folder of its own, target/fuzz-corpus/TARGET-<time>, and prints that
# folder; libFuzzer reads a corpus in one process inside SECONDS (0.15 s for each input of crash_spec), so a grown
# corpus is not read again unless TALIA_FUZZ_CORPUS names its folder. TALIA_FUZZ_FORKS processes run at a time
# (14); a crash, more than 8 s or more than 2 GiB of memory on one input is kept in target/fuzz-crashes and the
# run goes on. The build and the run stay on the CPUs of TALIA_FUZZ_CPUS (default 2-15,18-31). The fuzz binary is
# built first, with a run of 1 s, so that SECONDS counts the run and not the build. Needs cargo-bolero.
fuzz-crash TARGET="crash_spec" SECONDS="300" *ARGS:
    #!/usr/bin/env bash
    set -euo pipefail
    cpus="${TALIA_FUZZ_CPUS:-2-15,18-31}"
    corpus="${TALIA_FUZZ_CORPUS:-target/fuzz-corpus/{{TARGET}}-$(date +%Y%m%d-%H%M%S)}"
    crate=(--manifest-path tools/talia-fuzz/Cargo.toml)
    bolero=("${crate[@]}" --target-dir target/talia-fuzz/bolero --no-default-features --sanitizer NONE)
    mkdir -p "$corpus" target/fuzz-crashes/{{TARGET}} target/talia-fuzz/bolero/first-build
    if [ {{quote(TARGET)}} != crash_text ]; then
        taskset -c "$cpus" cargo run --release --locked --offline "${crate[@]}" --target-dir target/talia-fuzz --bin talia-fuzz -- seed-corpus --out "$corpus"
    else
        cp -n tests/compiler/fixtures/valid/*.tal "$corpus/"
    fi
    taskset -c "$cpus" timeout -k 10 780 cargo bolero test crash::tests::crash_text "${bolero[@]}" -T 1s --engine-args=-verbosity=0 --corpus-dir target/talia-fuzz/bolero/first-build --crashes-dir target/talia-fuzz/bolero/first-build > /dev/null
    echo "fuzz-crash: corpus folder $corpus, $(ls "$corpus" | wc -l) inputs at the start"
    code=0
    taskset -c "$cpus" timeout -k 10 $(({{SECONDS}} + 45)) cargo bolero test crash::tests::{{TARGET}} "${bolero[@]}" -T {{quote(SECONDS)}}s --max-input-length 4096 --engine-args=-len_control=0 --engine-args=-fork="${TALIA_FUZZ_FORKS:-14}" --engine-args=-ignore_ooms=1 --engine-args=-ignore_timeouts=1 --engine-args=-ignore_crashes=1 --corpus-dir "$corpus" --crashes-dir target/fuzz-crashes/{{TARGET}} {{ARGS}} 2>&1 | tee "$corpus.log" || code=${PIPESTATUS[0]}
    last="$(grep -E '^#[0-9]+: cov: ' "$corpus.log" | tail -1 || true)"
    inputs="$(echo "$last" | sed -E 's/^#([0-9]+):.*/\1/')"
    echo "fuzz-crash: ${inputs:-0} inputs in {{SECONDS}} s ($(( ${inputs:-0} / {{SECONDS}} )) each second), $(echo "$last" | grep -oE 'cov: [0-9]+' || echo 'cov: none'); log $corpus.log"
    if [ "$code" -eq 124 ]; then echo "fuzz-crash: stopped from outside, 45 s after SECONDS"; exit 1; fi
    exit "$code"

# Fuzz, replay: run the cases of tests/generated/corpus/fuzz_diff on target/release/talia under cargo nextest.
fuzz-replay:
    cargo build --release --locked --offline --bin talia
    cargo nextest run --release --locked --offline --manifest-path tools/talia-fuzz/Cargo.toml --target-dir target/talia-fuzz --profile full --no-capture replay_fuzz_diff_corpus
