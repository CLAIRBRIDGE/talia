use std::{
    fs,
    process::{Command, Output},
    time::{SystemTime, UNIX_EPOCH},
};

fn run(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(arguments)
        .output()
        .unwrap()
}

fn text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn usage_error(arguments: &[&str], expected: &str) {
    let output = run(arguments);
    let message = text(&output);
    assert_eq!(output.status.code(), Some(2), "{message}");
    assert!(message.contains(expected), "{message}");
}

#[test]
fn cli_parse_errors_are_readable() {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "talia-cli-parse-error-{}-{nonce}.tal",
        std::process::id()
    ));
    fs::write(&path, "state count: Int\ninit { ! }\n").unwrap();
    let path_text = path.to_string_lossy();
    let output = run(&["validate", &path_text]);
    let message = text(&output);
    fs::remove_file(path).unwrap();

    assert!(!output.status.success(), "{message}");
    assert!(
        message.contains("unexpected `!`, expected an expression or `choose`"),
        "{message}"
    );
}

#[test]
fn seen_filter_flags_are_rejected_when_the_search_keeps_full_states() {
    let source = "tests/fixtures/contracts/bool_reflexive.tal";
    usage_error(
        &["check", source, "--exact", "--seen-filter-entries", "100"],
        "--seen-filter-entries applies only to a fingerprint search, not with --exact",
    );
    usage_error(
        &[
            "check",
            source,
            "--exact",
            "--seen-filter-entries",
            "100",
            "--seen-filter-direct",
        ],
        "--seen-filter-entries and --seen-filter-direct apply only to a fingerprint search, not with --exact",
    );
    usage_error(
        &[
            "check",
            source,
            "--simulate",
            "1",
            "--depth",
            "2",
            "--seen-filter-entries",
            "100",
        ],
        "--seen-filter-entries applies only to a fingerprint search, not with --simulate",
    );
}

#[test]
fn clap_preserves_check_cross_argument_validation() {
    let source = "tests/fixtures/contracts/bool_reflexive.tal";
    usage_error(
        &["check", source, "--workers", "0"],
        "needs a positive integer",
    );
    usage_error(
        &["check", source, "--simulate", "1"],
        "--simulate and --depth must be provided together",
    );
    usage_error(
        &["check", source, "--seed", "1"],
        "--seed requires --simulate and --depth",
    );
    usage_error(
        &["check", source, "--engine", "tlc", "--fingerprint"],
        "--fingerprint applies only to --engine native or parity",
    );
    usage_error(
        &["check", source, "--engine", "symbolic", "--fingerprint"],
        "--fingerprint applies only to --engine native or parity",
    );
    usage_error(
        &["check", source, "--engine", "tlc", "--exact"],
        "--exact applies only to --engine native or parity",
    );
    usage_error(
        &["check", source, "--exact", "--fingerprint"],
        "cannot be used with",
    );
    for engine in ["symbolic", "apalache", "parity-symbolic"] {
        usage_error(
            &["check", source, "--engine", engine, "--workers", "2"],
            "--workers applies only to --engine native, tlc or parity",
        );
    }
    for engine in ["tlc", "symbolic"] {
        usage_error(
            &["check", source, "--engine", engine, "--stop-at-first"],
            "--stop-at-first applies only to --engine native",
        );
    }
    usage_error(
        &[
            "check",
            source,
            "--engine",
            "tlc",
            "--simulate",
            "1",
            "--depth",
            "1",
            "--max-millis",
            "5",
        ],
        "--max-states and --max-millis cannot be combined with --simulate",
    );
    usage_error(
        &[
            "check",
            source,
            "--engine",
            "symbolic",
            "--memory-limit",
            "0",
        ],
        "needs a positive integer",
    );
    usage_error(
        &[
            "check",
            source,
            "--engine",
            "apalache",
            "--simulate",
            "1",
            "--depth",
            "1",
        ],
        "--simulate applies only to --engine native",
    );
    usage_error(
        &[
            "check",
            source,
            "--simulate",
            "1",
            "--depth",
            "1",
            "--fingerprint",
        ],
        "--simulate cannot be combined with --exact, --fingerprint or --stop-at-first",
    );
    usage_error(
        &[
            "check",
            source,
            "--simulate",
            "1",
            "--depth",
            "1",
            "--exact",
        ],
        "--simulate cannot be combined with --exact, --fingerprint or --stop-at-first",
    );
    usage_error(
        &["check", source, "--engine", "parity", "--stop-at-first"],
        "--stop-at-first applies only to --engine native",
    );
    usage_error(
        &["check", source, "--engine", "tlc", "--tlc-parity"],
        "--tlc-parity applies only to --engine native",
    );
    usage_error(
        &["check", source, "--engine", "parity", "--tlc-parity"],
        "--tlc-parity applies only to --engine native",
    );
    usage_error(
        &["check", source, "--tlc-parity", "--stop-at-first"],
        "--tlc-parity cannot be combined with --stop-at-first or --simulate",
    );
    for removed in ["both", "both-symbolic"] {
        usage_error(&["check", source, "--engine", removed], "invalid value");
    }
}

#[test]
fn memory_budget_help_and_engine_minimums_are_clear() {
    let help = run(&["check", "--help"]);
    let message = text(&help);
    assert!(help.status.success(), "{message}");
    let words = message.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(
        words.contains(
            "Total run memory budget in MB (default: 3/4 of the memory of the machine for every engine"
        ),
        "{message}"
    );
    assert!(
        words.contains("At the hard limit, the limit plus a quarter (at least plus 64 MB), Talia ends the run at once"),
        "{message}"
    );

    let source = "tests/fixtures/contracts/bool_reflexive.tal";
    usage_error(
        &[
            "check",
            source,
            "--engine",
            "native",
            "--memory-limit",
            "15",
        ],
        "memory budget of 15 MB is too small for --engine native; minimum is 16 MB",
    );
    usage_error(
        &[
            "check",
            source,
            "--engine",
            "parity-symbolic",
            "--memory-limit",
            "4095",
        ],
        "memory budget of 4095 MB is too small for --engine parity-symbolic; minimum is 4096 MB",
    );
}

#[test]
fn clap_preserves_unknown_flags_default_engine_and_certification_restriction() {
    let source = "tests/fixtures/contracts/bool_reflexive.tal";
    usage_error(
        &["check", source, "--unknown-flag"],
        "unexpected argument '--unknown-flag'",
    );
    usage_error(
        &[
            "compile",
            source,
            "--out",
            "/work/talia-unused-output",
            "--backend",
            "legacy",
            "--certify-translation",
        ],
        "--certify-translation requires --backend structured",
    );

    let output = run(&["check", source, "--property", "reflexive", "--json"]);
    let message = text(&output);
    assert!(output.status.success(), "{message}");
    assert!(message.contains("\"engine\":\"native\""), "{message}");
}

#[test]
fn legacy_backend_is_hidden_from_help_but_reachable_for_parity_tooling() {
    for arguments in [
        &["--help"][..],
        &["compile", "--help"],
        &["validate", "--help"],
    ] {
        let output = run(arguments);
        let message = text(&output);
        assert!(output.status.success(), "{message}");
        assert!(!message.contains("--backend"), "{message}");
        assert!(!message.contains("legacy"), "{message}");
    }
    let source = "tests/fixtures/contracts/bool_reflexive.tal";
    for backend in ["structured", "legacy"] {
        let output = run(&["validate", source, "--backend", backend]);
        let message = text(&output);
        assert!(output.status.success(), "{backend}: {message}");
        assert!(message.contains("Validated "), "{backend}: {message}");
    }
}

#[test]
fn inductive_flag_is_documented_and_restricted_to_symbolic_engines() {
    let help = run(&["check", "--help"]);
    let message = text(&help);
    assert!(help.status.success(), "{message}");
    assert!(message.contains("--inductive <NAME>"), "{message}");
    assert!(
        message.contains("Prove a named invariant by induction"),
        "{message}"
    );

    usage_error(
        &[
            "check",
            "tests/fixtures/contracts/bool_reflexive.tal",
            "--engine",
            "native",
            "--inductive",
            "reflexive",
        ],
        "--inductive applies only to --engine symbolic, apalache, or parity-symbolic",
    );
}

#[test]
fn tlc_workaround_opt_out_is_documented_on_emitting_commands() {
    for command in ["compile", "validate", "check"] {
        let help = run(&[command, "--help"]);
        let message = text(&help);
        assert!(help.status.success(), "{command}: {message}");
        assert!(
            message.contains("--no-fold-constant-eventually"),
            "{command}: {message}"
        );
        assert!(message.contains("TLC 1.7.4"), "{command}: {message}");
    }
}
