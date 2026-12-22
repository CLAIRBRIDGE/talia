use std::process::{Command, Output};

const DEEP: &str = "tests/self/result_logic/repros/deep_report.tal";

fn check(arguments: &[&str], no_color: Option<&str>) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args(["check", DEEP, "--workers", "1", "--timeout", "60"])
        .args(arguments)
        .env_remove("NO_COLOR");
    if let Some(value) = no_color {
        command.env("NO_COLOR", value);
    }
    command.output().unwrap()
}

fn stdout(arguments: &[&str], no_color: Option<&str>) -> String {
    String::from_utf8(check(arguments, no_color).stdout).unwrap()
}

fn strip(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(start) = rest.find("\x1b[") {
        out.push_str(&rest[..start]);
        let end = rest[start..].find('m').unwrap();
        rest = &rest[start + end + 1..];
    }
    out + rest
}

#[test]
fn piped_text_has_no_escape_codes_in_auto_and_never() {
    let auto = stdout(&[], None);
    assert!(auto.contains("✗ deadlock:"), "{auto}");
    assert!(!auto.contains('\x1b'), "{auto}");
    assert_eq!(stdout(&["--color", "auto"], None), auto);
    assert_eq!(stdout(&["--color", "never"], None), auto);
}

#[test]
fn always_colors_a_pipe_and_adds_only_escape_codes() {
    let plain = stdout(&["--color", "never"], None);
    let colored = stdout(&["--color", "always"], None);
    assert!(colored.contains('\x1b'), "{colored}");
    assert_eq!(strip(&colored), plain);
    for styled in [
        "\x1b[1;31m✗ deadlock:\x1b[0m no action",
        "\x1b[1;31m✗\x1b[0m \x1b[1mfails_deep\x1b[0m has a counterexample",
        "\x1b[2mdeep_report.tal:38\x1b[0m\n",
        "\x1b[1m1 more\x1b[0m \x1b[2m(deep_report.tal:20)\x1b[0m",
        "\x1b[2mIf this stop is correct, add `allow Deadlock` to the spec.\x1b[0m",
    ] {
        assert!(colored.contains(styled), "{styled:?} in {colored}");
    }
}

#[test]
fn no_color_stops_auto_but_not_always() {
    let plain = stdout(&["--color", "never"], None);
    assert_eq!(stdout(&[], Some("1")), plain);
    assert_eq!(stdout(&["--color", "auto"], Some("any value")), plain);
    assert_eq!(stdout(&["--color", "never"], Some("1")), plain);
    assert!(stdout(&["--color", "always"], Some("1")).contains('\x1b'));
    assert_eq!(stdout(&[], Some("")), plain);
    assert!(stdout(&["--color", "always"], Some("")).contains('\x1b'));
}

#[test]
fn json_never_has_color() {
    for value in ["auto", "always", "never"] {
        for no_color in [None, Some("1")] {
            let json = stdout(&["--json", "--color", value], no_color);
            assert!(!json.contains('\x1b'), "{json}");
            assert!(!json.contains("\\u001b"), "{json}");
            serde_json::from_str::<serde_json::Value>(&json).unwrap();
        }
    }
}

#[test]
fn an_unknown_value_is_a_usage_error() {
    let output = check(&["--color", "sometimes"], None);
    assert_eq!(output.status.code(), Some(2));
}
