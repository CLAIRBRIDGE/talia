use std::process::Command;

const MODELS: &str = "tests/fixtures/evaluation-order";
const MESSAGE: &str =
    "warning: native and TLC can visit the elements of this set in different orders";

fn path(file: &str) -> String {
    format!("{MODELS}/{file}.tal")
}

fn warned(file: &str) -> (Vec<(u32, bool)>, Option<i32>) {
    let out = std::env::temp_dir().join(format!("evaluation-order-{}-{file}", std::process::id()));
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["compile", "--out"])
        .arg(&out)
        .arg(path(file))
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&out);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let lines = stderr
        .lines()
        .filter(|line| line.starts_with(MESSAGE))
        .map(|line| {
            let place = line.rsplit_once(&format!("{}:", path(file))).unwrap().1;
            let number = place.trim_end_matches(')').parse().unwrap();
            (
                number,
                line.contains("in a library function that this call runs"),
            )
        })
        .collect();
    (lines, output.status.code())
}

#[test]
fn a_body_that_can_fail_over_a_set_of_other_values_warns_once_per_line() {
    let cases: &[(&str, &[(u32, bool)])] = &[
        ("guarded", &[(6, false)]),
        ("record_pick", &[(6, false)]),
        (
            "failing_forms",
            &[
                (11, false),
                (12, false),
                (13, false),
                (14, false),
                (15, false),
                (16, false),
                (17, false),
            ],
        ),
        ("library_call", &[(11, true)]),
        ("quiet", &[]),
        ("pick_after", &[]),
        ("pick_before", &[]),
        ("pick_none", &[]),
        ("pick_negative", &[]),
        ("pick_enums", &[]),
        ("pick_two_binders", &[]),
    ];
    let mut wrong = Vec::new();
    for (file, expected) in cases {
        let (lines, code) = warned(file);
        if lines != *expected || code != Some(0) {
            wrong.push(format!(
                "{file}: warned at {lines:?}, exit {code:?}; expected {expected:?}, exit 0"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_warning_is_in_the_json_report_and_changes_no_result_or_exit_code() {
    for (file, count) in [("failing_forms", 7), ("quiet", 0)] {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", &path(file), "--engine", "native", "--json"])
            .args([
                "--workers",
                "1",
                "--memory-limit",
                "4000",
                "--timeout",
                "60",
            ])
            .output()
            .unwrap();
        let report: serde_json::Value =
            serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
                panic!(
                    "{file}: {error}: {}",
                    String::from_utf8_lossy(&output.stdout)
                )
            });
        let warnings = report["warnings"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|warning| warning["kind"] == "evaluation_order")
            .count();
        assert_eq!(warnings, count, "{file}: {report:#}");
        assert_eq!(output.status.code(), Some(0), "{file}: {report:#}");
        let jobs = report["jobs"].as_array().unwrap();
        assert!(
            jobs.iter().all(|job| job["actual"] == "Holds"),
            "{file}: {report:#}"
        );
    }
}

mod tool_tlc;
mod tool_z3;
