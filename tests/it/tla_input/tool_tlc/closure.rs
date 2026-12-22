use super::*;

fn imported(spec: &str) -> (std::process::Output, String) {
    let out = new_folder(spec);
    let output = talia(&[
        "import",
        fixture(&format!("{spec}.tla")).to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let text = std::fs::read_to_string(out.join(format!("{spec}.tal"))).unwrap_or_default();
    if output.status.success() {
        let _ = std::fs::remove_dir_all(&out);
    } else {
        assert!(!out.exists(), "a refused import wrote {}", out.display());
    }
    (output, text)
}

pub(super) fn accepts(spec: &str, fragment: &str) {
    accepts_all(spec, &[fragment]);
}

pub(super) fn accepts_all(spec: &str, fragments: &[&str]) {
    let (output, text) = imported(spec);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    for fragment in fragments {
        assert!(
            text.contains(fragment),
            "{spec}: missing {fragment:?} in {text}"
        );
    }
}

pub(super) fn refuses(spec: &str, fragments: &[&str]) {
    refusal(spec, fragments);
}

pub(super) fn refuses_cast(
    spec: &str,
    cast_place: &str,
    value_place: &str,
    ty: &str,
    fragments: &[&str],
) {
    let stderr = refusal(spec, fragments);
    let file = fixture(&format!("{spec}.tla"));
    let file = file.display();
    let prefix = format!(
        "{file}:{cast_place}: the value at {file}:{value_place} does not fit the cast {ty}: "
    );
    let stderr = crate::support::without_gate(&stderr);
    assert!(
        stderr.starts_with(&prefix),
        "{spec}: expected {prefix:?} at the start of {stderr}"
    );
}

fn refusal(spec: &str, fragments: &[&str]) -> String {
    let (output, text) = imported(spec);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{spec}: {stderr}");
    assert!(!stderr.contains("internal error"), "{spec}: {stderr}");
    assert!(text.is_empty(), "{spec}: {text}");
    for fragment in fragments {
        assert!(
            stderr.contains(fragment),
            "{spec}: expected {fragment:?} in {stderr}"
        );
    }
    stderr.into_owned()
}

#[test]
fn closure_file_measures_use_the_comment_path_and_reject_bad_entries() {
    for spec in ["FileMeasure", "FileMeasureComment"] {
        accepts(spec, "decreases hi - lo");
    }
    refuses(
        "FileMeasureBare",
        &[
            "FileMeasureBare.tla:5:46:",
            "does not visibly shrink a parameter",
        ],
    );
    refuses(
        "FileMeasureConflict",
        &[
            "FileMeasureConflict.tla:5:3:",
            "two decreases measures",
            "FileMeasureConflict.types:1:1",
        ],
    );
    refuses(
        "FileMeasureTwinFile",
        &[
            "FileMeasureTwinFile.types:1:1:",
            "two decreases measures",
            "FileMeasureTwinFile.types:2:1",
        ],
    );
    refuses(
        "FileMeasureUnknown",
        &[
            "FileMeasureUnknown.types:1:1:",
            "Missing names nothing",
            "FileMeasureUnknown.tla:1:6",
        ],
    );
    refuses(
        "FileMeasureTrailing",
        &[
            "FileMeasureTrailing.types:1:26:",
            "expected the end of the decreases measure",
        ],
    );
    refuses(
        "FileMeasureNonInt",
        &[
            "FileMeasureNonInt.types:1:18:",
            "decreases measure of Count must be an integer",
            "typing class T2",
        ],
    );
    refuses(
        "FileMeasureVariable",
        &["FileMeasureVariable.types:1:1:", "decreases", "a VARIABLE"],
    );
    refuses(
        "FileMeasureTwinComment",
        &[
            "FileMeasureTwinComment.tla:5:3:",
            "two decreases measures",
            "FileMeasureTwinComment.tla:6:3",
        ],
    );
    if !tlc_available("closure_file_measures_use_the_comment_path_and_reject_bad_entries") {
        return;
    }
    for spec in ["FileMeasure", "FileMeasureComment"] {
        assert_equal(
            spec,
            &format!("{spec}.cfg"),
            &[
                ("Span", "holds", Some(7)),
                ("Small", "violated", None),
                ("deadlock", "deadlock", None),
            ],
        );
    }
}

#[test]
fn closure_a_wrong_measure_stops_native_with_the_existing_measure_error() {
    for (spec, message) in [
        ("FileMeasureWrong", "does not decrease"),
        ("FileMeasureWrongComment", "does not decrease"),
        ("FileMeasureNegative", "has a negative decreases measure"),
        (
            "FileMeasureNegativeComment",
            "has a negative decreases measure",
        ),
    ] {
        accepts(spec, "decreases");
        if !tlc_available("closure_a_wrong_measure_stops_native_with_the_existing_measure_error") {
            continue;
        }
        let report = judge(spec, &format!("{spec}.cfg"));
        let rows = report["rows"].as_array().unwrap();
        let span = rows.iter().find(|row| row["job"] == "Span").unwrap();
        assert_eq!(span["tlc"]["verdict"], "holds", "{report:#}");
        assert_eq!(span["native"]["verdict"], "error", "{report:#}");
        assert!(
            span["native"]["detail"]
                .as_str()
                .unwrap_or_default()
                .contains(message),
            "{report:#}"
        );
        assert_eq!(report["equal"], false, "{report:#}");
    }
}

#[test]
fn closure_casts_check_the_value_and_preserve_the_next_value_boundary() {
    for (spec, cast_place, value_place) in [
        ("CastWrong", "4:20", "4:28"),
        ("CastNextWrong", "5:20", "5:28"),
        ("CastExpanded", "6:31", "6:44"),
        ("CastUnused", "6:31", "6:39"),
        ("CastDiscard", "7:40", "7:48"),
    ] {
        refuses_cast(
            spec,
            cast_place,
            value_place,
            "Bool",
            &["one value has two kinds"],
        );
    }
    refuses(
        "CastConflict",
        &[
            "CastConflict.tla:7:19:",
            "cast Bool",
            "One has annotation Int at",
            "CastConflict.types:1:1",
            "CastConflict.types:1:6:",
        ],
    );
    refuses(
        "CastNotValue",
        &[
            "CastNotValue.tla:6:8:",
            "a cast belongs to the next single value",
        ],
    );
    refuses(
        "CastUnknownType",
        &["CastUnknownType.tla:6:19:", "unknown type Missing"],
    );
    refuses(
        "CastNonType",
        &["CastNonType.tla:6:8:", "a cast needs a type"],
    );
    refuses(
        "CastResultConflict",
        &[
            "CastResultConflict.types:1:1:",
            "declared type Int",
            "cast Bool at",
            "CastResultConflict.tla:4:19",
        ],
    );
    refuses(
        "CastStop",
        &[
            "CastStop.tla:6:8:",
            "\\A or \\E over values whose order in TLC",
        ],
    );
    refuses(
        "CastValueBare",
        &[
            "CastValueBare.tla:6:13:",
            "one value has two kinds",
            "typing class T2",
        ],
    );
    for (spec, value) in [
        ("CastWrongControl", "1 == 1"),
        ("CastNextOnly", "1 == 1"),
        ("CastParen", "if x"),
        ("CastConflictControl", "one == one"),
        ("CastRead", "Some(1)"),
        ("CastTuple", "(1, x)"),
        ("CastName", "n.0 == 1"),
        ("CastNested", "1 == 1"),
        ("CastExpandedControl", "1 == 1"),
        ("CastRecordRead", "Some("),
        ("CastResultControl", "const one: Bool = True"),
        ("CastStopControl", "a: 1"),
        ("CastUnusedControl", "1 == 1"),
        ("CastDiscardControl", "1 == 1"),
    ] {
        let (output, text) = imported(spec);
        assert!(
            output.status.success(),
            "{spec}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(text.contains("invariant inv"), "{spec}: {text}");
        assert!(text.contains(value), "{spec}: missing {value:?} in {text}");
    }
    accepts("CastValue", "type Location");
    accepts("CastValue", "Floor(0)");
    if !tlc_available("closure_casts_check_the_value_and_preserve_the_next_value_boundary") {
        return;
    }
    assert_equal(
        "CastValue",
        "CastValue.cfg",
        &[
            ("Inv", "holds", Some(3)),
            ("NeverNode", "violated", None),
            ("deadlock", "holds", Some(3)),
        ],
    );
    for spec in [
        "CastWrongControl",
        "CastNextOnly",
        "CastParen",
        "CastConflictControl",
        "CastRead",
        "CastTuple",
        "CastName",
        "CastNested",
        "CastExpandedControl",
        "CastRecordRead",
        "CastResultControl",
        "CastUnusedControl",
        "CastDiscardControl",
    ] {
        assert_equal(
            spec,
            &format!("{spec}.cfg"),
            &[("Inv", "holds", Some(2)), ("deadlock", "holds", Some(2))],
        );
    }
    assert_equal(
        "CastStopControl",
        "CastStopControl.cfg",
        &[("Inv", "violated", None), ("deadlock", "holds", Some(2))],
    );
}
