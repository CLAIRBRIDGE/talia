use crate::support;

use serde_json::Value;
use std::{fs, path::PathBuf, process::Command};

fn check(entry: &str, engine: &str, extra: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            entry,
            "--engine",
            engine,
            "--json",
            "--no-assumption-check",
        ])
        .args(extra)
        .output()
        .unwrap()
}

fn output_text(output: &std::process::Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn jobs(output: &std::process::Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!("{error}: {}", output_text(output));
    })
}

const TYPE_IDENTITY_FIXTURES: [&str; 5] = [
    "tests/fixtures/instances/module_types.tal",
    "tests/fixtures/instances/indexed_module_types.tal",
    "tests/fixtures/instances/generic_equal.tal",
    "tests/fixtures/instances/generic_alias_equal.tal",
    "tests/fixtures/instances/same_name_coexists.tal",
];

const INSTANCE_ACCESS_FIXTURES: [(&str, u64); 6] = [
    ("tests/fixtures/instances/access_ordinary/model.tal", 3),
    ("tests/fixtures/instances/access_mapped/model.tal", 3),
    ("tests/fixtures/instances/access_nested/model.tal", 2),
    ("tests/fixtures/instances/access_indexed/model.tal", 6),
    ("tests/fixtures/instances/nested_refinement/model.tal", 3),
    ("tests/fixtures/instances/qualified_types/model.tal", 1),
];

const NESTED_PROJECT_WRITE_FIXTURE: &str =
    "tests/fixtures/instances/nested_project_write/model.tal";

const PARITY_MODULE_FIXTURES: [&str; 6] = [
    "tests/fixtures/modules/parity_p1/e.tal",
    "tests/fixtures/modules/parity_p1/mapped.tal",
    "tests/fixtures/modules/parity_p2/e.tal",
    "tests/fixtures/modules/parity_p5/e.tal",
    "tests/fixtures/modules/parity_p12/same.tal",
    "tests/fixtures/modules/parity_mapping_fold/concrete.tal",
];

#[test]
fn bare_relative_entry_keeps_functions_shared_with_a_mapped_module() {
    let fixture = PathBuf::from("tests/fixtures/modules/parity_p13");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["validate", "main.tal"])
        .current_dir(&fixture)
        .output()
        .unwrap();
    let text = output_text(&output);
    assert!(output.status.success(), "{}: {text}", fixture.display());
    assert!(
        text.contains("Validated 14 declarations and 3 checking jobs"),
        "{}: {text}",
        fixture.display()
    );
}

#[test]
fn project_entry_may_write_nested_instance_state() {
    let output = check(NESTED_PROJECT_WRITE_FIXTURE, "native", &[]);
    let text = output_text(&output);
    assert!(output.status.success(), "{text}");
    assert!(
        jobs(&output)["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .all(|job| job["matched"] == true && job["states"].as_u64() == Some(2)),
        "{text}"
    );
}

#[test]
fn instance_access_forms_hold_with_expected_native_state_counts() {
    for (fixture, expected_states) in INSTANCE_ACCESS_FIXTURES {
        let output = check(fixture, "native", &[]);
        let text = output_text(&output);
        assert!(output.status.success(), "{fixture}: {text}");
        assert!(
            jobs(&output)["jobs"].as_array().unwrap().iter().all(|job| {
                job["matched"] == true && job["states"].as_u64() == Some(expected_states)
            }),
            "{fixture}: {text}"
        );
    }
}

#[test]
fn module_type_identity_holds_in_native_models() {
    for fixture in TYPE_IDENTITY_FIXTURES {
        let output = check(fixture, "native", &[]);
        let text = output_text(&output);
        assert!(output.status.success(), "{fixture}: {text}");
        assert!(
            jobs(&output)["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .all(|job| job["matched"] == true),
            "{fixture}: {text}"
        );
    }
    let view = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "view",
            "tests/fixtures/instances/module_types.tal",
            "--json",
        ])
        .output()
        .unwrap();
    let text = output_text(&view);
    assert!(view.status.success(), "{text}");
    assert!(text.contains("left.phase"), "{text}");
    assert!(text.contains("right.snapshot"), "{text}");
    assert!(!text.contains("left__Phase"), "{text}");

    let trace = check(
        "tests/fixtures/instances/same_name_coexists.tal",
        "native",
        &["--property", "initial_values"],
    );
    let text = output_text(&trace);
    assert!(trace.status.success(), "{text}");
    assert!(text.contains("\"after\":\"red_light.Off\""), "{text}");
    assert!(text.contains("\"after\":\"blue_light.On\""), "{text}");
}

#[test]
fn used_type_is_the_same_module_type_argument() {
    let fixture = "tests/fixtures/instances/shared_use_type_argument/concrete.tal";
    let output = check(fixture, "native", &[]);
    let text = output_text(&output);
    assert!(output.status.success(), "{text}");
    assert!(
        jobs(&output)["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .all(|job| job["matched"] == true),
        "{text}"
    );
}

#[test]
fn module_type_arguments_pass_through_nested_instances() {
    let root = "tests/fixtures/instances/module_type_pass_through";
    let valid = format!("{root}/valid.tal");
    let output = check(&valid, "native", &[]);
    let text = output_text(&output);
    assert!(output.status.success(), "{text}");
    assert!(
        jobs(&output)["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .all(|job| job["matched"] == true),
        "{text}"
    );

    let mismatch = format!("{root}/mismatch.tal");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["validate", &mismatch])
        .output()
        .unwrap();
    let text = output_text(&output);
    assert!(!output.status.success(), "{text}");
    assert!(
        text.contains("incompatible types: Left and Right"),
        "{text}"
    );
}

#[test]
fn module_type_identity_rejects_only_distinct_types() {
    for (fixture, mismatch) in [
        (
            "tests/fixtures/instances/generic_mismatch.tal",
            "incompatible types: Int and Bool",
        ),
        (
            "tests/fixtures/instances/same_name_distinct.tal",
            "incompatible types: red_light.Phase and blue_light.Phase",
        ),
        (
            "tests/fixtures/instances/entry_type_distinct.tal",
            "incompatible types: entry_type_distinct.Phase and red_light.Phase",
        ),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["validate", fixture])
            .output()
            .unwrap();
        let text = output_text(&output);
        assert!(!output.status.success(), "{fixture}: {text}");
        assert!(text.contains(mismatch), "{fixture}: {text}");
    }
}

#[test]
fn module_types_have_stable_module_qualified_tla_names() {
    let root = std::env::temp_dir().join(format!(
        "talia-instance-types-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "compile",
            "tests/fixtures/instances/same_name_coexists.tal",
            "--out",
        ])
        .arg(&root)
        .output()
        .unwrap();
    let text = output_text(&output);
    assert!(output.status.success(), "{text}");
    let tla = fs::read_to_string(root.join("Model.tla")).unwrap();
    for generated in [
        "red_light__Phase",
        "blue_light__Phase",
        "Red_light__Off",
        "Blue_light__Off",
    ] {
        assert!(tla.contains(generated), "missing {generated}: {tla}");
    }
    assert!(!tla.contains("red__Phase"), "{tla}");
    assert!(!tla.contains("blue__Phase"), "{tla}");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn native_instances_have_expected_state_counts() {
    let ordinary = check("tests/fixtures/instances/two_channels.tal", "native", &[]);
    assert!(ordinary.status.success(), "{}", output_text(&ordinary));
    let ordinary = jobs(&ordinary);
    assert!(
        ordinary["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .all(|job| job["states"] == 6)
    );
    let witness = ordinary["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "request_used")
        .unwrap();
    let witness_text = witness.to_string();
    assert!(witness_text.contains("requests.buffer"), "{witness_text}");
    assert!(witness_text.contains("requests.send"), "{witness_text}");
    assert!(!witness_text.contains("requests__"), "{witness_text}");
    let view = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "view",
            "tests/fixtures/instances/two_channels.tal",
            "--json",
        ])
        .output()
        .unwrap();
    let view_text = output_text(&view);
    assert!(view.status.success(), "{view_text}");
    assert!(view_text.contains("requests.buffer"), "{view_text}");
    assert!(view_text.contains("replies.send"), "{view_text}");
    assert!(!view_text.contains("requests__"), "{view_text}");

    let indexed = check(
        "tests/fixtures/instances/indexed_channels.tal",
        "native",
        &[],
    );
    assert!(indexed.status.success(), "{}", output_text(&indexed));
    let indexed = jobs(&indexed);
    let counts = indexed["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            (
                job["scenario"].as_str().unwrap(),
                job["states"].as_u64().unwrap(),
            )
        })
        .collect::<Vec<_>>();
    assert!(counts.iter().all(|(scenario, states)| match *scenario {
        "one" => *states == 2,
        "two" => *states == 4,
        _ => false,
    }));
}

#[test]
fn lean_indexed_boundary_reports_flattened_authored_names() {
    let root = std::env::temp_dir().join(format!(
        "talia-instance-lean-boundary-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let out = root.join("out");
    fs::create_dir(&root).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "compile",
            "tests/fixtures/instances/indexed_cells_range.tal",
            "--out",
        ])
        .arg(&out)
        .arg("--certify-translation")
        .env("TALIA_LEAN", "/definitely/missing/lean")
        .output()
        .unwrap();
    let text = output_text(&output);
    assert_eq!(output.status.code(), Some(2), "{text}");
    assert!(text.contains("fixed-domain state `cells.value`"), "{text}");
    assert!(
        text.contains("named action declaration `cells.flip`"),
        "{text}"
    );
    assert!(!text.contains("cells__"), "{text}");
    assert!(!out.exists());
    fs::remove_dir_all(root).unwrap();
}

mod tool_apalache;
mod tool_lean;
mod tool_tlc;
mod tool_z3;
