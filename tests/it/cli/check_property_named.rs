use std::process::{Command, Output};

fn run(file: &str, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", file])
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

const LEFT_OUT: &str = "tests/fixtures/selection/left_out.tal";
const TWO_SPECS: &str = "tests/fixtures/selection/two_specs.tal";

#[test]
fn a_named_property_that_the_check_list_leaves_out_is_an_error_on_each_engine() {
    for engine in ["native", "tlc", "symbolic", "apalache", "parity"] {
        for json in [false, true] {
            let mut arguments = vec!["--engine", engine, "--property", "i1", "--property", "i2"];
            if json {
                arguments.push("--json");
            }
            let output = run(LEFT_OUT, &arguments);
            let output_text = text(&output);
            assert_eq!(output.status.code(), Some(2), "{engine} {output_text}");
            assert!(
                output_text.contains("property \"i2\" has no job to run"),
                "{engine} {output_text}"
            );
            assert!(
                output_text.contains(
                    "no spec of the selection checks it; properties with a job: <structural>, i1"
                ),
                "{engine} {output_text}"
            );
            assert!(!output_text.contains("holds"), "{engine} {output_text}");
        }
    }
}

#[test]
fn a_named_property_in_another_scenario_is_an_error_and_the_union_is_the_control() {
    let output = run(
        TWO_SPECS,
        &["--scenario", "main", "--property", "i1", "--property", "i2"],
    );
    let output_text = text(&output);
    assert_eq!(output.status.code(), Some(2), "{output_text}");
    assert!(output_text.contains("property \"i2\" has no job to run"));
    assert!(output_text.contains("another scenario"), "{output_text}");

    let control = run(
        TWO_SPECS,
        &["--engine", "native", "--property", "i1", "--property", "i2"],
    );
    assert!(control.status.success(), "{}", text(&control));
}

#[test]
fn a_property_named_twice_or_alone_with_a_job_still_runs() {
    let twice = run(
        LEFT_OUT,
        &["--engine", "native", "--property", "i1", "--property", "i1"],
    );
    assert!(twice.status.success(), "{}", text(&twice));
    let alone = run(LEFT_OUT, &["--engine", "native", "--property", "i1"]);
    assert!(alone.status.success(), "{}", text(&alone));
    let left_out = run(LEFT_OUT, &["--engine", "native", "--property", "i2"]);
    assert_eq!(left_out.status.code(), Some(2), "{}", text(&left_out));
}
