use crate::support;
use serde_json::Value;
use std::{collections::BTreeMap, fs, path::PathBuf, process::Command};

struct Run {
    code: Option<i32>,
    report: Option<Value>,
    stderr: String,
}

impl Run {
    fn jobs(&self) -> BTreeMap<String, String> {
        let Some(report) = &self.report else {
            panic!("no report: {}", self.stderr);
        };
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|job| {
                (
                    job["property"].as_str().unwrap().to_string(),
                    job["actual"].as_str().unwrap().to_string(),
                )
            })
            .collect()
    }

    fn warnings(&self, kind: &str) -> Vec<String> {
        self.report.as_ref().unwrap()["warnings"]
            .as_array()
            .into_iter()
            .flatten()
            .filter(|warning| warning["kind"] == kind)
            .map(|warning| warning["message"].as_str().unwrap().to_string())
            .collect()
    }
}

fn run(path: &std::path::Path, engine: &str) -> Run {
    let binary = std::env::var_os("TALIA_FAIR_MATRIX_BIN")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_talia").into());
    let output = Command::new(binary)
        .arg("check")
        .arg(path)
        .args(["--engine", engine, "--json", "--timeout", "120"])
        .args(match engine {
            "symbolic" | "apalache" => &["--length", "6"][..],
            "tlc" => &["--workers", "1"][..],
            _ => &[][..],
        })
        .output()
        .unwrap();
    Run {
        code: output.status.code(),
        report: serde_json::from_slice(&output.stdout).ok(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name)
}

fn assert_range_error(model: &str, engine: &str) {
    {
        let run = run(&fixture(model), engine);
        let jobs = run.jobs();
        assert_eq!(run.code, Some(1), "{model} on {engine}: {jobs:?}");
        assert!(
            jobs.iter().all(|(job, actual)| actual == "ToolError"
                || (engine == "symbolic" && job == "<structural>" && actual == "BoundedHolds")),
            "{model} on {engine}: {jobs:?}"
        );
        assert!(
            jobs.values().any(|actual| actual == "ToolError"),
            "{jobs:?}"
        );
        let text = run.report.as_ref().unwrap().to_string();
        assert!(
            text.contains("is outside its declared range"),
            "{model} on {engine}: {text}"
        );
    }
}

fn assert_no_error(model: &str, engine: &str) {
    {
        let run = run(&fixture(model), engine);
        let jobs = run.jobs();
        assert_eq!(run.code, Some(0), "{model} on {engine}: {jobs:?}");
        assert!(
            jobs.values()
                .all(|actual| actual == "Holds" || actual == "BoundedHolds"),
            "{model} on {engine}: {jobs:?}"
        );
    }
}

const ORDER_MODEL: &str = "type P {\n  P1\n  P2\n  P3\n}\n\nconst ps = {P1, P2, P3}\n\n\
state owner: Option(P)\n\n\
init { owner = None }\n\naction take(w: P) {\n  require owner == None\n  next { owner' = Some(w) }\n}\n\n\
step {\n  choose {\n    choose w in ps { take(w) }\n    next { }\n  }\n}\n\n";

const SYMMETRIC: &str = "spec main {\n  symmetric ps\n}\n";

#[test]
fn each_builtin_that_reads_value_order_is_rejected_under_symmetric() {
    let directory = std::env::temp_dir().join(format!("talia-meaning-{}", std::process::id()));
    fs::create_dir_all(&directory).unwrap();
    for (name, reader, property) in [
        ("set-max", "set.max", "owner != Some(set.max(ps))"),
        ("set-min", "set.min", "owner != Some(set.min(ps))"),
        ("max", "set.max", "owner != Some(max(ps))"),
        ("min", "set.min", "owner != Some(min(ps))"),
        (
            "to-list",
            "set.to_list",
            "owner != Some(set.to_list(ps)[1])",
        ),
        (
            "list-max",
            "list.max",
            "owner != Some(list.max(set.to_list(ps)))",
        ),
        (
            "list-min",
            "list.min",
            "owner != Some(list.min(set.to_list(ps)))",
        ),
        ("helper", "set.max", "owner != Some(largest(ps))"),
    ] {
        for form in [
            "invariant p { PROPERTY }",
            "temporal p { always { PROPERTY } }",
        ] {
            let path = directory.join(format!("{name}.tal"));
            let helper = if name == "helper" {
                "fn largest(items: Set(P)) -> P { set.max(items) }"
            } else {
                ""
            };
            let property = format!("{helper}\n\n{}", form.replace("PROPERTY", property));
            fs::write(&path, format!("{ORDER_MODEL}{property}\n\n{SYMMETRIC}")).unwrap();
            let rejected = run(&path, "native");
            assert_eq!(rejected.code, Some(2), "{property}: {}", rejected.stderr);
            let text = format!(
                "{}{}",
                rejected.stderr,
                rejected
                    .report
                    .as_ref()
                    .map(Value::to_string)
                    .unwrap_or_default()
            );
            assert!(
                text.contains("symmetric ps:") && text.contains("reads the order"),
                "{property}: {text}"
            );
            if name != "list-max" && name != "list-min" {
                assert!(text.contains(reader), "{property}: {text}");
            }
            fs::write(
                &path,
                format!("{ORDER_MODEL}{property}\n\nspec main {{}}\n"),
            )
            .unwrap();
            let plain = run(&path, "native");
            assert_eq!(plain.jobs()["p"], "Counterexample", "{property}");
        }
    }
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn an_operand_of_another_type_is_allowed_with_a_symmetric_name_inside() {
    let directory =
        std::env::temp_dir().join(format!("talia-meaning-names-{}", std::process::id()));
    fs::create_dir_all(&directory).unwrap();
    let path = directory.join("model.tal");
    for (helper, property) in [
        (
            "fn indexes(items: List(P)) -> List(Int) { set.to_list(0..(items.size - 1)) }",
            "all p in ps { indexes([p, p]).size == 2 }",
        ),
        (
            "fn extended(items: List(P), length: Int) -> List(Option(P)) {\n  \
             [None for i in set.to_list(0..(length - items.size - 1))]\n}",
            "all p in ps { extended([p], 3).size == 2 }",
        ),
        (
            "fn sizes(items: Set(P)) -> Int { set.max({items.size, 1}) }",
            "sizes(ps) == 3",
        ),
    ] {
        fs::write(
            &path,
            format!("{ORDER_MODEL}{helper}\n\ninvariant p {{ {property} }}\n\n{SYMMETRIC}"),
        )
        .unwrap();
        let run = run(&path, "native");
        assert_eq!(run.code, Some(0), "{helper}: {}", run.stderr);
        assert_eq!(run.jobs()["p"], "Holds", "{helper}");
    }
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn an_operand_that_holds_the_symmetric_enum_is_rejected_in_each_form() {
    let directory =
        std::env::temp_dir().join(format!("talia-meaning-holds-{}", std::process::id()));
    fs::create_dir_all(&directory).unwrap();
    let path = directory.join("model.tal");
    for (helper, property) in [
        (
            "fn first(items: Set(P)) -> P {\n  let same = items\n  set.to_list(same)[0]\n}",
            "first(ps) in ps",
        ),
        (
            "type Box(t) {\n  Box(value: t)\n}\n\n\
             fn listed(items: Set(Box(P))) -> Int { set.to_list(items).size }",
            "listed({Box(value: p) for p in ps}) == 3",
        ),
        (
            "fn pairs(items: Set(P)) -> Int { set.to_list({(i, 0) for i in items}).size }",
            "pairs(ps) == 3",
        ),
        (
            "fn inner(items: Set(P)) -> Int { set.max(0..set.to_list(items).size) }",
            "inner(ps) == 3",
        ),
        (
            "fn same(items: t) -> t { items }",
            "set.to_list(same(ps)).size == 3",
        ),
    ] {
        fs::write(
            &path,
            format!("{ORDER_MODEL}{helper}\n\ninvariant p {{ {property} }}\n\n{SYMMETRIC}"),
        )
        .unwrap();
        let rejected = run(&path, "native");
        assert_eq!(rejected.code, Some(2), "{helper}: {}", rejected.stderr);
        let text = format!(
            "{}{}",
            rejected.stderr,
            rejected
                .report
                .as_ref()
                .map(Value::to_string)
                .unwrap_or_default()
        );
        assert!(
            text.contains("symmetric ps:") && text.contains("reads the order"),
            "{helper}: {text}"
        );
    }
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn the_temporal_order_read_of_the_lean_job_is_rejected() {
    let rejected = run(&fixture("symmetry/order-max-temporal.tal"), "native");
    assert_eq!(rejected.code, Some(2), "{}", rejected.stderr);
    let text = format!(
        "{}{}",
        rejected.stderr,
        rejected
            .report
            .as_ref()
            .map(Value::to_string)
            .unwrap_or_default()
    );
    assert!(text.contains("set.max reads the order"), "{text}");
}

#[test]
fn order_of_other_values_is_allowed_under_symmetric() {
    let directory =
        std::env::temp_dir().join(format!("talia-meaning-other-{}", std::process::id()));
    fs::create_dir_all(&directory).unwrap();
    let path = directory.join("model.tal");
    fs::write(
        &path,
        format!("{ORDER_MODEL}invariant p {{ set.max({{1, 2}}) == 2 }}\n\n{SYMMETRIC}"),
    )
    .unwrap();
    assert_eq!(run(&path, "native").jobs()["p"], "Holds");
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn a_property_that_reads_hidden_state_gets_a_warning() {
    let run = run(&fixture("meaning/view_hidden.tal"), "native");
    let warnings = run.warnings("view_hides_state");
    assert_eq!(warnings.len(), 2, "{warnings:?}");
    assert!(warnings[0].contains("sees_y reads y, which view shown hides"));
    assert!(warnings[1].contains("sees_y_later reads y, which view shown hides"));
}

#[test]
fn a_guard_or_a_kept_write_that_reads_hidden_state_gets_a_warning() {
    let run = run(&fixture("meaning/view_hidden_step.tal"), "native");
    let warnings = run.warnings("view_hides_state");
    assert_eq!(warnings.len(), 4, "{warnings:?}");
    let has = |text: &str| warnings.iter().any(|warning| warning.contains(text));
    assert!(has("a guard of guarded reads y"), "{warnings:?}");
    assert!(has("a guard of through_let reads y"), "{warnings:?}");
    assert!(has("a guard of through_choose reads y"), "{warnings:?}");
    assert!(has("a write to x in copies reads y"), "{warnings:?}");
    assert!(!has("hidden_only"), "{warnings:?}");
    assert!(!has("not_in_step"), "{warnings:?}");
}

#[test]
fn the_model_with_many_hidden_values_gets_a_warning() {
    let run = run(&fixture("meaning/view_multi.tal"), "native");
    let warnings = run.warnings("view_hides_state");
    assert_eq!(warnings.len(), 1, "{warnings:?}");
    assert!(
        warnings[0].contains("a guard of c reads y, which view v hides"),
        "{warnings:?}"
    );
}

fn type_argument_ranges(engine: &str) {
    for model in [
        "meaning/range_option.tal",
        "meaning/range_generic.tal",
        "meaning/range_option_nested.tal",
        "meaning/range_generic_field.tal",
    ] {
        assert_range_error(model, engine);
    }
    assert_no_error("meaning/range_option_holds.tal", engine);
}

fn function_argument_range(engine: &str) {
    let run = run(&fixture("meaning/range_function.tal"), engine);
    assert!(
        run.jobs().values().all(|actual| actual == "ToolError"),
        "{engine}: {:?}",
        run.jobs()
    );
}

fn mapped_ranges(engine: &str) {
    assert_range_error("meaning/mapped_range/model.tal", engine);
    assert_range_error("meaning/mapped_range_map/model.tal", engine);
    assert_range_error("meaning/mapped_range_key/model.tal", engine);
    let run = run(&fixture("meaning/mapped_range_key/model.tal"), engine);
    let place = if engine == "tlc" {
        "mapped_range_key/model.tal::abstract]:5:15:"
    } else {
        "mapped_range_key/model.tal:9:7:"
    };
    let text = run.report.as_ref().unwrap().to_string();
    assert!(
        text.contains(&format!("{place} m is outside its declared range")),
        "{engine}: {text}"
    );
    assert_no_error("meaning/mapped_range_holds/model.tal", engine);
    assert_no_error("meaning/mapped_range_map_holds/model.tal", engine);
}

fn generic_instances(engine: &str) {
    let run = run(&fixture("meaning/generic_instances.tal"), engine);
    let jobs = run.jobs();
    assert_eq!(run.code, Some(0), "{engine}: {jobs:?}");
    for property in ["numbers", "flags", "sets"] {
        assert!(
            matches!(jobs[property].as_str(), "Holds" | "BoundedHolds"),
            "{engine}: {jobs:?}"
        );
    }
}

#[test]
fn a_range_in_a_type_argument_is_checked() {
    type_argument_ranges("native");
}

#[test]
fn a_range_in_a_type_argument_of_a_function_parameter_is_checked() {
    function_argument_range("native");
}

#[test]
fn a_mapped_state_outside_the_abstract_range_is_an_error() {
    mapped_ranges("native");
}

#[test]
fn each_instance_of_a_generic_function_has_its_own_types() {
    generic_instances("native");
}

mod tool_tlc {
    use super::*;

    fn engines(test: &str) -> Vec<&'static str> {
        let mut engines = Vec::new();
        if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            engines.push("tlc");
        }
        if !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
            engines.push("symbolic");
        }
        engines
    }

    #[test]
    fn a_range_in_a_type_argument_is_checked() {
        engines("type argument")
            .into_iter()
            .for_each(type_argument_ranges);
    }

    #[test]
    fn a_range_in_a_type_argument_of_a_function_parameter_is_checked() {
        if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), "function") {
            function_argument_range("tlc");
        }
    }

    #[test]
    fn a_mapped_state_outside_the_abstract_range_is_an_error() {
        engines("mapped").into_iter().for_each(mapped_ranges);
    }

    #[test]
    fn each_instance_of_a_generic_function_has_its_own_types() {
        engines("generic").into_iter().for_each(generic_instances);
    }
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_range_failure_is_a_located_error() {
        if support::skip_without(
            "Apalache",
            std::env::var_os("TALIA_APALACHE").is_some(),
            "a_range_failure_is_a_located_error",
        ) {
            return;
        }
        for model in [
            "meaning/mapped_range/model.tal",
            "meaning/mapped_range_map/model.tal",
            "meaning/mapped_range_key/model.tal",
            "meaning/range_option_nested.tal",
            "meaning/range_generic.tal",
        ] {
            assert_range_error(model, "apalache");
        }
        let result = run(&fixture("meaning/mapped_range_holds/model.tal"), "apalache");
        assert_eq!(result.code, Some(0), "{:?}", result.jobs());
    }
}
