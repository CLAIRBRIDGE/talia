use super::*;
use trace::Actual::{BoundedHolds, Counterexample, ToolError};

const COLOR: &str = "type Color {\n  Red\n  Blue\n}\n";
const BODY: &str = "state observed: Int\n\
    init { observed = 0 }\n\
    action copy(value: Int) { next { observed' = value } }\n\
    step { copy(2) }\n\
    invariant still_zero { observed == 0 }\n";

fn assert_range_error(job: &trace::JobReport, origin: &str, name: &str) {
    assert_eq!(job.actual, ToolError, "{job:#?}");
    assert_eq!(
        job.error.as_deref(),
        Some(
            format!("Talia symbolic-test.tal:{origin}: {name} is outside its declared range")
                .as_str()
        ),
    );
}

fn assert_replayed(report: &trace::Report, scenario: &str, property: &str, steps: usize) {
    let job = |name| {
        report
            .jobs
            .iter()
            .find(|job| job.scenario == scenario && job.property == name)
            .unwrap_or_else(|| panic!("missing {scenario} / {name}: {report:#?}"))
    };
    assert_eq!(job("<structural>").actual, BoundedHolds);
    let failure = job(property);
    assert_eq!(failure.actual, Counterexample, "{failure:#?}");
    let replay = failure.replay.as_ref().expect("a replayed counterexample");
    assert!(replay.checked);
    assert_eq!(replay.steps, steps);
}

#[test]
fn closed_parameter_ranges_keep_their_diagnostics() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "closed_parameter_ranges_keep_their_diagnostics",
    ) {
        return;
    }
    let report = check_source(
        include_str!("../../../../fixtures/symbolic/closed-parameter-ranges.tal"),
        1,
    );
    assert_eq!(report.jobs.len(), 18, "{report:#?}");
    assert_replayed(&report, "valid", "still_zero", 1);
    for (scenario, origin, name) in [
        ("bad_int", "7:15", "number"),
        ("bad_set", "9:20", "numbers"),
        ("bad_sets", "10:23", "groups"),
        ("bad_map_key", "11:20", "mapping"),
        ("bad_map_value", "11:20", "mapping"),
        ("bad_record", "5:26", "slot"),
        ("bad_list", "13:22", "sequence"),
        ("two_faults", "7:15", "number"),
    ] {
        for job in report.jobs.iter().filter(|job| job.scenario == scenario) {
            assert_range_error(job, origin, name);
        }
    }
}

#[test]
fn closed_constant_ranges_keep_their_diagnostics() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "closed_constant_ranges_keep_their_diagnostics",
    ) {
        return;
    }
    for (name, raw, ty, good, bad, column) in [
        ("number", "Int", "0..2", "2", "3", 15),
        ("color", "Color", "Color", "Blue", "", 0),
        ("numbers", "Set(Int)", "Set(0..2)", "{0, 2}", "{3}", 20),
        (
            "groups",
            "Set(Set(Int))",
            "Set(Set(0..2))",
            "{{0}, {2}}",
            "{{0}, {3}}",
            23,
        ),
        (
            "mapping",
            "Map(Int, Int)",
            "Map(0..2, 0..2)",
            "{0: 2}",
            "{3: 0}",
            20,
        ),
        (
            "slot",
            "Option(Int)",
            "Option(0..2)",
            "Some(value: 2)",
            "Some(value: 3)",
            20,
        ),
        ("sequence", "List(Int)", "List(0..2)", "[0, 2]", "[3]", 22),
    ] {
        let mut source = format!(
            "{COLOR}param source: {raw}\nconst {name}: {ty} = source\n{BODY}\
             scenario valid {{ source = {good} }}\n"
        );
        if !bad.is_empty() {
            source.push_str(&format!("scenario invalid {{ source = {bad} }}\n"));
        }
        source.push_str("spec main {}\n");
        let report = check_source(&source, 1);
        assert_replayed(&report, "valid", "still_zero", 1);
        if !bad.is_empty() {
            assert_eq!(report.jobs.len(), 4, "{report:#?}");
            for job in report.jobs.iter().filter(|job| job.scenario == "invalid") {
                assert_range_error(job, &format!("6:{column}"), name);
            }
        }
    }
}

#[test]
fn reference_to_scenario_parameter_needs_a_value_and_the_declared_enum_type() {
    for (prefix, diagnostic) in [
        (
            "param source: Int\nconst limit: 0..2 = source\nscenario invalid {}\n",
            "symbolic-test.tal:3:1: missing required parameter source",
        ),
        (
            "type Color {\n  Red\n  Blue\n}\nparam source: Color\nscenario invalid { source = 3 }\n",
            "symbolic-test.tal:6:29: incompatible types: Color and Int",
        ),
        (
            "type Color {\n  Red\n  Blue\n}\nconst source: Color = 3\n",
            "symbolic-test.tal:5:15: incompatible types: Color and Int",
        ),
    ] {
        let source = format!("{prefix}{BODY}spec main {{}}\n");
        let parsed = parser::parse("symbolic-test.tal", &source).unwrap();
        assert_eq!(
            check::check(parsed)
                .err()
                .expect("invalid model")
                .to_string(),
            diagnostic
        );
    }
}

#[test]
fn refinement_predicate_shapes_keep_replay() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "refinement_predicate_shapes_keep_replay",
    ) {
        return;
    }
    let report = check_source(
        include_str!("../../../../fixtures/symbolic/refinement-predicate-shapes.tal"),
        1,
    );
    assert_replayed(&report, "example", "fail", 0);
}

#[test]
fn closed_constant_range_keeps_symbolic_check_when_evaluation_fails() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "closed_constant_range_keeps_symbolic_check_when_evaluation_fails",
    ) {
        return;
    }
    let source = "param source: Set(Int)\n\
        const limit: Set(0..2) = {i in source | i > 0}\n\
        scenario invalid { source = {3} }\n\
        state x: Int\n\
        init { x = 0 }\n\
        step { next {} }\n\
        spec main {}\n";
    let report = check_source(source, 1);
    assert_eq!(report.jobs.len(), 1, "{report:#?}");
    assert_range_error(&report.jobs[0], "2:18", "limit");
}
