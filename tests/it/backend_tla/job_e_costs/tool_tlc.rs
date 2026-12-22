use super::*;

#[test]
fn cost_lazy_sharing_keeps_unused_errors_inactive() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "cost_lazy_sharing_keeps_unused_errors_inactive",
    ) {
        return;
    }
    let source = r#"
param zero: Int
fn guarded(flag: Bool) -> Int {
  let bad = map.from_keys(0..1, fn(key) { 1 // zero })
  if flag { bad[0] + bad[1] } else { 7 }
}
state x: Int
init { x = guarded(False) }
step { next {} }
invariant safe { x == 7 }
scenario empty { zero = 0 }
spec main { allow Deadlock }
"#;
    let checked = check::check(parser::parse("lazy-sharing.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    assert!(compilation.artifacts.source.contains("LET"));
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let tlc = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(30),
        false,
    )
    .unwrap();
    for report in [&native, &tlc] {
        for job in &report.jobs {
            assert_eq!(job.actual, trace::Actual::Holds, "{job:#?}");
            assert_eq!(job.states, Some(1));
        }
    }
}

#[test]
fn cost_map_override_preserves_the_source_error_first() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "cost_map_override_preserves_the_source_error_first",
    ) {
        return;
    }
    let source = r#"
param zero: Int
state x: Int
init { x = 0 }
step { next {} }
invariant safe { map.size(map.insert(map.from_keys(0..0, fn(k) { 1 // zero }), 1, 2 % zero)) == 2 }
scenario sample { zero = 0 }
spec main { allow Deadlock }
"#;
    let checked = check::check(parser::parse("first-map-error.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let reports = [
        explore::check(&compilation.source, &checked, &compilation.artifacts.jobs),
        trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(30),
            false,
        )
        .unwrap(),
    ];
    for report in reports {
        let job = report.jobs.iter().find(|j| j.property == "safe").unwrap();
        assert_eq!(job.actual, trace::Actual::ToolError);
        assert!(
            job.error
                .as_ref()
                .unwrap()
                .contains("division requires a positive divisor"),
            "{job:#?}"
        );
    }
}

#[test]
fn cost_sharing_preserves_tlc_step_property_shape() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "cost_sharing_preserves_tlc_step_property_shape",
    ) {
        return;
    }
    let path = "tests/fixtures/contracts/step_invariants.tal";
    let checked =
        check::check(parser::parse(path, &std::fs::read_to_string(path).unwrap()).unwrap())
            .unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        Duration::from_secs(30),
        false,
    )
    .unwrap();
    let parity = report
        .jobs
        .iter()
        .find(|job| job.property == "parity_kept")
        .unwrap();
    assert_eq!(parity.actual, trace::Actual::Holds, "{parity:#?}");
    assert_eq!(parity.states, Some(4));
}

#[test]
fn cost_overlap_elision_preserves_key_error_order() {
    if support::skip_without(
        "Java/TLC",
        trace::discover().is_ok(),
        "cost_overlap_elision_preserves_key_error_order",
    ) {
        return;
    }
    let source = r#"
param zero: Int
state values: Map(Int, Map(Int, Int))
init { values = {0: {0: 0, 1: 0}} }
step { next {
 if zero < 0 {
  values'[1 // zero][0] = 1
  values'[2 // zero][1] = 2
 }
} }
scenario sample { zero = 0 }
spec main { allow Deadlock }
"#;
    for (source, message) in [
        (source.to_string(), "division requires a positive divisor"),
        (
            source
                .replace("1 // zero", "3000000000")
                .replace("2 // zero", "3000000000"),
            "number this big",
        ),
    ] {
        let checked = check::check(parser::parse("overlap-prefix.tal", &source).unwrap()).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(30),
            false,
        )
        .unwrap();
        let job = &report.jobs[0];
        assert_eq!(job.actual, trace::Actual::ToolError);
        assert!(job.error.as_ref().unwrap().contains(message), "{job:#?}");
    }
}
