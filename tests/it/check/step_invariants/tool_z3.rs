use super::*;

#[test]
fn bounded_z3_agrees_with_native_when_available() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "bounded_z3_agrees_with_native_when_available",
    ) {
        return;
    }
    let declarations = support::parse_file("tests/fixtures/contracts/step_invariants.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let z3 = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        4,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    for property in [
        "beans_decrease",
        "parity_kept",
        "decision_final",
        "barrier_order",
        "no_new_source",
        "total_kept",
    ] {
        let native = native
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        let z3 = z3.jobs.iter().find(|job| job.property == property).unwrap();
        let agrees = z3.actual == native.actual
            || (z3.actual == Actual::BoundedHolds && native.actual == Actual::Holds);
        assert!(agrees, "{property}: native={native:#?}\nz3={z3:#?}");
    }
}

#[test]
fn z3_reads_a_division_of_a_step_invariant_only_on_a_step_that_changes_a_state() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "z3_reads_a_division_of_a_step_invariant_only_on_a_step_that_changes_a_state",
    ) {
        return;
    }
    for changing in [false, true] {
        let checked = checked(&division_step(changing));
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = symbolic::check(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            4,
            Duration::from_secs(30),
            symbolic::DEFAULT_MEMORY_LIMIT_MB,
            None,
        );
        assert_division_step("z3", changing, &report);
    }
}
