use super::*;

#[test]
fn unprefixed_library_calls_match_prefixed_calls_on_z3_when_available() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "unprefixed_library_calls_match_prefixed_calls_on_z3_when_available",
    ) {
        return;
    }
    let declarations = parse_file("tests/fixtures/contracts/unprefixed_library.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn list_comprehensions_run_symbolically_when_z3_is_available() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "list_comprehensions_run_symbolically_when_z3_is_available",
    ) {
        return;
    }
    let declarations = parse_file("tests/fixtures/contracts/list_comprehensions.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn core_list_functions_run_symbolically_when_z3_is_available() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "core_list_functions_run_symbolically_when_z3_is_available",
    ) {
        return;
    }
    let declarations = parse_file("tests/fixtures/contracts/list_functions.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn ordered_collection_functions_run_symbolically_when_z3_is_available() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "ordered_collection_functions_run_symbolically_when_z3_is_available",
    ) {
        return;
    }
    for path in [
        "tests/fixtures/contracts/ordered_collections.tal",
        "tests/fixtures/contracts/ordered_composites.tal",
        "tests/fixtures/contracts/ordered_nested.tal",
        "tests/fixtures/contracts/ordered_tuples.tal",
    ] {
        let declarations = parse_file(path);
        let checked = check::check(declarations).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = symbolic::check(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            1,
            Duration::from_secs(30),
            symbolic::DEFAULT_MEMORY_LIMIT_MB,
            None,
        );
        assert!(
            report
                .jobs
                .iter()
                .all(|job| job.actual == trace::Actual::BoundedHolds),
            "{path}: {report:#?}"
        );
    }
}

#[test]
fn set_to_list_uses_its_model_derived_symbolic_capacity() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "set_to_list_uses_its_model_derived_symbolic_capacity",
    ) {
        return;
    }
    let source = "state ready: Bool\ninit { ready = True }\nstep { next {} }\ninvariant too_many { list.length(set.to_list({1, 2, 3, 4, 5})) == 5 }\nspec main {}\n";
    let checked = check::check(parser::parse("set-to-list-bound.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn bounded_lists_run_symbolically_when_z3_is_available() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "bounded_lists_run_symbolically_when_z3_is_available",
    ) {
        return;
    }
    let declarations = parse_file("tests/fixtures/contracts/bounded_lists.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn bounded_lists_use_their_model_derived_symbolic_capacity() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "bounded_lists_use_their_model_derived_symbolic_capacity",
    ) {
        return;
    }
    let source = "state ready: Bool\ninit { ready = True }\nstep { next {} }\ninvariant five_fit { [1, 1, 1, 1, 1] in list.bounded({1}, 5) }\ninvariant only_empty { list.bounded({1}, 5) == {[]} }\nspec main {}\n";
    let checked = check::check(parser::parse("bounded-list-bound.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    let outcome = |report: &trace::Report, property: &str| {
        report
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap_or_else(|| panic!("no {property} in {report:#?}"))
            .actual
            .clone()
    };
    assert_eq!(outcome(&native, "five_fit"), trace::Actual::Holds);
    assert_eq!(
        outcome(&native, "only_empty"),
        trace::Actual::Counterexample
    );
    assert_eq!(
        outcome(&report, "five_fit"),
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
    assert_eq!(
        outcome(&report, "only_empty"),
        trace::Actual::Counterexample,
        "{report:#?}"
    );
}
