use super::*;

#[test]
fn fold_fixture_typechecks_with_apalache_operators_and_lambdas() {
    let binary = apalache();
    if support::skip_without(
        "Apalache",
        binary.is_some(),
        "fold_fixture_typechecks_with_apalache_operators_and_lambdas",
    ) {
        return;
    }
    let binary = binary.unwrap();
    let _guard = lock_apalache();
    let (checked, mut compilation) =
        compile_module_fixture_apalache("tests/fixtures/folds/engine-agreement.tal");
    assert!(compilation.artifacts.source.contains("EXTENDS Integers"));
    assert!(compilation.artifacts.source.contains("Sequences"));
    assert!(compilation.artifacts.source.contains("Apalache"));
    assert!(compilation.artifacts.source.contains("TLC"));
    assert!(compilation.artifacts.source.contains("ApaFoldSet"));
    assert!(compilation.artifacts.source.contains("ApaFoldSeqLeft"));
    assert!(compilation.artifacts.source.contains("TaliaFoldOp_"));
    assert!(compilation.artifacts.source.contains("LET\n  \\* @type:"));
    assert!(!compilation.artifacts.source.contains("ApaFoldSet(LAMBDA"));
    assert!(
        !compilation
            .artifacts
            .source
            .contains("ApaFoldSeqLeft(LAMBDA")
    );
    assert!(
        !compilation
            .artifacts
            .source
            .contains("RECURSIVE talia__functions__fold")
    );
    typechecks(&binary, "fold engine agreement", &compilation);
    compilation
        .artifacts
        .jobs
        .retain(|job| job.property == "fold_results");
    let report = trace::check_apalache(
        &compilation.artifacts,
        &checked,
        1,
        Duration::from_secs(120),
    )
    .unwrap();
    assert_eq!(
        report.jobs[0].actual,
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
}

#[test]
fn live_jugs_bounded_safety_and_reachability() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_jugs_bounded_safety_and_reachability",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let (checked, compilation) = compile_files_apalache(&[
        "examples/public/drafts/jugs.tal",
        "examples/public/drafts/jugs-execution.tal",
    ]);
    let report = trace::check_apalache(
        &compilation.artifacts,
        &checked,
        10,
        Duration::from_secs(60),
    )
    .unwrap();
    let capacity = report
        .jobs
        .iter()
        .find(|job| job.property == "within_capacity")
        .unwrap();
    assert_eq!(capacity.actual, trace::Actual::BoundedHolds);
    assert_eq!(capacity.bound, Some(10));
    assert!(!capacity.matched);
    let reach = report
        .jobs
        .iter()
        .find(|job| job.property == "four_gallons")
        .unwrap();
    assert_eq!(reach.actual, trace::Actual::Witness);
    assert!(reach.matched);
    assert!(
        reach
            .trace
            .as_ref()
            .is_some_and(|trace| trace.steps.len() > 1)
    );
    assert!(
        reach
            .trace
            .as_ref()
            .unwrap()
            .steps
            .iter()
            .all(|step| !step.action.name.is_empty())
    );
    assert!(report.matched());
}

#[test]
fn live_seeded_invariant_violation_has_a_decoded_trace() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_seeded_invariant_violation_has_a_decoded_trace",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let (checked, compilation) = compile_files_apalache(&["tests/fixtures/apalache_seeded.tal"]);
    let report =
        trace::check_apalache(&compilation.artifacts, &checked, 3, Duration::from_secs(60))
            .unwrap();
    let violation = report
        .jobs
        .iter()
        .find(|job| job.property == "below_two")
        .unwrap();
    assert_eq!(violation.actual, trace::Actual::Counterexample);
    let trace = violation
        .trace
        .as_ref()
        .expect("decoded Apalache ITF trace");
    assert_eq!(trace.steps[0].changes[0].path, "count");
    assert_eq!(trace.steps.last().unwrap().action.name, "increment");
}

#[test]
fn live_simple_safety() {
    if support::skip_without("Apalache", apalache().is_some(), "live_simple_safety") {
        return;
    }
    let _guard = lock_apalache();
    let (checked, mut compilation) = compile_files_apalache(&[
        "examples/public/drafts/simple.tal",
        "examples/public/drafts/simple-execution.tal",
    ]);
    compilation.artifacts.jobs.retain(|job| {
        job.scenario == "two_workers" && matches!(job.kind.as_str(), "structural" | "invariant")
    });
    let report = trace::check_apalache(
        &compilation.artifacts,
        &checked,
        10,
        Duration::from_secs(120),
    )
    .unwrap();
    assert_eq!(report.jobs.len(), 3);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{:#?}",
        report.jobs
    );
    assert!(report.matched());
}

#[test]
fn live_snowcat_accepts_public_tutorial_and_valid_corpus() {
    let binary = apalache();
    if support::skip_without(
        "Apalache",
        binary.is_some(),
        "live_snowcat_accepts_public_tutorial_and_valid_corpus",
    ) {
        return;
    }
    let binary = binary.unwrap();
    let _guard = lock_apalache();
    for (name, files) in [
        (
            "Jugs",
            vec![
                "examples/public/drafts/jugs.tal",
                "examples/public/drafts/jugs-execution.tal",
            ],
        ),
        (
            "Simple",
            vec![
                "examples/public/drafts/simple.tal",
                "examples/public/drafts/simple-execution.tal",
            ],
        ),
        (
            "handshake",
            vec![
                "examples/public/drafts/handshake.tal",
                "examples/public/drafts/handshake-execution.tal",
            ],
        ),
    ] {
        let (_, compilation) = compile_files_apalache(&files);
        typechecks(&binary, name, &compilation);
    }

    let tutorial = include_str!("../../../../docs/learn/tutorial.md");
    let mut blocks = Vec::new();
    let mut current = None;
    for line in tutorial.lines() {
        if line == "```talia" || line.starts_with("```talia ") {
            current = Some(String::new());
        } else if line == "```" {
            if let Some(block) = current.take() {
                blocks.push(block);
                if blocks.len() == 2 {
                    break;
                }
            }
        } else if let Some(block) = &mut current {
            block.push_str(line);
            block.push('\n');
        }
    }
    let (_, tutorial) =
        compile_texts_apalache(&[("orders.tal", &blocks[0]), ("orders-run.tal", &blocks[1])]);
    typechecks(&binary, "tutorial", &tutorial);

    let mut fixtures = fs::read_dir("tests/compiler/fixtures/valid")
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().and_then(|extension| extension.to_str()) == Some("tal"))
        .collect::<Vec<_>>();
    fixtures.sort();
    for path in fixtures {
        let path = path.to_string_lossy().into_owned();
        let (checked, compilation) = compile_files(&[&path]);
        if compilation
            .source
            .function_contracts
            .values()
            .any(|contract| contract.recursive)
            || uses_pick(&compilation.source)
        {
            continue;
        }
        let compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
        typechecks(&binary, &path, &compilation);
    }
}

#[test]
fn recursion_over_sets_lists_and_a_measure_matches_native() {
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "recursion_over_sets_lists_and_a_measure_matches_native",
    ) {
        return;
    }
    let path = "tests/fixtures/contracts/recursion_symbolic.tal";
    let (checked, ordinary) = compile_files(&[path]);
    let native = explore::check(&ordinary.source, &checked, &ordinary.artifacts.jobs);
    let (_, compilation) = compile_files_apalache(&[path]);
    let apalache = trace::check_apalache(
        &compilation.artifacts,
        &checked,
        1,
        Duration::from_secs(120),
    )
    .unwrap();
    assert!(
        native
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::Holds)
    );
    assert!(
        apalache.jobs.iter().all(|job| matches!(
            job.actual,
            trace::Actual::BoundedHolds | trace::Actual::Holds
        )),
        "{apalache:#?}"
    );
}

#[test]
fn apalache_recurses_through_a_six_item_literal() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "apalache_recurses_through_a_six_item_literal",
    ) {
        return;
    }
    let _guard = lock_apalache();
    check_recursive_list_fixture("tests/fixtures/contracts/recursion_list_six.tal", 1);
}

#[test]
fn apalache_recursion_tracks_a_queue_growing_for_six_steps() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "apalache_recursion_tracks_a_queue_growing_for_six_steps",
    ) {
        return;
    }
    let _guard = lock_apalache();
    check_recursive_list_fixture("tests/fixtures/contracts/recursion_growing_queue.tal", 6);
}

#[test]
fn live_unprefixed_library_calls_match_prefixed_calls() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_unprefixed_library_calls_match_prefixed_calls",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let report = check_contract("unprefixed_library");
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn live_apalache_typechecks_a_generic_operator() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_apalache_typechecks_a_generic_operator",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let (checked, compilation) =
        compile_files_apalache(&["tests/compiler/fixtures/valid/generic-apalache.tal"]);
    let report = trace::check_apalache(
        &compilation.artifacts,
        &checked,
        1,
        Duration::from_secs(120),
    )
    .unwrap();
    assert_eq!(
        outcome(&report, "values"),
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
}

#[test]
fn live_apalache_typechecks_parameterized_messages() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_apalache_typechecks_parameterized_messages",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let (checked, compilation) =
        compile_files_apalache(&["tests/fixtures/contracts/parameterized_options.tal"]);
    let report = trace::check_apalache(
        &compilation.artifacts,
        &checked,
        1,
        Duration::from_secs(120),
    )
    .unwrap();
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn live_apalache_typechecks_higher_order_operator_arguments() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_apalache_typechecks_higher_order_operator_arguments",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let (checked, compilation) =
        compile_files_apalache(&["tests/compiler/fixtures/valid/higher-order-apalache.tal"]);
    let report = trace::check_apalache(
        &compilation.artifacts,
        &checked,
        1,
        Duration::from_secs(120),
    )
    .unwrap();
    assert_eq!(
        outcome(&report, "results"),
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
}

#[test]
fn live_apalache_checks_list_comprehensions() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_apalache_checks_list_comprehensions",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let report = check_contract("list_comprehensions");
    for property in [
        "filter_order_and_duplicates",
        "image_order_and_duplicates",
        "filtered_image_order",
        "long_forms_match",
        "binder_lists_are_ordered",
        "readers_writers_filter",
    ] {
        assert_eq!(
            outcome(&report, property),
            trace::Actual::BoundedHolds,
            "{property}: {report:#?}"
        );
    }
}

#[test]
fn live_apalache_checks_core_list_functions() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_apalache_checks_core_list_functions",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let report = check_contract("list_functions");
    for property in [
        "prefixes_work",
        "removal_works",
        "common_prefix_works",
        "set_and_index_work",
        "rotations_work",
        "lexical_order_works",
        "permutations_work",
    ] {
        assert_eq!(
            outcome(&report, property),
            trace::Actual::BoundedHolds,
            "{property}: {report:#?}"
        );
    }
}

#[test]
fn live_apalache_checks_ordered_collection_functions() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_apalache_checks_ordered_collection_functions",
    ) {
        return;
    }
    let _guard = lock_apalache();
    for (fixture, properties) in [
        (
            "ordered_collections",
            vec![
                "numbers_use_value_order",
                "bools_use_false_first",
                "enums_use_declaration_order",
            ],
        ),
        (
            "ordered_composites",
            vec!["records_use_field_declaration_order"],
        ),
        ("ordered_nested", vec!["nested_records_are_lexicographic"]),
        ("ordered_tuples", vec!["nested_tuples_are_lexicographic"]),
    ] {
        let report = check_contract(fixture);
        for property in properties {
            assert_eq!(
                outcome(&report, property),
                trace::Actual::BoundedHolds,
                "{fixture} {property}: {report:#?}"
            );
        }
    }
}

#[test]
fn live_apalache_checks_bounded_lists() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_apalache_checks_bounded_lists",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let report = check_contract("bounded_lists");
    for property in ["values_are_exact", "binder_domains_work"] {
        assert_eq!(
            outcome(&report, property),
            trace::Actual::BoundedHolds,
            "{property}: {report:#?}"
        );
    }
}

#[test]
fn live_apalache_value_quantifiers_match_the_contract() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_apalache_value_quantifiers_match_the_contract",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let report = check_contract("quantifier_values");
    for property in ["literal_values", "state_values", "computed_values"] {
        assert_eq!(
            outcome(&report, property),
            trace::Actual::BoundedHolds,
            "{report:#?}"
        );
    }
    assert_eq!(
        outcome(&report, "not_all_values"),
        trace::Actual::Witness,
        "{report:#?}"
    );
}

#[test]
fn mixed_messages_use_variants_and_typecheck_when_apalache_is_available() {
    let (checked, compilation) =
        compile_files_apalache(&["tests/fixtures/contracts/paxos_messages.tal"]);
    let source = &compilation.artifacts.source;
    assert!(source.contains("Variants"), "{source}");
    assert!(source.contains("Variant(\"Prepare\""), "{source}");
    assert!(source.contains("VariantGetUnsafe(\"Promise\""), "{source}");
    let binary = apalache();
    if support::skip_without(
        "Apalache",
        binary.is_some(),
        "mixed_messages_use_variants_and_typecheck_when_apalache_is_available",
    ) {
        return;
    }
    let binary = binary.unwrap();
    let _guard = lock_apalache();
    typechecks(&binary, "mixed messages", &compilation);
    let report = trace::check_apalache(
        &compilation.artifacts,
        &checked,
        3,
        Duration::from_secs(120),
    )
    .unwrap();
    assert_eq!(
        outcome(&report, "ballots_are_nonnegative"),
        trace::Actual::BoundedHolds
    );
    assert_eq!(outcome(&report, "saw_promise"), trace::Actual::Witness);
    assert!(report.jobs.iter().any(|job| {
        job.trace.as_ref().is_some_and(|trace| {
            trace.steps.iter().any(|step| {
                step.changes.iter().any(|change| {
                    matches!(&change.after, trace::Value::Set(values) if values.iter().any(|value| matches!(value, trace::Value::Record(name, _) if name == "Prepare")))
                })
            })
        })
    }));
}

#[test]
fn live_declared_ranges_are_located_errors() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_declared_ranges_are_located_errors",
    ) {
        return;
    }
    let _guard = lock_apalache();
    for (fixture, place) in [
        ("range_violation", "3:14"),
        ("range_init_violation", "1:14"),
        ("range_map_violation", "3:23"),
    ] {
        let report = check_contract(fixture);
        let job = &report.jobs[0];
        assert_eq!(job.actual, trace::Actual::ToolError, "{fixture}");
        let place = format!("{fixture}.tal:{place}: ");
        assert!(
            job.error
                .as_deref()
                .is_some_and(|error| error.contains(&place)
                    && error.contains("is outside its declared range")),
            "{fixture}: {report:#?}"
        );
    }
    let report = check_contract("range_holds");
    assert_eq!(
        outcome(&report, "<structural>"),
        trace::Actual::BoundedHolds
    );
    assert_eq!(outcome(&report, "at_limit"), trace::Actual::Witness);
    let report = check_contract("range_parameter_violation");
    assert_eq!(outcome(&report, "<structural>"), trace::Actual::ToolError);
}

#[test]
fn live_choice_domains_and_partial_operations() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_choice_domains_and_partial_operations",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let report = check_contract("dependent_empty_choice");
    assert_eq!(
        outcome(&report, "<structural>"),
        trace::Actual::BoundedHolds
    );
    assert_eq!(outcome(&report, "took_one"), trace::Actual::Witness);
    assert_eq!(
        outcome(&report, "took_two"),
        trace::Actual::BoundedUnreachable
    );
    let report = check_contract("init_dependent_empty_choice");
    assert_eq!(outcome(&report, "pair"), trace::Actual::BoundedHolds);
    let report = check_contract("empty_choice");
    assert_eq!(outcome(&report, "<structural>"), trace::Actual::ToolError);
    assert!(
        report.jobs[0].error.as_deref().is_some_and(|error| {
            error.contains("empty_choice.tal:5:21: choose has no candidates (empty choice)")
        }),
        "{report:#?}"
    );
    for fixture in [
        "init_empty_choice",
        "init_nested_empty_choice",
        "modulo_zero",
    ] {
        let report = check_contract(fixture);
        assert_eq!(
            outcome(&report, "<structural>"),
            trace::Actual::ToolError,
            "{fixture}"
        );
    }
    for fixture in [
        "absent_lookup",
        "absent_lookup_step",
        "modulo_zero_step",
        "empty_choice_alternative",
    ] {
        let report = check_contract(fixture);
        assert_eq!(
            outcome(&report, "<structural>"),
            trace::Actual::ToolError,
            "{fixture}"
        );
        assert!(
            report.jobs[0]
                .error
                .as_deref()
                .is_some_and(|error| error.contains(&format!("{fixture}.tal:"))),
            "{fixture}: {report:#?}"
        );
    }
}

#[test]
fn live_step_errors_are_errors_not_deadlocks() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_step_errors_are_errors_not_deadlocks",
    ) {
        return;
    }
    let _guard = lock_apalache();
    for (fixture, error) in [
        ("guard_absent_lookup", "5:11: map lookup key is absent"),
        (
            "guard_division_zero",
            "5:11: division requires a positive divisor",
        ),
        ("guard_requires", "11:11: call to 'half' violates requires"),
        (
            "empty_choice_allow_deadlock",
            "4:21: choose has no candidates (empty choice)",
        ),
        (
            "empty_choice_constraint",
            "5:21: choose has no candidates (empty choice)",
        ),
        (
            "guard_list_first",
            "5:11: list.first requires a non-empty list",
        ),
    ] {
        let report = check_contract(fixture);
        let job = &report.jobs[0];
        assert_eq!(
            job.actual,
            trace::Actual::ToolError,
            "{fixture}: {report:#?}"
        );
        assert!(
            job.error
                .as_deref()
                .is_some_and(|text| text.contains(&format!("{fixture}.tal:{error}"))),
            "{fixture}: {report:#?}"
        );
    }
    let report = check_contract("deadlock");
    for job in &report.jobs {
        assert_eq!(job.actual, trace::Actual::Deadlock, "{report:#?}");
        assert!(job.matched, "{report:#?}");
    }
    let report = check_contract("allow_deadlock");
    for job in &report.jobs {
        assert_eq!(job.actual, trace::Actual::BoundedHolds, "{report:#?}");
        assert!(job.error.is_none(), "{report:#?}");
    }
}

#[test]
fn live_apalache_checks_dependent_map_domains() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "live_apalache_checks_dependent_map_domains",
    ) {
        return;
    }
    let _guard = lock_apalache();
    let report = check_contract("dependent_map_domains");
    for property in [
        "<structural>",
        "constant_map",
        "state_in_a_domain",
        "pattern_then_dependent",
        "grouped_then_dependent",
        "empty_dependent_domain",
        "state_map",
    ] {
        assert_eq!(
            outcome(&report, property),
            trace::Actual::BoundedHolds,
            "{property}: {report:#?}"
        );
    }
    assert_eq!(
        outcome(&report, "filled"),
        trace::Actual::Witness,
        "{report:#?}"
    );
}
