use super::*;

mod constant_sites;
mod decode_by_evaluation;
mod folded_range;
mod key_slots;
mod known_set_domains;
mod map_equality;
mod map_refine_members;
mod range_refinements;
mod recursion_contracts;

#[test]
fn replay_rejects_wrong_z3_filtered_set_equality_answers() {
    use trace::Actual::*;
    for (source, property, native_answer, replay_failure) in [
        (
            include_str!("../../../fixtures/contracts/filtered_set_equality/m1.tal"),
            "differ",
            Holds,
            "the last state does not break differ",
        ),
        (
            include_str!("../../../fixtures/contracts/filtered_set_equality/m2.tal"),
            "same",
            Unreachable,
            "the last state does not reach same",
        ),
    ] {
        let (checked, compilation) = compile(source);
        let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert_eq!(actual(&native, property), native_answer, "{native:#?}");
        let symbolic = check_source(source, 2);
        let job = symbolic
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        assert!(
            !matches!(job.actual, Counterexample | Witness | Holds | BoundedHolds),
            "{job:#?}"
        );
        assert_eq!(job.actual, ToolError, "{job:#?}");
        let error = job.error.as_deref().unwrap();
        assert!(error.contains("does not replay on the model"), "{error}");
        assert!(error.contains(replay_failure), "{error}");
    }
}

#[test]
fn large_set_filter_boolean_chains_keep_their_smt_binders() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "large_set_filter_boolean_chains_keep_their_smt_binders",
    ) {
        return;
    }
    let report = check_source(
        include_str!("../../../fixtures/symbolic/large_set_filter.tal"),
        1,
    );
    assert_eq!(report.jobs.len(), 4);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn paxos_port_filters_remain_in_scope_on_z3() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "paxos_port_filters_remain_in_scope_on_z3",
    ) {
        return;
    }
    let (checked, compilation) = compile(include_str!("../../../../tests/fixtures/paxos-view.tal"));
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "inv")
        .unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        std::slice::from_ref(job),
        1,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert_eq!(report.jobs.len(), 1);
    assert_eq!(
        report.jobs[0].actual,
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
}

#[test]
fn enum_sets_scenario_set_domains_and_dynamic_choice_guards_are_supported() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "enum_sets_scenario_set_domains_and_dynamic_choice_guards_are_supported",
    ) {
        return;
    }

    let enum_set = r#"
type Process {
  P1
  P2
}
const processes = Process
state served[processes]: Bool
init { served |-> False }
action serve(process: Process) { next { served'[process] = True } }
step { choose process in processes { serve(process) } }
invariant typed { all process in processes { served[process] || !served[process] } }
temporal impossible {
  eventually {
    all process in processes { served[process] } &&
      any process in processes { !served[process] }
  }
}
spec main { fair serve }
"#;
    let mut invariants = BTreeSet::new();
    for report in [
        check_source(enum_set, 2),
        check_source(
            include_str!("../../../fixtures/contracts/parameterized_branches.tal"),
            2,
        ),
        check_source(
            include_str!("../../../fixtures/enabled/dependent-empty-choice.tal"),
            2,
        ),
        check_source(
            "const numbers = {1, 2}\nstate ready: Bool\ninit { ready = False }\nstep { next {} }\ninvariant four_subsets { set.size(set.subsets(numbers)) == 4 }\nspec main {}\n",
            1,
        ),
        check_source(
            include_str!("../../../fixtures/contracts/tuple_graph.tal"),
            2,
        ),
        check_source(
            include_str!("../../../fixtures/contracts/pick_nested.tal"),
            2,
        ),
    ] {
        assert!(
            report.jobs.iter().all(|job| {
                job.error
                    .as_deref()
                    .is_none_or(|error| !error.contains("not supported"))
            }),
            "{report:#?}"
        );
        for job in report.jobs.iter().filter(|job| job.kind == "invariant") {
            assert_eq!(job.actual, trace::Actual::BoundedHolds, "{report:#?}");
            invariants.insert(job.property.clone());
        }
    }
    let expected = [
        "typed",
        "four_subsets",
        "unavailable",
        "link_type",
        "sets",
        "lists",
        "messages_first",
        "maps",
    ];
    assert_eq!(
        invariants,
        expected
            .iter()
            .map(|name| name.to_string())
            .collect::<BTreeSet<_>>()
    );
    let wrong = check_source(
        "const numbers = {1, 2}\nstate ready: Bool\ninit { ready = False }\nstep { next {} }\ninvariant four_subsets { set.size(set.subsets(numbers)) == 5 }\nspec main {}\n",
        1,
    );
    assert_eq!(
        actual(&wrong, "four_subsets"),
        trace::Actual::Counterexample,
        "{wrong:#?}"
    );
}

#[test]
fn pick_reports_a_located_empty_set_error_on_z3() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "pick_reports_a_located_empty_set_error_on_z3",
    ) {
        return;
    }
    let report = check_source(
        include_str!("../../../fixtures/contracts/pick_empty.tal"),
        1,
    );
    assert_eq!(report.jobs[0].actual, trace::Actual::ToolError);
    let error = report.jobs[0].error.as_deref().unwrap();
    assert!(
        error.starts_with("Talia symbolic-test.tal:5:16:"),
        "{error}"
    );
    assert!(
        error.ends_with("pick has no element to choose (empty set)"),
        "{error}"
    );
}

#[test]
fn z3_recursion_matches_native_for_set_list_and_decreases_bounds() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_recursion_matches_native_for_set_list_and_decreases_bounds",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/contracts/recursion_symbolic.tal");
    let (checked, compilation) = compile(source);
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let z3 = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        native
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::Holds)
    );
    assert!(
        z3.jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds)
    );
}

#[test]
fn finite_set_filters_and_remove_agree_between_native_and_z3() {
    let source = include_str!("../../../fixtures/symbolic/generated_set_filter_remove.tal");
    let (checked, compilation) = compile(source);
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "inv41")
        .unwrap();
    let native = explore::check(&compilation.source, &checked, std::slice::from_ref(job));
    assert_eq!(native.jobs[0].actual, trace::Actual::Holds);

    if support::skip_without(
        "Z3",
        z3_available(),
        "finite_set_filters_and_remove_agree_between_native_and_z3",
    ) {
        return;
    }
    let z3 = symbolic::check(
        &compilation.source,
        &checked,
        std::slice::from_ref(job),
        3,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert_eq!(z3.jobs[0].actual, trace::Actual::BoundedHolds, "{z3:#?}");
}

#[test]
fn z3_recurses_through_a_six_item_literal_without_the_old_capacity_four_error() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_recurses_through_a_six_item_literal_without_the_old_capacity_four_error",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/contracts/recursion_list_six.tal");
    let (checked, compilation) = compile(source);
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let z3 = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert_eq!(actual(&native, "correct"), trace::Actual::Holds);
    assert_eq!(actual(&native, "wrong"), trace::Actual::Counterexample);
    assert_eq!(actual(&z3, "correct"), trace::Actual::BoundedHolds);
    assert_eq!(actual(&z3, "wrong"), trace::Actual::Counterexample);
    assert!(z3.jobs.iter().all(|job| {
        !job.error
            .as_deref()
            .is_some_and(|error| error.contains("list exceeds the symbolic bound of 4"))
    }));
}

#[test]
fn z3_recursion_tracks_a_queue_growing_for_six_steps() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_recursion_tracks_a_queue_growing_for_six_steps",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/contracts/recursion_growing_queue.tal");
    let (checked, compilation) = compile(source);
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let z3 = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        6,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert_eq!(actual(&native, "correct"), trace::Actual::Holds);
    assert_eq!(actual(&native, "wrong"), trace::Actual::Counterexample);
    assert_eq!(actual(&z3, "correct"), trace::Actual::BoundedHolds);
    assert_eq!(actual(&z3, "wrong"), trace::Actual::Counterexample);
}

#[test]
fn z3_specializes_one_generic_function_at_two_types() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_specializes_one_generic_function_at_two_types",
    ) {
        return;
    }
    let source = "fn identity(value: a) -> a { value }\nstate number: Int\nstate flag: Bool\ninit { number = identity(1)\nflag = identity(True) }\nstep { next {} }\ninvariant values { number == 1 && flag }\nspec main {}\n";
    let report = check_source(source, 1);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn z3_checks_parameterized_message_instances() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_checks_parameterized_message_instances",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/contracts/parameterized_options.tal");
    let report = check_source(source, 1);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn z3_specializes_named_and_lambda_function_arguments() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_specializes_named_and_lambda_function_arguments",
    ) {
        return;
    }
    let source = include_str!("../../../compiler/fixtures/valid/higher-order-apalache.tal");
    let report = check_source(source, 1);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn live_z3_induction_proves_reports_cti_and_keeps_init_failure_ordinary() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_induction_proves_reports_cti_and_keeps_init_failure_ordinary",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/symbolic/induction.tal");

    let proved = check_inductive(source, "strengthened");
    assert_eq!(proved.jobs[0].actual, trace::Actual::InductiveHolds);
    assert!(proved.jobs[0].matched);
    assert_eq!(proved.jobs[0].bound, None);
    assert!(proved.human().contains("inductive: proved"));
    assert!(proved.json().contains("\"actual\":\"InductiveHolds\""));
    assert!(proved.json().contains("\"bound\":null"));

    let cti = check_inductive(source, "true_but_not_inductive");
    assert_eq!(
        cti.jobs[0].actual,
        trace::Actual::NotInductive,
        "{:#?}",
        cti.jobs[0]
    );
    assert!(!cti.jobs[0].matched);
    let trace = cti.jobs[0].trace.as_ref().expect("CTI trace");
    assert_eq!(trace.steps.len(), 2);
    assert_eq!(trace.steps[0].action.name, "induction pre-state");
    assert_eq!(
        trace.steps[0].changes[0].after,
        trace::Value::Int("2".into())
    );
    assert_eq!(
        trace.steps[1].changes[0].after,
        trace::Value::Int("3".into())
    );
    assert!(cti.human().contains("this is not a reachable bug"));
    assert!(cti.json().contains("\"actual\":\"NotInductive\""));

    let init_failure = check_inductive(source, "false_at_init");
    assert_eq!(init_failure.jobs[0].actual, trace::Actual::Counterexample);
    assert_eq!(init_failure.jobs[0].trace.as_ref().unwrap().steps.len(), 1);
    assert!(!init_failure.human().contains("counterexample to induction"));

    let with_list = check_inductive(
        "state values: List(Bool)\ninit { values = [] }\nstep { next {} }\ninvariant short { values.size <= 4 }\nspec main {}\n",
        "short",
    );
    assert_eq!(with_list.jobs[0].actual, trace::Actual::ToolError);
    let error = with_list.jobs[0].error.as_deref().unwrap();
    assert!(error.starts_with("symbolic-test.tal:1:"), "{error}");
    assert!(
        error.contains(
            "not supported on the symbolic engine (Z3) yet: cannot compute the longest length of state list 'values': an inductive pre-state is arbitrary and has no model-level maximum length"
        ),
        "{error}"
    );
}

#[test]
fn live_z3_message_state_sets_and_record_patterns() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_message_state_sets_and_record_patterns",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/contracts/paxos_messages.tal");
    let report = check_source(source, 2);
    assert_eq!(report.jobs.len(), 3);
    assert_eq!(report.jobs[0].actual, trace::Actual::BoundedHolds);
    assert_eq!(report.jobs[1].actual, trace::Actual::BoundedHolds);
    assert_eq!(report.jobs[2].actual, trace::Actual::Witness);
    let trace = report.jobs[2].trace.as_ref().unwrap();
    assert_eq!(trace.steps.len(), 2);
    let messages = trace.steps[0]
        .changes
        .iter()
        .find(|change| change.path == "messages")
        .unwrap();
    assert!(matches!(&messages.after, trace::Value::Set(_)));
}

#[test]
fn live_z3_tuples_cover_state_scenarios_maps_patterns_and_projection() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_tuples_cover_state_scenarios_maps_patterns_and_projection",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/contracts/tuples.tal");
    let report = check_source(source, 1);
    assert_eq!(report.jobs.len(), 2);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn live_z3_record_tuple_fixtures_have_expected_outcomes_and_source_traces() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_record_tuple_fixtures_have_expected_outcomes_and_source_traces",
    ) {
        return;
    }
    for (source, property, expected) in [
        (
            include_str!("../../../fixtures/symbolic/records-tuples-holds.tal"),
            "records_and_tuples_hold",
            trace::Actual::BoundedHolds,
        ),
        (
            include_str!("../../../fixtures/symbolic/records-tuples-counterexample.tal"),
            "wrong_projection",
            trace::Actual::Counterexample,
        ),
        (
            include_str!("../../../fixtures/symbolic/records-tuples-witness.tal"),
            "finished_two",
            trace::Actual::Witness,
        ),
    ] {
        let report = check_source(source, 3);
        let job = report
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        assert_eq!(job.actual, expected, "{report:#?}");
        if let Some(trace) = &job.trace {
            let rendered = format!("{trace:#?}");
            assert!(rendered.contains("Record"), "{rendered}");
            assert!(rendered.contains("Tuple"), "{rendered}");
        }
    }
}

#[test]
fn list_of_tuples_in_a_record_is_symbolically_supported() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "list_of_tuples_in_a_record_is_symbolically_supported",
    ) {
        return;
    }
    let report = check_source(
        "type Box { Box(values: List((Int, Bool))) }\nstate box: Box\ninit { box = Box(values: list.of((1, True))) }\nstep { next {} }\ninvariant safe { box == box }\nspec main {}\n",
        1,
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
fn live_z3_collection_fixtures_have_expected_outcomes() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_collection_fixtures_have_expected_outcomes",
    ) {
        return;
    }
    for (source, property, expected) in [
        (
            include_str!("../../../fixtures/symbolic/collections-holds.tal"),
            "collections_hold",
            trace::Actual::BoundedHolds,
        ),
        (
            include_str!("../../../fixtures/symbolic/collections-counterexample.tal"),
            "wrong_collections",
            trace::Actual::Counterexample,
        ),
        (
            include_str!("../../../fixtures/symbolic/collections-witness.tal"),
            "populated",
            trace::Actual::Witness,
        ),
    ] {
        let report = check_source(source, 2);
        let job = report
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        assert_eq!(job.actual, expected, "{report:#?}");
    }
}

#[test]
fn live_z3_value_quantifiers_cover_literals_state_and_computed_collections() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_value_quantifiers_cover_literals_state_and_computed_collections",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/contracts/quantifier_values.tal");
    let report = check_source(source, 2);
    for property in ["literal_values", "state_values", "computed_values"] {
        let job = report
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        assert_eq!(job.actual, trace::Actual::BoundedHolds, "{report:#?}");
    }
    let witness = report
        .jobs
        .iter()
        .find(|job| job.property == "not_all_values")
        .unwrap();
    assert_eq!(witness.actual, trace::Actual::Witness, "{report:#?}");
}

#[test]
fn z3_memory_limit_is_an_inconclusive_result_not_a_dead_pipe_tool_error() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_memory_limit_is_an_inconclusive_result_not_a_dead_pipe_tool_error",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/symbolic/records-tuples-holds.tal");
    let (checked, compilation) = compile(source);
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        3,
        Duration::from_secs(30),
        1,
        None,
    );
    assert!(report.jobs.iter().all(|job| {
        job.actual == trace::Actual::Timeout
            && job.error.as_deref() == Some("Z3 exceeded its memory limit of 1 MB")
    }));
}

#[test]
fn z3_query_timeout_is_an_inconclusive_result() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "z3_query_timeout_is_an_inconclusive_result",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/contracts/pigeonhole_timeout.tal");
    let (checked, mut compilation) = compile(source);
    compilation
        .artifacts
        .jobs
        .retain(|job| job.property == "inv");
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        14,
        Duration::from_millis(1),
        2048,
        None,
    );
    assert_eq!(report.jobs.len(), 1);
    assert_eq!(report.jobs[0].actual, trace::Actual::Timeout, "{report:#?}");
    assert_eq!(
        report.jobs[0].error.as_deref(),
        Some("Z3 timeout after 1 ms")
    );
}

#[test]
fn live_z3_pattern_binders_over_constant_messages() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_pattern_binders_over_constant_messages",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/contracts/pattern_binders_empty.tal");
    let report = check_source(source, 3);
    for property in ["empty_all", "empty_any", "shared_ballot"] {
        assert_eq!(
            actual(&report, property),
            trace::Actual::BoundedHolds,
            "{property}: {report:#?}"
        );
    }
    assert_eq!(
        actual(&report, "chose_accept"),
        trace::Actual::BoundedUnreachable,
        "{report:#?}"
    );
    let wrong = check_source(
        &source.replace("message.ballot == 1", "message.ballot == 2"),
        3,
    );
    assert_eq!(
        actual(&wrong, "shared_ballot"),
        trace::Actual::Counterexample,
        "{wrong:#?}"
    );
}

#[test]
fn live_z3_block_bodies_and_filtered_images() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_block_bodies_and_filtered_images",
    ) {
        return;
    }
    let source = r#"
type Message {
  Item(value: Int, keep: Bool)
  Other(value: Int)
}
const numbers = {1, 2, 3}
const messages = {
  Item(value: 1, keep: False),
  Item(value: 2, keep: True),
  Other(value: 3),
}
state ready: Bool
init { ready = True }
step { next {} }
invariant filtered_images {
  all value in {number * 10 for number in numbers | {
    let floor = 1
    number > floor
  }} { value >= 20 } &&
    all value in {value for Item(value, keep) in messages | {
      let selected = keep
      selected
    }} { value == 2 }
}
spec main {}
"#;
    let report = check_source(source, 2);
    assert_eq!(
        actual(&report, "filtered_images"),
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
    for (from, to) in [
        ("{ value >= 20 }", "{ value >= 30 }"),
        ("{ value == 2 }", "{ value == 1 }"),
    ] {
        assert!(source.contains(from));
        let wrong = check_source(&source.replace(from, to), 2);
        assert_eq!(
            actual(&wrong, "filtered_images"),
            trace::Actual::Counterexample,
            "{to}: {wrong:#?}"
        );
    }
}

#[test]
fn live_z3_jugs_safety_reachability_and_shortest_trace() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_jugs_safety_reachability_and_shortest_trace",
    ) {
        return;
    }
    let declarations = [
        (
            "examples/public/drafts/jugs.tal",
            include_str!("../../../../examples/public/drafts/jugs.tal"),
        ),
        (
            "examples/public/drafts/jugs-execution.tal",
            include_str!("../../../../examples/public/drafts/jugs-execution.tal"),
        ),
    ]
    .into_iter()
    .flat_map(|(path, source)| parser::parse(path, source).unwrap())
    .collect();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        10,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert_eq!(report.jobs[0].engine, "symbolic");
    assert_eq!(report.jobs[0].bound, Some(10));
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.property == "within_capacity")
            .unwrap()
            .actual,
        trace::Actual::BoundedHolds
    );
    let reach = report
        .jobs
        .iter()
        .find(|job| job.property == "four_gallons")
        .unwrap();
    assert_eq!(reach.actual, trace::Actual::Witness);
    assert_eq!(reach.trace.as_ref().unwrap().steps.len(), 7);
}

#[test]
fn live_z3_fixed_maps_enums_quantifiers_and_parameterized_actions() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_fixed_maps_enums_quantifiers_and_parameterized_actions",
    ) {
        return;
    }
    let declarations = [
        (
            "examples/public/drafts/simple.tal",
            include_str!("../../../../examples/public/drafts/simple.tal"),
        ),
        (
            "examples/public/drafts/simple-execution.tal",
            include_str!("../../../../examples/public/drafts/simple-execution.tal"),
        ),
    ]
    .into_iter()
    .flat_map(|(path, source)| parser::parse(path, source).unwrap())
    .collect();
    let checked = check::check(declarations).unwrap();
    let mut compilation = backend::compile(&checked, "Model").unwrap();
    compilation.artifacts.jobs.retain(|job| {
        job.scenario == "two_workers"
            && matches!(
                job.property.as_str(),
                "completion_has_a_witness" | "consistent_progress"
            )
    });
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        10,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert_eq!(report.jobs.len(), 2);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds)
    );
}

#[test]
fn live_z3_reports_partial_operations_with_source_locations() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_reports_partial_operations_with_source_locations",
    ) {
        return;
    }
    for (source, message) in [
        (
            "const keys = set.of(0)\nstate flags[keys]\ninit { flags |-> False }\nstep { next {} }\ninvariant safe { flags[1] == False }\nspec main {}\n",
            "map lookup key is absent",
        ),
        (
            "state n\ninit { n = 0 }\naction bad { next { n' = (n + 1) % 0 } }\nstep { bad }\ninvariant safe { n >= 0 }\nspec main {}\n",
            "modulo requires a positive divisor",
        ),
        (
            "state n\ninit { n = 0 }\nstep { choose x in set.empty() { next { n' = x } } }\ninvariant safe { n == 0 }\nspec main {}\n",
            "choose has no candidates (empty choice)",
        ),
        (
            "state xs: List(Int)\ninit { xs = [] }\nstep { next {} }\ninvariant safe { list.first(xs) == 0 }\nspec main {}\n",
            "list.first requires a non-empty list",
        ),
        (
            "state xs: List(Int)\ninit { xs = [1] }\nstep { next {} }\ninvariant safe { xs[1] == 0 }\nspec main {}\n",
            "list index is out of range",
        ),
        (
            "state values: Map(Int, Bool)\ninit { values = {:} }\nstep { next {} }\ninvariant safe { values[1] }\nspec main {}\n",
            "map lookup key is absent",
        ),
        (
            "state n: 0..1\ninit { n = 2 }\nstep { next {} }\ninvariant safe { n >= 0 }\nspec main {}\n",
            "n is outside its declared range",
        ),
    ] {
        let report = check_source(source, 2);
        let failure = report
            .jobs
            .iter()
            .find(|job| job.actual == trace::Actual::ToolError)
            .unwrap_or_else(|| panic!("no ToolError in {:#?}", report.jobs));
        let error = failure.error.as_deref().unwrap();
        assert!(error.starts_with("Talia symbolic-test.tal:"), "{error}");
        assert!(error.contains(message), "{error}");
    }
}

#[test]
fn live_z3_finds_the_first_violating_depth() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_finds_the_first_violating_depth",
    ) {
        return;
    }
    let report = check_source(
        "state n\ninit { n = 0 }\naction inc { require n < 3\nnext { n' = n + 1 } }\nstep { inc }\ninvariant below_two { n < 2 }\nspec main {}\n",
        3,
    );
    let invariant = report
        .jobs
        .iter()
        .find(|job| job.property == "below_two")
        .unwrap();
    assert_eq!(invariant.actual, trace::Actual::Counterexample);
    assert_eq!(invariant.trace.as_ref().unwrap().steps.len(), 3);
}

#[test]
fn live_z3_keeps_unbounded_integer_outcome_and_adds_structured_warning() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_keeps_unbounded_integer_outcome_and_adds_structured_warning",
    ) {
        return;
    }
    let source = "state n\ninit { n = 2147483647 }\naction grow { next { n' = n + 1 } }\nstep { grow }\ninvariant within_tlc { n <= 2147483647 }\nspec main {}\n";
    let (checked, compilation) = compile(source);
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "within_tlc")
        .unwrap();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        std::slice::from_ref(job),
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    let invariant = &report.jobs[0];
    assert_eq!(invariant.actual, trace::Actual::Counterexample);
    assert_eq!(
        invariant
            .trace
            .as_ref()
            .unwrap()
            .steps
            .last()
            .unwrap()
            .changes[0]
            .after,
        trace::Value::Int("2147483648".into())
    );
    let range = |report: &trace::Report| {
        let warnings: Vec<_> = report
            .warnings
            .iter()
            .filter(|warning| warning.is_outside_tlc_range())
            .cloned()
            .collect();
        assert_eq!(warnings.len(), 1, "{:?}", report.warnings);
        warnings[0].clone()
    };
    let warning = range(&report);
    assert_eq!(warning.kind, trace::WarningKind::OutsideTlcRange);
    assert_eq!(warning.value, Some(trace::Value::Int("2147483648".into())));
    assert_eq!(warning.source.line, 3);
    let json = report.json();
    assert!(json.contains("\"warnings\":[{\"kind\":\"outside_tlc_range\""));

    let authored = check_source(
        include_str!("../../../fixtures/contracts/integer_big_literal.tal"),
        1,
    );
    assert_eq!(
        actual(&authored, "<structural>"),
        trace::Actual::BoundedHolds
    );
    let warning = range(&authored);
    assert_eq!(warning.source.line, 2);
    assert_eq!(warning.value, Some(trace::Value::Int("3000000000".into())));
    let valued = check_source(
        &format!(
            "{}invariant kept {{ value > 2147483647 }}\ninvariant wrapped {{ value <= 2147483647 }}\n",
            include_str!("../../../fixtures/contracts/integer_big_literal.tal")
        ),
        1,
    );
    assert_eq!(
        actual(&valued, "kept"),
        trace::Actual::BoundedHolds,
        "{valued:#?}"
    );
    assert_eq!(
        actual(&valued, "wrapped"),
        trace::Actual::Counterexample,
        "{valued:#?}"
    );

    let arbitrary_precision = check_source(
        "state n\ninit { n = 999999999999999999999999999999 }\nstep { next {} }\ninvariant exact { n == 999999999999999999999999999999 }\nspec main {}\n",
        1,
    );
    assert!(
        arbitrary_precision
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds)
    );
    assert_eq!(
        range(&arbitrary_precision).value,
        Some(trace::Value::Int("999999999999999999999999999999".into()))
    );
}

#[test]
fn live_z3_bounded_outcome_agrees_with_explicit_depth_oracle() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "live_z3_bounded_outcome_agrees_with_explicit_depth_oracle",
    ) {
        return;
    }
    let source = "state n\ninit { n = 0 }\naction inc { require n < 3\nnext { n' = n + 1 } }\nstep { inc }\ninvariant below_two { n < 2 }\nspec main {}\n";
    let (checked, compilation) = compile(source);
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "below_two")
        .unwrap();
    let symbolic = symbolic::check(
        &compilation.source,
        &checked,
        std::slice::from_ref(job),
        2,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    let symbolic_short = symbolic::check(
        &compilation.source,
        &checked,
        std::slice::from_ref(job),
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    let arena = talia::explore::ValueArena::default();
    let explorer = explore::Explorer::new(&compilation.source, &checked, &arena);
    let mut frontier = explorer.initial_states("main").unwrap();
    let mut explicit_violation = false;
    let mut explicit_short_violation = false;
    for depth in 0..=2 {
        let violation = frontier.iter().any(|state| {
            explorer
                .state_values(state)
                .iter()
                .any(|(name, value)| name == "n" && value == &trace::Value::Int("2".into()))
        });
        explicit_violation |= violation;
        if depth <= 1 {
            explicit_short_violation |= violation;
        }
        if depth < 2 {
            let mut next = BTreeSet::new();
            for state in &frontier {
                next.insert(state.clone());
                next.extend(
                    explorer
                        .successors("main", state)
                        .unwrap()
                        .into_iter()
                        .map(|transition| transition.successor),
                );
            }
            frontier = next.into_iter().collect();
        }
    }
    assert!(explicit_violation);
    assert!(!explicit_short_violation);
    assert_eq!(symbolic_short.jobs[0].actual, trace::Actual::BoundedHolds);
    assert_eq!(symbolic.jobs[0].actual, trace::Actual::Counterexample);
}

#[test]
fn constant_set_images_and_scenario_sets_use_consistent_order() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "constant_set_images_and_scenario_sets_use_consistent_order",
    ) {
        return;
    }
    let image = std::fs::read_to_string("tests/fixtures/correctness/c4.tal").unwrap();
    for condition in [
        "set.contains(numbers, 2)",
        "set.intersect(numbers, {2, 10}) == {2, 10}",
        "set.difference({2, 10}, numbers) == {}",
    ] {
        let source = image.replace("set.contains(numbers, 2)", condition);
        let report = check_source(&source, 2);
        assert_eq!(
            actual(&report, "correct"),
            trace::Actual::BoundedHolds,
            "{report:#?}"
        );
    }
    let source = std::fs::read_to_string("tests/fixtures/correctness/c4-scenario.tal").unwrap();
    let report = check_source(&source, 2);
    assert_eq!(
        actual(&report, "correct"),
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
}

#[test]
fn symbolic_constant_arithmetic_reports_overflow_without_a_wrapped_verdict() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "symbolic_constant_arithmetic_reports_overflow_without_a_wrapped_verdict",
    ) {
        return;
    }
    for name in ["c5", "c5-sub", "c5-mul"] {
        let source =
            std::fs::read_to_string(format!("tests/fixtures/correctness/{name}.tal")).unwrap();
        let report = check_source(&source, 2);
        assert!(!report.jobs.is_empty());
        assert!(
            report
                .jobs
                .iter()
                .all(|job| job.actual == trace::Actual::ToolError
                    && job
                        .error
                        .as_deref()
                        .is_some_and(|error| error.contains("overflow")
                            && error.contains("symbolic-test.tal:"))),
            "{report:#?}"
        );
    }
}

#[test]
fn permutations_alone_bound_lists_nested_in_sets() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "permutations_alone_bound_lists_nested_in_sets",
    ) {
        return;
    }
    let source = std::fs::read_to_string("tests/fixtures/correctness/c9.tal").unwrap();
    let report = check_source(&source, 2);
    assert!(!report.jobs.is_empty());
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn ordinary_requires_calls_are_errors_on_z3() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "ordinary_requires_calls_are_errors_on_z3",
    ) {
        return;
    }
    let source = std::fs::read_to_string("tests/fixtures/correctness/requires.tal").unwrap();
    let report = check_source(&source, 2);
    assert!(!report.jobs.is_empty());
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == trace::Actual::ToolError
                && job.error.as_deref().is_some_and(|error| error
                    .contains("call to 'positive' violates requires")
                    && error.contains("symbolic-test.tal:5:12"))),
        "{report:#?}"
    );
}

#[test]
fn nested_constant_calls_preserve_the_outer_scope_on_z3() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "nested_constant_calls_preserve_the_outer_scope_on_z3",
    ) {
        return;
    }
    let source = std::fs::read_to_string("tests/fixtures/correctness/c26.tal").unwrap();
    let report = check_source(&source, 2);
    assert_eq!(
        actual(&report, "correct"),
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
}

#[test]
fn unused_symbolic_constant_overflow_keeps_short_circuit_semantics() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "unused_symbolic_constant_overflow_keeps_short_circuit_semantics",
    ) {
        return;
    }
    let source = std::fs::read_to_string("tests/fixtures/correctness/c5-lazy.tal").unwrap();
    let report = check_source(&source, 2);
    assert_eq!(
        actual(&report, "safe"),
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
}
