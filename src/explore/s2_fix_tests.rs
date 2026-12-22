use super::*;
use crate::{backend, check, parser};

fn check_buffer_results(source: &str, expected: &str) {
    let checked = check::check(parser::parse("s2-fixes.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "S2Fixes").unwrap();
    let jobs: Vec<_> = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| job.kind != "temporal")
        .cloned()
        .collect();
    let arena = ValueArena::default();
    let mut explorer = Explorer::new(&compilation.source, &checked, &arena);
    explorer.value_collection = true;
    let symmetry = SymmetryGroup::from_job(&explorer, &jobs[0], false);
    let graph = explore_graph(
        &explorer,
        "main",
        &jobs,
        symmetry.as_ref(),
        None,
        &Options {
            workers: 1,
            ..Options::default()
        },
    );
    let mut states: Vec<_> = (0..graph.states.len())
        .map(|id| graph.states.get(id).unwrap().as_bytes().to_vec())
        .collect();
    states.sort();
    let reports: Vec<_> = jobs
        .iter()
        .map(|job| {
            let report = report_job(
                &explorer, &checked, job, &graph, true, false, None, false, None,
            );
            (
                format!("{:?}", report.actual),
                report.states,
                report.transitions,
                report.error,
            )
        })
        .collect();
    let actual = (
        states,
        graph.transitions,
        graph.error.map(|error| (error.message, error.source)),
        graph.constraint_counts,
        reports,
    );
    assert_eq!(format!("{actual:?}"), expected);
}

#[test]
fn s2_buffer_reuse_preserves_states_transitions_and_errors() {
    let fixtures = [
        include_str!("../../tests/fixtures/contracts/asserts.tal"),
        include_str!("../../tests/fixtures/contracts/nested_maps.tal"),
        include_str!("../../tests/fixtures/contracts/dynamic_overlap.tal"),
        include_str!("../../tests/fixtures/contracts/indexed_domain_violation.tal"),
        include_str!("../../tests/fixtures/constraints/view.tal"),
        include_str!("../../tests/fixtures/symmetry/multi-orbit.tal"),
    ];
    let expected: Vec<_> = include_str!("s2_fix_expected.txt").lines().collect();
    assert_eq!(fixtures.len(), expected.len());
    for (source, expected) in fixtures.into_iter().zip(expected) {
        check_buffer_results(source, expected);
    }
}

#[test]
fn s2_encoding_scratch_never_changes_owned_states() {
    let mut bytes = Vec::with_capacity(128);
    let arena = ValueArena::default();
    let big = State(vec![Value::Tuple(
        arena.values((0..100).map(Value::Int).collect()),
    )]);
    let small = State(vec![Value::Bool(true)]);
    let saved = EncodedState::encode_reusing(&big, &mut bytes);
    for state in [&small, &big, &small] {
        let encoded = EncodedState::encode_reusing(state, &mut bytes);
        assert_eq!(encoded, EncodedState::encode(state));
        assert_eq!(saved, EncodedState::encode(&big));
        assert_eq!(saved.decode(&arena), big);
    }
}
