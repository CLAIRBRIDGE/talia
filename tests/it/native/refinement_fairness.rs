use std::collections::BTreeMap;
use talia::{backend, check, explore, modules, trace::Actual};

fn fairness_result(abstract_module: &str, model: &str) -> Actual {
    let provider = modules::FileMapProvider::new(BTreeMap::from([
        ("abs.tal".to_string(), abstract_module.to_string()),
        ("model.tal".to_string(), model.to_string()),
    ]))
    .unwrap();
    let loaded = modules::load(&provider, "model.tal").unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    report
        .jobs
        .into_iter()
        .find(|job| job.kind == "refinement_fairness")
        .expect("a refinement fairness job")
        .actual
}

#[test]
fn strong_fair_refinement_finds_the_component_with_the_action_enabled() {
    let actual = fairness_result(
        include_str!("../../self/liveness/repros/sf_refinement/abs.tal"),
        include_str!("../../self/liveness/repros/sf_refinement/model.tal"),
    );
    assert_eq!(actual, Actual::Counterexample);
}

#[test]
fn strong_fair_refinement_on_the_quotient_finds_the_component_with_the_action_enabled() {
    let actual = fairness_result(
        include_str!("../../self/liveness/repros/sf_refinement_symmetric/abs.tal"),
        include_str!("../../self/liveness/repros/sf_refinement_symmetric/model.tal"),
    );
    assert_eq!(actual, Actual::Counterexample);
}

#[test]
fn weak_fair_refinement_control_has_a_counterexample() {
    let actual = fairness_result(
        include_str!("../../self/liveness/repros/wf_refinement/abs.tal"),
        include_str!("../../self/liveness/repros/wf_refinement/model.tal"),
    );
    assert_eq!(actual, Actual::Counterexample);
}
