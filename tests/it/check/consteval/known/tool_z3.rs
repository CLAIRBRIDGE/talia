use crate::support;
use std::collections::BTreeMap;
use std::time::Duration;
use talia::{backend, check, explore, modules, symbolic, trace::Actual};

const MODELS: &[&str] = &[
    "set.size({tick, 0}) == 2",
    "set.size({tick, 0}) == (if tick == 0 { 1 } else { 2 })",
    "map.size({x in {Zed, Zed} |-> 1}) == 1",
    "set.size({tick, 1, 2}) == (if tick == 0 { 3 } else { 2 })",
    "set.size({tick, 1, 2}) == 3",
    "map.size({x in {tick, 1} |-> x}) == (if tick == 1 { 1 } else { 2 })",
    "map.size({x in {tick, 1} |-> x}) == 2",
    "map.size({tick: 5, 1: 6}) == (if tick == 1 { 1 } else { 2 })",
    "set.size({tick == 0, True} union {False}) == 2",
    "set.size({x in {tick, 0, 1} | x <= tick}) == tick + 1",
    "set.to_list({tick, 0}) == (if tick == 0 { [0] } else { [0, tick] })",
    "!([0, 0] in list.permutations({tick, 0}))",
    "sum_by({tick, 1}, same) == (if tick == 1 { 1 } else { tick + 1 })",
    "sum_by({tick, 1}, same) == tick + 1",
    "fold_set({tick} union {1}, fn(total, v) { total + v }, 0) == (if tick == 1 { 1 } else { tick + 1 })",
];

#[test]
fn z3_counts_a_value_once_when_two_item_terms_name_it() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "z3_counts_a_value_once_when_two_item_terms_name_it",
    ) {
        return;
    }
    let mut wrong = Vec::new();
    for invariant in MODELS {
        let source = format!(
            "use talia:functions {{ fold_set, sum_by }}\n\nfn same(v: Int) -> Int {{ v }}\n\ntype Color {{\n  Zed\n  Alpha\n}}\n\nstate tick: Int\n\ninit {{ tick = 0 }}\n\nstep {{ next {{ tick' = (tick + 1) % 3 }} }}\n\ninvariant p {{ {invariant} }}\n\nspec main {{ allow Deadlock }}\n"
        );
        let provider =
            modules::FileMapProvider::new(BTreeMap::from([("z1.tal".into(), source)])).unwrap();
        let project = modules::load(&provider, "z1.tal").unwrap();
        let checked = check::check_with_names(project.declarations, project.names).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let verdict = |jobs: Vec<talia::trace::JobReport>| {
            jobs.into_iter()
                .find(|job| job.property == "p")
                .map(|job| job.actual)
                .unwrap()
        };
        let native = verdict(
            explore::check(&compilation.source, &checked, &compilation.artifacts.jobs).jobs,
        );
        let z3 = verdict(
            symbolic::check(
                &compilation.source,
                &checked,
                &compilation.artifacts.jobs,
                3,
                Duration::from_secs(60),
                symbolic::DEFAULT_MEMORY_LIMIT_MB,
                None,
            )
            .jobs,
        );
        let expected = if native == Actual::Holds {
            Actual::BoundedHolds
        } else {
            native.clone()
        };
        if z3 != expected {
            wrong.push(format!("{invariant}: native {native:?}, Z3 {z3:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
