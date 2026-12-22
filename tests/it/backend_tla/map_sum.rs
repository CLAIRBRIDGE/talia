use crate::support;

use std::{collections::BTreeMap, process::Command, time::Duration};
use talia::{backend, check, explore, modules, parser, trace};

fn model() -> (check::Checked, backend::Compilation) {
    let checked = check::check(support::parse_file(
        "tests/fixtures/parity/native-map-sum.tal",
    ))
    .unwrap();
    let compiled = backend::compile(&checked, "Model").unwrap();
    (checked, compiled)
}

#[test]
fn sum_emission_golden_and_support_module() {
    let (_, compilation) = model();
    let source = &compilation.artifacts.source;
    let definition = source
        .lines()
        .skip_while(|line| !line.starts_with("def_total =="))
        .take_while(|line| !line.is_empty())
        .collect::<Vec<_>>()
        .join("\n");
    assert_eq!(
        format!(
            "{}\n{definition}\n",
            source
                .lines()
                .find(|line| line.starts_with("EXTENDS "))
                .unwrap()
        ),
        include_str!("../../golden/map_sum.tla")
    );
    assert!(
        source
            .lines()
            .find(|line| line.starts_with("EXTENDS "))
            .unwrap()
            .contains("Functions")
    );
    let support = compilation
        .artifacts
        .modules
        .iter()
        .find(|(name, _)| name == "Functions")
        .unwrap();
    assert!(
        support
            .1
            .contains("FoldFunctionOnSet(op(_, _), base, f, keys)")
    );
    assert!(support.1.contains("MODULE Functions"));
}

#[test]
fn non_integer_maps_and_wrong_key_types_are_rejected() {
    for expression in [
        "map.sum_on({1: True}, {1})",
        "map.sum_on({1: 7}, {\"wrong\"})",
        "map.sum_on({1: 7})",
    ] {
        let source = format!("const total = {expression}");
        assert!(check::check(parser::parse("bad-sum.tal", &source).unwrap()).is_err());
    }
}

#[test]
fn mapped_instance_can_import_functions_and_sum() {
    let entry = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/modules/mapped_functions_sum/main.tal");
    let provider = modules::DiskProvider::new(&entry).unwrap();
    let project = modules::load(&provider, provider.entry()).unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    backend::compile(&checked, "Model").unwrap();
}

#[test]
fn sum_keeps_state_counts_and_shortest_witness() {
    let (checked, compilation) = model();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(report.jobs.iter().all(|job| job.matched), "{report:#?}");
    let witness = report
        .jobs
        .iter()
        .find(|job| job.property == "finished")
        .unwrap();
    assert_eq!(witness.actual, trace::Actual::Witness);
    assert_eq!(witness.states, Some(3));
    assert_eq!(witness.transitions, Some(2));
    assert_eq!(witness.trace.as_ref().unwrap().steps.len(), 3);
}

mod tool_tlc;
