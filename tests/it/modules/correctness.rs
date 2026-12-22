use std::{collections::BTreeMap, path::Path};
use talia::{ast::Outcome, check, modules, plan};

fn load_port(entry: &str) -> check::Checked {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/public/ports")
        .join(entry);
    let provider = modules::DiskProvider::new(&path).unwrap();
    let project = modules::load(&provider, provider.entry()).unwrap();
    check::check_with_names(project.declarations, project.names).unwrap()
}

#[test]
fn memory_imports_expose_sum_on_and_the_map_builtin() {
    for (import, call) in [
        ("use talia:functions", "functions.sum_on"),
        ("use talia:functions {sum_on}", "sum_on"),
    ] {
        let source = format!(
            "{import}\nstate total: Int\ninit {{ total = {call}({{0: 7, 1: -2}}, {{0, 1}}) + map.sum_on({{0: 7}}, {{0}}) }}\nstep {{ next {{}} }}\ninvariant correct {{ total == 12 }}\nspec main {{}}\n"
        );
        let provider =
            modules::FileMapProvider::new(BTreeMap::from([("main.tal".into(), source)])).unwrap();
        let project = modules::load(&provider, "main.tal").unwrap();
        assert!(
            project
                .sources
                .iter()
                .any(|source| source.builtin && source.text.contains("pub fn sum_on("))
        );
        let checked = check::check_with_names(project.declarations, project.names).unwrap();
        let compilation = talia::backend::compile(&checked, "Model").unwrap();
        let report =
            talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(
            report.jobs.iter().all(|job| job.matched),
            "{}",
            report.human()
        );
    }
}

#[test]
fn fifo_expectation_matches_the_unbounded_original() {
    let model = load_port("SpecifyingSystems-FIFO/ap_mc_inner_fifo.tal");
    let jobs = plan::jobs(&model).unwrap();
    let invariant = jobs
        .iter()
        .find(|job| job.property.ends_with("channel_type_invariants"))
        .unwrap();
    assert_eq!(invariant.expected, Outcome::Counterexample);
    assert!(
        !invariant
            .config
            .lines()
            .any(|line| line.starts_with("CONSTRAINT "))
    );
}

#[test]
fn cartalk_compared_jobs_do_not_add_invariants() {
    let model = load_port("CarTalkPuzzle/model.tal");
    let jobs = plan::jobs(&model).unwrap();
    assert_eq!(jobs.len(), 3);
    assert!(jobs.iter().all(|job| job.kind == "structural"));
    assert!(jobs.iter().all(|job| job.property == "<structural>"));
}

#[test]
fn misra_random_sampling_gap_is_explicit_in_port_metadata() {
    let root =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/public/ports/MisraReachability");
    let meta: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(root.join("port.json")).unwrap()).unwrap();
    assert!(
        meta["not_covered"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|value| value.as_str())
            .any(|value| value.contains("RandomElement")
                && value.contains("three graphs")
                && value.contains("not covered"))
    );
}
