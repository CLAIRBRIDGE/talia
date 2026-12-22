use super::*;

fn probe(checked: &check::Checked, spec: &str, force: bool) -> trace::Report {
    let compilation = backend::compile(checked, "Model").unwrap();
    let jobs = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| checked.names.short(&job.spec) == spec)
        .cloned()
        .collect::<Vec<_>>();
    explore::check_with_options(
        &compilation.source,
        checked,
        &jobs,
        &explore::Options {
            workers: 1,
            timeout: Some(Duration::from_secs(120)),
            probe_proved_safe_views: force,
            ..Default::default()
        },
        true,
    )
}

fn witness(report: &trace::Report) -> Option<trace::ViewWitness> {
    report
        .jobs
        .iter()
        .find_map(|job| job.view.as_ref().and_then(|mark| mark.witness.clone()))
}

#[test]
fn witness_search_finds_nothing_under_a_proved_safe_view() {
    let mut models = REPOSITORY_VIEWS
        .iter()
        .filter(|(_, _, safe)| *safe)
        .map(|(file, spec, _)| (file.to_string(), spec.to_string(), None))
        .chain(
            OWN_SAFE
                .iter()
                .map(|(file, spec)| (file.to_string(), spec.to_string(), None)),
        )
        .chain(
            refines::SAFE
                .iter()
                .map(|name| (refines::file(name), "main".to_string(), None)),
        )
        .collect::<Vec<_>>();
    for (name, from, to, _) in gaps::GAPS {
        let file = format!("{}/{name}.tal", gaps::FOLDER);
        let twin = source(&file).replacen(from, to, 1);
        models.push((file, "main".into(), Some(twin)));
    }
    let mut searched = 0;
    for (file, spec, text) in &models {
        let checked = load(file, text.as_deref()).unwrap();
        if !spec_view(&checked, spec).proved_safe() {
            continue;
        }
        let report = probe(&checked, spec, true);
        assert!(
            witness(&report).is_none(),
            "FALSE UNSAFE: {file} spec {spec}: {:?}",
            witness(&report)
        );
        searched += 1;
    }
    println!("witness: {searched} proved-safe models searched, no witness");
    assert_eq!(searched, 7 + 3 + gaps::GAPS.len());
}

#[test]
fn witness_search_finds_nothing_under_a_safe_view_that_is_not_proved() {
    for name in ["tautology_guard", "successor_values"] {
        let file = format!("tests/fixtures/view-safety/safe-unknown/{name}.tal");
        let checked = load(&file, None).unwrap();
        let view = spec_view(&checked, "main");
        assert!(!view.proved_safe(), "{file}: {view:?}");
        let report = probe(&checked, "main", false);
        assert!(
            witness(&report).is_none(),
            "FALSE UNSAFE: {file}: {:?}",
            witness(&report)
        );
        let model = load(&file, Some(&without_view(&source(&file), "v"))).unwrap();
        assert_eq!(
            verdicts(&report),
            verdicts(&probe(&model, "main", false)),
            "{file}"
        );
        println!("witness: {file}: not proved safe, no witness, verdicts equal");
    }
}

#[test]
fn fingerprint_with_an_unproved_view_runs_on_full_states_with_a_note() {
    let run = |checked: &check::Checked, spec: &str, fingerprint: bool| {
        let compilation = backend::compile(checked, "Model").unwrap();
        let jobs = compilation
            .artifacts
            .jobs
            .iter()
            .filter(|job| checked.names.short(&job.spec) == spec)
            .cloned()
            .collect::<Vec<_>>();
        explore::check_with_options(
            &compilation.source,
            checked,
            &jobs,
            &explore::Options {
                workers: 1,
                fingerprint,
                timeout: Some(Duration::from_secs(120)),
                ..Default::default()
            },
            true,
        )
    };
    let note = "view v is not proved safe, and its witness search compares full states";
    let file = "tests/fixtures/view-safety/safe-unknown/tautology_guard.tal";
    let checked = load(file, None).unwrap();
    assert!(!spec_view(&checked, "main").proved_safe());
    let asked = run(&checked, "main", true);
    let exact = run(&checked, "main", false);
    assert!(
        asked.clauses.iter().any(|clause| clause.contains(note)),
        "no note: {:?}",
        asked.clauses
    );
    assert!(exact.clauses.iter().all(|clause| !clause.contains(note)));
    assert_eq!(verdicts(&asked), verdicts(&exact));
    let (file, spec) = OWN_SAFE[0];
    let checked = load(file, None).unwrap();
    assert!(spec_view(&checked, spec).proved_safe());
    let report = run(&checked, spec, true);
    assert!(
        report
            .clauses
            .iter()
            .all(|clause| !clause.contains("not proved safe")),
        "{:?}",
        report.clauses
    );
}
