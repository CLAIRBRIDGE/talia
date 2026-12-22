use std::{collections::BTreeMap, fs, time::Duration};
use talia::{backend, explore, trace::Actual};

type Outcome = (Actual, Option<u64>, Option<usize>, bool);

fn outcomes(port: &str, file: &str, replacement: Option<&str>) -> BTreeMap<String, Outcome> {
    let checked = super::ports::checked(port, file, replacement);
    let compilation = backend::compile(&checked, "Model").unwrap();
    let options = explore::Options {
        timeout: Some(Duration::from_secs(600)),
        ..Default::default()
    };
    let report = explore::check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &options,
        false,
    );
    report
        .jobs
        .into_iter()
        .map(|job| {
            (
                format!("{}/{}/{}", job.spec, job.scenario, job.property),
                (job.actual, job.states, job.transitions, job.matched),
            )
        })
        .collect()
}

#[test]
fn design_rewrites_have_the_states_and_verdicts_of_their_ports() {
    for (port, file, rewrite) in [
        (
            "DiningPhilosophers",
            "dining_philosophers_pcal.tal",
            "dining_philosophers_pcal.tal",
        ),
        ("chang_roberts", "model.tal", "chang_roberts.tal"),
        ("Bakery-Boulangerie", "model.tal", "bakery.tal"),
    ] {
        let rewrite = fs::read_to_string(format!("tests/fixtures/process/{rewrite}")).unwrap();
        let original = outcomes(port, file, None);
        let lowered = outcomes(port, file, Some(&rewrite));
        assert!(!original.is_empty(), "{port}");
        assert!(
            original.values().all(|outcome| outcome.3),
            "{port}: {original:?}"
        );
        assert_eq!(original, lowered, "{port}");
    }
}
