use talia::{backend, check, explore, modules, parser, trace};

fn gated(checked: &check::Checked, report: &trace::Report, fixture: &str) {
    let mut report = report.clone();
    assert!(
        !trace::apply_view_gate(&mut report, checked, false, false),
        "{fixture}"
    );
    for job in &report.jobs {
        let view = job.view.as_ref().expect("a view mark");
        assert_eq!(
            view.state,
            trace::ViewState::Unknown,
            "{fixture}: {}",
            job.property
        );
        assert!(view.conditional.is_some(), "{fixture}: {}", job.property);
        assert!(!job.matched, "{fixture}: {}", job.property);
    }
}

const FIXTURES: [&str; 3] = [
    "tests/fixtures/liveness/view-step-successor.tal",
    "tests/fixtures/liveness/fair-wrapper.tal",
    "tests/fixtures/liveness/fair-constraint-boundary.tal",
];

#[test]
fn native_liveness_uses_concrete_steps_and_tlc_fairness_enabledness() {
    for fixture in FIXTURES {
        let source = std::fs::read_to_string(fixture).unwrap();
        let checked = check::check(parser::parse(fixture, &source).unwrap()).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert!(!report.jobs.is_empty(), "{fixture}");
        if fixture.contains("view") {
            gated(&checked, &report, fixture);
        }
        for job in report.jobs {
            assert!(
                job.matched,
                "{fixture}: {} [{}]: expected {}, got {:?}: {:?}",
                job.property, job.spec, job.expected, job.actual, job.error
            );
        }
    }
}

#[test]
fn refinement_fairness_under_a_view_reads_the_generated_successor() {
    let entry = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/liveness/refine-view/refine_view.tal");
    let provider = modules::DiskProvider::new(&entry).unwrap();
    let project = modules::load(&provider, provider.entry()).unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let fairness = report
        .jobs
        .iter()
        .find(|job| job.property == "target.fairness")
        .expect("the refinement fairness job");
    for job in &report.jobs {
        assert!(
            job.matched,
            "{} [{}]: expected {}, got {:?}: {:?}",
            job.property, job.spec, job.expected, job.actual, job.error
        );
    }
    assert_eq!(fairness.expected, "Holds");
    gated(&checked, &report, "refine_view.tal");
}
