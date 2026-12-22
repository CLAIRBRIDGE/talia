use super::*;

fn skip_z3(test: &str) -> bool {
    support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
}

#[test]
fn instance_assumes_on_z3_hold_when_true_and_name_both_places_when_false() {
    if skip_z3("instance_assumes_on_z3_hold_when_true_and_name_both_places_when_false") {
        return;
    }
    for (name, scenario, _) in HOLDS {
        let entry = path(name);
        let jobs = jobs(&entry, "symbolic");
        for job in of_scenario(&jobs, scenario, &entry) {
            assert_eq!(job.actual, "BoundedHolds", "{entry}: {jobs:#?}");
        }
    }
    for (name, scenario, end) in FAILS {
        let entry = path(name);
        let jobs = jobs(&entry, "symbolic");
        for job in of_scenario(&jobs, scenario, &entry) {
            assert_eq!(job.actual, "ToolError", "{entry}: {jobs:#?}");
            assert!(job.error.starts_with("Talia "), "{entry}: {}", job.error);
            assert!(
                job.error
                    .ends_with(&format!(": assumption is false; {}", places(end))),
                "{entry}: {}",
                job.error
            );
        }
    }
}

#[test]
fn a_false_root_assume_has_the_native_text_on_z3() {
    if skip_z3("a_false_root_assume_has_the_native_text_on_z3") {
        return;
    }
    let jobs = jobs(ROOT_FALSE, "symbolic");
    assert_eq!(jobs.len(), 1, "{jobs:#?}");
    assert_eq!(jobs[0].actual, "ToolError", "{jobs:#?}");
    assert_eq!(
        jobs[0].error,
        "Talia tests/fixtures/contracts/false_assumption.tal:2:19: assumption is false"
    );
}
