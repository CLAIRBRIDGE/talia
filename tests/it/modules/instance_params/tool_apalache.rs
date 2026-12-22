use super::*;

#[test]
fn an_argument_outside_the_range_of_its_param_is_a_tool_error_on_apalache() {
    let test = "an_argument_outside_the_range_of_its_param_is_a_tool_error_on_apalache";
    if support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test) {
        return;
    }
    for (name, scenario, place, parameter) in FAILS {
        let entry = path(name);
        let jobs = jobs(&entry, "apalache");
        for job in of_scenario(&jobs, scenario, &entry) {
            assert_eq!(job.actual, "ToolError", "{entry}: {jobs:#?}");
            assert!(
                is_range_error(&job.error, place, parameter),
                "{entry}: {}",
                job.error
            );
        }
    }
    for (name, scenario, _) in HOLDS {
        let entry = path(name);
        let jobs = jobs(&entry, "apalache");
        for job in of_scenario(&jobs, scenario, &entry) {
            assert_eq!(job.actual, "BoundedHolds", "{entry}: {jobs:#?}");
        }
    }
}

#[test]
fn a_step_invariant_job_keeps_the_error_of_a_failed_run_on_apalache() {
    let test = "a_step_invariant_job_keeps_the_error_of_a_failed_run_on_apalache";
    if support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test) {
        return;
    }
    let entry = path("step/fails");
    let jobs = jobs(&entry, "apalache");
    let step = jobs
        .iter()
        .find(|job| job.property == "c.grows")
        .unwrap_or_else(|| panic!("{entry}: no job c.grows: {jobs:#?}"));
    assert_eq!(step.actual, "ToolError", "{entry}: {jobs:#?}");
    assert!(
        is_range_error(&step.error, "{F}/step/fails.tal:3:23", "limit"),
        "{entry}: {}",
        step.error
    );
}
