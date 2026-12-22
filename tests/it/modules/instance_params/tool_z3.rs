use super::*;

#[test]
fn an_argument_outside_the_range_of_its_param_is_a_tool_error_on_z3() {
    let test = "an_argument_outside_the_range_of_its_param_is_a_tool_error_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    for (name, scenario, place, parameter) in FAILS {
        let entry = path(name);
        let jobs = jobs(&entry, "symbolic");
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
        let jobs = jobs(&entry, "symbolic");
        for job in of_scenario(&jobs, scenario, &entry) {
            assert_eq!(job.actual, "BoundedHolds", "{entry}: {jobs:#?}");
        }
    }
}
