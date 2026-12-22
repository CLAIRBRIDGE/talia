use super::*;

fn skip_tlc(jobs: &Option<Vec<Job>>, text: &str, test: &str) -> bool {
    let unavailable = text.contains("cannot run Java/TLC")
        || text.contains("Java not found")
        || text.contains("TLC jar not found")
        || text.contains("TLC jar checksum mismatch")
        || text.contains("Operation not permitted");
    support::skip_without("Java/TLC", jobs.is_some() || !unavailable, test)
}

#[test]
fn an_argument_outside_the_range_of_its_param_has_the_native_result_on_tlc() {
    let test = "an_argument_outside_the_range_of_its_param_has_the_native_result_on_tlc";
    for (name, scenario, place, parameter) in FAILS {
        let entry = path(name);
        let (jobs, text) = run(&entry, "tlc");
        if skip_tlc(&jobs, &text, test) {
            return;
        }
        let jobs = jobs.unwrap_or_else(|| panic!("{entry}: {text}"));
        for job in of_scenario(&jobs, scenario, &entry) {
            assert_eq!(job.actual, "ToolError", "{entry}: {jobs:#?}");
            assert!(
                is_range_error(&job.error, place, parameter),
                "{entry}: {}",
                job.error
            );
        }
    }
    for (name, scenario, states) in HOLDS {
        let entry = path(name);
        let jobs = jobs(&entry, "tlc");
        for job in of_scenario(&jobs, scenario, &entry) {
            assert_eq!(
                (job.actual.as_str(), job.states),
                ("Holds", Some(states)),
                "{entry}: {jobs:#?}"
            );
        }
    }
}
