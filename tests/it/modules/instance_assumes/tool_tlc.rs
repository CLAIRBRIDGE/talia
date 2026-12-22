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
fn instance_assumes_on_tlc_keep_true_counts_and_name_both_places_when_false() {
    let test = "instance_assumes_on_tlc_keep_true_counts_and_name_both_places_when_false";
    for (name, scenario, states) in HOLDS {
        let entry = path(name);
        let (jobs, text) = run(&entry, "tlc");
        if skip_tlc(&jobs, &text, test) {
            return;
        }
        let jobs = jobs.unwrap_or_else(|| panic!("{entry}: {text}"));
        for job in of_scenario(&jobs, scenario, &entry) {
            assert_eq!(
                (job.actual.as_str(), job.states),
                ("Holds", Some(states)),
                "{entry}: {jobs:#?}"
            );
        }
    }
    for (name, scenario, end) in FAILS {
        let entry = path(name);
        let tlc = jobs(&entry, "tlc");
        let native = jobs(&entry, "native");
        let expected = of_scenario(&native, scenario, &entry)[0].error.clone();
        let end = places(end);
        assert!(
            expected.ends_with(&format!(": assumption is false; {end}")),
            "{entry}: {expected}"
        );
        for job in of_scenario(&tlc, scenario, &entry) {
            assert_eq!(job.actual, "ToolError", "{entry}: {tlc:#?}");
            assert_eq!(job.error, expected, "{entry}");
        }
    }
}

#[test]
fn a_false_root_assume_is_a_tool_error_on_tlc() {
    let (jobs, text) = run(ROOT_FALSE, "tlc");
    if skip_tlc(&jobs, &text, "a_false_root_assume_is_a_tool_error_on_tlc") {
        return;
    }
    let jobs = jobs.unwrap_or_else(|| panic!("{text}"));
    assert_eq!(jobs.len(), 1, "{jobs:#?}");
    assert_eq!(jobs[0].actual, "ToolError", "{jobs:#?}");
    assert!(jobs[0].error.contains("is false"), "{jobs:#?}");
}

#[test]
fn a_false_root_assume_gives_each_job_the_text_of_native_on_tlc() {
    let entry = "tests/fixtures/contracts/false_assumption_jobs.tal";
    let (tlc, text) = run(entry, "tlc");
    if skip_tlc(
        &tlc,
        &text,
        "a_false_root_assume_gives_each_job_the_text_of_native_on_tlc",
    ) {
        return;
    }
    let tlc = tlc.unwrap_or_else(|| panic!("{entry}: {text}"));
    let native = jobs(entry, "native");
    let failing = of_scenario(&native, "bad", entry);
    let error = &failing[0].error;
    assert!(
        error.starts_with(&format!("Talia {entry}:6:")) && error.ends_with(": assumption is false"),
        "{native:#?}"
    );
    let bad = of_scenario(&tlc, "bad", entry);
    assert_eq!(bad.len(), failing.len(), "{tlc:#?}");
    assert!(bad.len() >= 3, "{tlc:#?}");
    for job in bad {
        assert_eq!(job.actual, "ToolError", "{tlc:#?}");
        assert_eq!(&job.error, error, "{tlc:#?}");
    }
    let good = of_scenario(&tlc, "good", entry);
    let expected = of_scenario(&native, "good", entry);
    assert_eq!(good.len(), expected.len(), "{tlc:#?}");
    for (job, native) in good.iter().zip(expected) {
        assert_eq!(job.actual, native.actual, "{tlc:#?}");
        assert_ne!(job.actual, "ToolError", "{tlc:#?}");
        if job.actual == "Holds" {
            assert_eq!(job.states, native.states, "{tlc:#?}");
        }
    }
}
