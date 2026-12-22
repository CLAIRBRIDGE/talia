use super::*;

#[test]
fn instance_and_root_assumes_have_the_result_class_of_native_on_apalache() {
    if support::skip_without(
        "Apalache",
        talia::trace::discover_apalache().is_ok(),
        "instance_and_root_assumes_have_the_result_class_of_native_on_apalache",
    ) {
        return;
    }
    let holds = path("plain/holds");
    let held = jobs(&holds, "apalache");
    assert!(
        held.iter().all(|job| job.actual == "BoundedHolds"),
        "{holds}: {held:#?}"
    );
    for entry in [
        ROOT_FALSE.to_string(),
        path("plain/fails"),
        path("plain/fails_allow_deadlock"),
        path("indexed/fails"),
    ] {
        let jobs = jobs(&entry, "apalache");
        assert!(!jobs.is_empty(), "{entry}");
        for job in &jobs {
            assert_eq!(job.actual, "ToolError", "{entry}: {jobs:#?}");
            assert!(
                job.error.contains("assumption is false"),
                "{entry}: {}",
                job.error
            );
        }
    }
}
