use super::*;

#[test]
fn native_tlc_apalache_and_z3_agree_when_the_tools_are_available() {
    let native = run("native", &[]);
    assert!(native.status.success(), "{}", text(&native));
    let native: Value = serde_json::from_slice(&native.stdout).unwrap();
    assert!(
        native["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .all(|job| job["actual"] == "Holds")
    );

    let test = "native_tlc_apalache_and_z3_agree_when_the_tools_are_available";
    let both = run("parity", &["--timeout", "60"]);
    let both_text = text(&both);
    if !crate::support::skip_when_denied(
        !both.status.success()
            && (both_text.contains("TLC jar not found")
                || both_text.contains("cannot run Java/TLC")
                || both_text.contains("Listen failed on port")
                || both_text.contains("Operation not permitted")),
        &format!("{test} (TLC part)"),
        "TLC unavailable in this environment",
    ) {
        assert!(both.status.success(), "{both_text}");
        let report: Value = serde_json::from_slice(&both.stdout).unwrap();
        assert_eq!(
            report["comparison"]["engines_disagree_count"], 0,
            "{both_text}"
        );
    }

    if !crate::support::skip_without(
        "Z3",
        talia::symbolic::solver::discover().is_ok(),
        &format!("{test} (Z3 part)"),
    ) {
        let symbolic = run("symbolic", &["--length", "3"]);
        let symbolic_text = text(&symbolic);
        assert!(symbolic.status.success(), "{symbolic_text}");
        assert!(symbolic_text.contains("\"actual\":\"BoundedHolds\""));
    }

    if !crate::support::skip_without(
        "Apalache",
        talia::trace::discover_apalache().is_ok(),
        &format!("{test} (Apalache part)"),
    ) {
        let apalache = run("apalache", &["--length", "3", "--timeout", "60"]);
        let apalache_text = text(&apalache);
        assert!(apalache.status.success(), "{apalache_text}");
        assert!(apalache_text.contains("\"actual\":\"BoundedHolds\""));
    }
}
