use super::*;

const TLC: [&str; 4] = ["--workers", "1", "--memory-limit", "1024"];

fn tlc_available(test: &str) -> bool {
    !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
}

#[test]
fn a_mapped_step_invariant_holds_and_fails_on_tlc() {
    if !tlc_available("a_mapped_step_invariant_holds_and_fails_on_tlc") {
        return;
    }
    let report = check("holds.tal", "tlc", &TLC);
    assert_eq!(actual(&report, "a.by_one", "tlc"), "Holds", "{report:#}");
    assert_eq!(job(&report, "a.by_one", "tlc")["states"], 4, "{report:#}");
    assert_eq!(actual(&report, "a", "tlc"), "Holds", "{report:#}");
    assert_jump_trace(&check("fails.tal", "tlc", &TLC), "tlc");
    assert_plain(&check("plain.tal", "tlc", &TLC), "tlc", "Holds");
}

#[test]
fn a_mapped_step_invariant_agrees_under_parity() {
    if !tlc_available("a_mapped_step_invariant_agrees_under_parity") {
        return;
    }
    for (file, property, expected) in [
        ("holds.tal", "a.by_one", "Holds"),
        ("fails.tal", "a.by_one", "Counterexample"),
        ("frame.tal", "a.by_one", "Holds"),
        ("plain.tal", "by_one", "Counterexample"),
    ] {
        let report = check(file, "parity", &TLC);
        for engine in ["native", "tlc"] {
            assert_eq!(actual(&report, property, engine), expected, "{report:#}");
        }
        for job in report["jobs"].as_array().unwrap() {
            assert_eq!(job["matched"], true, "{file}: {job:#}");
        }
    }
}
