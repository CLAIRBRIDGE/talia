use super::*;

#[test]
fn apalache_model_larger_than_its_minimum_budget_stops_cleanly() {
    let _guard = engine_lock();
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "apalache_model_larger_than_its_minimum_budget_stops_cleanly",
    ) {
        return;
    }
    clean_report(&run("apalache", "2048", &["--length", "18"]), "apalache");
}

#[test]
fn both_symbolic_run_reports_both_budgeted_engine_slots() {
    let _guard = engine_lock();
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "both_symbolic_run_reports_both_budgeted_engine_slots",
    ) || support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "both_symbolic_run_reports_both_budgeted_engine_slots",
    ) {
        return;
    }
    let output = run("parity-symbolic", "4096", &["--length", "4"]);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(matches!(output.status.code(), Some(0 | 1)), "{text}");
    assert!(text.contains("\"engine\":\"symbolic\""), "{text}");
    assert!(text.contains("\"engine\":\"apalache\""), "{text}");
}
