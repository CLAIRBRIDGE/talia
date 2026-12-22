use super::*;

#[test]
fn tlc_model_larger_than_its_minimum_budget_stops_cleanly() {
    let _guard = engine_lock();
    if support::skip_without(
        "TLC",
        trace::discover().is_ok(),
        "tlc_model_larger_than_its_minimum_budget_stops_cleanly",
    ) {
        return;
    }
    clean_report(&run("tlc", "256", &[]), "tlc");
}
