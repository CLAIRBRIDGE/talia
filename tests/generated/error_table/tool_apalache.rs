//! The obligation table on Apalache (a few seconds per row, so behind
//! `--ignored`: `scripts/testing/generated_tests.sh 0 0 runtime_errors_on_apalache`).

use crate::support;

#[test]
#[ignore]
fn runtime_errors_on_apalache() {
    let test = "runtime_errors_on_apalache";
    if support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test) {
        return;
    }
    super::run_table(test, &["native", "apalache"]);
}
