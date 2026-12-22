//! The obligation table on native, TLC and Z3 (tests/README.md, "Run-time
//! error tests"). Each row of `errors/table.txt`: the engine gives the answer
//! of its cell for the job of the row.

use crate::support;

#[test]
fn runtime_errors_have_their_answer_on_each_engine() {
    let test = "runtime_errors_have_their_answer_on_each_engine";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
        || support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
    {
        return;
    }
    super::run_table(test, &["native", "tlc", "symbolic"]);
}
