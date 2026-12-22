use super::wrong_rows;
use crate::support;

#[test]
fn computed_repeated_keys_are_a_located_error_on_z3() {
    let test = "computed_repeated_keys_are_a_located_error_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let arguments = ["--engine", "symbolic", "--length", "3"];
    let wrong = wrong_rows("z3", &arguments, "BoundedHolds");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
