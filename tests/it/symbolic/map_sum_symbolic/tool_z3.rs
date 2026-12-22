use super::*;

#[test]
fn z3_sum_agrees_with_native_on_finite_variable_keys() {
    if available(false) {
        agreement(FINITE, false);
    }
}

#[test]
fn z3_sum_reports_unsupported_string_state() {
    if available(false) {
        unsupported_string_state(false, "values has type Map(String, Int)");
    }
}

#[test]
fn z3_sum_missing_keys_are_located_errors() {
    if available(false) {
        missing_keys(false);
    }
}

#[test]
fn z3_sum_without_finite_key_bound_is_a_located_check_error() {
    if !available(false) {
        return;
    }
    let (checked, compiled) = compile(
        "state values: Map(Int, Int)\nstate keys: Set(Int)\ninit { values = {0: 7}\nkeys = {0} }\nstep { next {} }\ninvariant sum { map.sum_on(values, keys) == 7 }\nspec main {}",
    );
    let report = z3(&checked, &compiled);
    let error = report
        .jobs
        .iter()
        .filter_map(|job| job.error.as_deref())
        .find(|error| error.contains("map.sum_on on Z3 requires a sound finite bound on keys"))
        .unwrap_or_else(|| panic!("expected finite-bound diagnostic: {report:#?}"));
    assert!(error.contains("map-sum-symbolic.tal:"), "{error}");
    assert!(error.contains("element type is not finite"), "{error}");
}

#[test]
fn z3_sum_deduplicates_noninjective_images_and_ignores_unselected_keys() {
    if !available(false) {
        return;
    }
    agreement(
        r#"
state n: 0..1
state values: Map(Int, Int)
init {
  n = 0
  values = {0: -2}
}
step { next { n' = 1 } }
invariant sum {
  map.sum_on(values, {i * 0 for i in 0..1}) == -2 &&
  map.sum_on(values, {i in 0..1 | i == 0}) == -2 &&
  (if n == 0 { True } else { map.sum_on(values, {}) == 0 })
}
spec main {}
"#,
        false,
    );
}
