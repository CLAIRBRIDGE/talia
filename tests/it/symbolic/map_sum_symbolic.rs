use crate::support;

use std::time::Duration;
use talia::{backend, check, explore, parser, symbolic, trace};

const FINITE: &str = r#"
const domain = {-1, 0, 1}
state values[domain]: Int
state n: 0..1
state keys: Set(-1..1)
state dynamic: Map(-1..1, Int)
init {
  values = {-1: -3, 0: 2, 1: 7}
  n = 0
  keys = {-1, 0}
  dynamic = {-1: -2, 1: 3}
}
step {
  next {
    n' = 1
    keys' = {}
  }
}
invariant sums {
  map.sum_on(values, {}) == 0 &&
  map.sum_on(dynamic, dynamic.keys) == 1 &&
  map.sum_on(values, {i in 0..1 | i < set.size({key in domain | key in keys})}) == (if n == 0 { 9 } else { 0 }) &&
  map.sum_on(values, values.keys) == 6 &&
  map.sum_on(values, keys) == (if n == 0 { -1 } else { 0 }) &&
  map.sum_on(values, {n, 1}) == (if n == 0 { 9 } else { 7 }) &&
  map.sum_on(values, {i in 0..1 | i <= n}) == (if n == 0 { 2 } else { 9 }) &&
  map.sum_on(values, {i in -1..1 | i <= n}) == (if n == 0 { -1 } else { 6 }) &&
  (if n <= 1 { True } else { map.sum_on(values, {99}) == 0 })
}
reach changed { n == 1 && map.sum_on(values, keys) == 0 }
spec main {}
"#;

fn compile(source: &str) -> (check::Checked, backend::Compilation) {
    let checked = check::check(parser::parse("map-sum-symbolic.tal", source).unwrap()).unwrap();
    let compiled = backend::compile(&checked, "Model").unwrap();
    (checked, compiled)
}

fn z3(checked: &check::Checked, compiled: &backend::Compilation) -> trace::Report {
    symbolic::check(
        &compiled.source,
        checked,
        &compiled.artifacts.jobs,
        2,
        Duration::from_secs(30),
        512,
        None,
    )
}

fn apalache(checked: &check::Checked) -> trace::Report {
    let compiled = backend::compile_apalache(checked, "Model", Some(2)).unwrap();
    trace::check_apalache(&compiled.artifacts, checked, 2, Duration::from_secs(60)).unwrap()
}

fn available(apalache: bool) -> bool {
    !support::skip_without(
        if apalache { "Apalache" } else { "Z3" },
        if apalache {
            trace::discover_apalache().is_ok()
        } else {
            symbolic::solver::discover().is_ok()
        },
        "map_sum_symbolic",
    )
}

fn agreement(source: &str, use_apalache: bool) {
    let (checked, compiled) = compile(source);
    let native = explore::check(&compiled.source, &checked, &compiled.artifacts.jobs);
    let bounded = if use_apalache {
        apalache(&checked)
    } else {
        z3(&checked, &compiled)
    };
    assert!(!native.jobs.is_empty());
    assert_eq!(native.jobs.len(), bounded.jobs.len());
    for (native, bounded) in native.jobs.iter().zip(&bounded.jobs) {
        assert!(native.matched, "{native:#?}");
        assert_eq!(native.property, bounded.property);
        let expected = match native.actual {
            trace::Actual::Holds => trace::Actual::BoundedHolds,
            trace::Actual::Witness => trace::Actual::Witness,
            _ => panic!("unexpected native result: {native:#?}"),
        };
        assert_eq!(
            bounded.actual, expected,
            "{}: {:?}",
            bounded.property, bounded.error
        );
    }
}

fn unsupported_string_state(use_apalache: bool, diagnostic: &str) {
    let (checked, compiled) = compile(include_str!("../../fixtures/parity/native-map-sum.tal"));
    let native = explore::check(&compiled.source, &checked, &compiled.artifacts.jobs);
    assert!(native.jobs.iter().all(|job| job.matched), "{native:#?}");
    let bounded = if use_apalache {
        apalache(&checked)
    } else {
        z3(&checked, &compiled)
    };
    let structural = bounded
        .jobs
        .iter()
        .find(|job| job.kind == "structural")
        .unwrap();
    assert_eq!(
        structural.actual,
        trace::Actual::ToolError,
        "{structural:#?}"
    );
    assert!(
        structural.error.as_deref().unwrap().contains(diagnostic),
        "{structural:#?}"
    );
}

fn missing_keys(use_apalache: bool) {
    for source in [
        "state total: Int\ninit { total = map.sum_on({0: 7}, {1}) }\nstep { next {} }\nspec main {}",
        "state total: Int\ninit { total = 0 }\nstep { next { total' = map.sum_on({0: total}, {1}) } }\nspec main {}",
        "state values: Map(Int, Int)\ninit { values = {0: 7} }\nstep { next {} }\ninvariant bad { map.sum_on(values, {0, 1}) == 7 }\nspec main {}",
    ] {
        let (checked, compiled) = compile(source);
        let native = explore::check(&compiled.source, &checked, &compiled.artifacts.jobs);
        let bounded = if use_apalache {
            apalache(&checked)
        } else {
            z3(&checked, &compiled)
        };
        for report in [&native, &bounded] {
            let error = report
                .jobs
                .iter()
                .find(|job| job.actual == trace::Actual::ToolError)
                .unwrap_or_else(|| panic!("expected missing-key error: {report:#?}"));
            let message = error.error.as_deref().unwrap();
            assert!(message.contains("map-sum-symbolic.tal:"), "{message}");
            assert!(message.contains("map lookup key is absent"), "{message}");
        }
    }
}

mod tool_apalache;
mod tool_z3;
