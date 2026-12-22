use super::*;
use serde_json::Value;

pub(super) const FALSE_AT_THREE: &str = "tests/fixtures/symbolic/false_at_three.tal";
pub(super) const INDUCTION: &str = "tests/fixtures/symbolic/induction.tal";
pub(super) const COUNTER: &str = "tests/fixtures/certificate/counter.tal";

pub(super) fn talia_check(path: &str, arguments: &[&str]) -> (Option<i32>, Value, String) {
    talia_check_with(path, arguments, &[])
}

pub(super) fn talia_check_inductive_parity(
    path: &str,
    property: &str,
) -> (Option<i32>, Value, String) {
    talia_check(
        path,
        &[
            "--engine",
            "parity-symbolic",
            "--memory-limit",
            "4096",
            "--inductive",
            property,
        ],
    )
}

pub(super) fn talia_check_with(
    path: &str,
    arguments: &[&str],
    environment: &[(&str, &str)],
) -> (Option<i32>, Value, String) {
    let run = |json: bool| {
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .envs(environment.iter().copied())
            .args(["check", path, "--timeout", "120"])
            .args(arguments)
            .args(if json { &["--json"][..] } else { &[][..] })
            .output()
            .unwrap()
    };
    let output = run(true);
    let report = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{path} {arguments:?}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let human = run(false);
    assert_eq!(human.status.code(), output.status.code());
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&human.stdout),
        String::from_utf8_lossy(&human.stderr)
    );
    (output.status.code(), report, text)
}

pub(super) fn job<'a>(report: &'a Value, property: &str, engine: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property && job["engine"] == engine)
        .unwrap_or_else(|| panic!("no {engine} job {property}: {report:#}"))
}

pub(super) fn state_value(job: &Value, index: usize, variable: &str) -> Value {
    job["trace"]["steps"].as_array().unwrap()[..=index]
        .iter()
        .flat_map(|step| step["changes"].as_array().unwrap())
        .rfind(|change| change["path"] == variable)
        .map(|change| change["after"].clone())
        .unwrap_or_else(|| panic!("no {variable} in state {index}: {job:#}"))
}

pub(super) fn assert_replayed_cti(job: &Value) {
    assert_eq!(job["actual"], "NotInductive", "{job:#}");
    assert_eq!(
        job["trace"]["steps"].as_array().unwrap().len(),
        2,
        "{job:#}"
    );
    assert_eq!(
        job["trace"]["steps"][0]["action"]["name"], "induction pre-state",
        "{job:#}"
    );
    assert_eq!(job["replay"]["checked"], true, "{job:#}");
    assert!(job["replay"]["fault"].is_null(), "{job:#}");
}

#[test]
fn apalache_inductive_gives_the_class_of_each_invariant() {
    if support::skip_without(
        "Apalache",
        apalache().is_some(),
        "apalache_inductive_gives_the_class_of_each_invariant",
    ) {
        return;
    }
    for (path, property, variable, action) in [
        (FALSE_AT_THREE, "below_three", "n", "inc"),
        (
            INDUCTION,
            "true_but_not_inductive",
            "count",
            "unreachable_step",
        ),
        (COUNTER, "small", "x", "up"),
    ] {
        let (code, report, text) =
            talia_check(path, &["--engine", "apalache", "--inductive", property]);
        assert_eq!(code, Some(1), "{path} {property}: {text}");
        let apalache = job(&report, property, "apalache");
        assert_replayed_cti(apalache);
        assert_eq!(state_value(apalache, 0, variable), 2, "{apalache:#}");
        assert_eq!(state_value(apalache, 1, variable), 3, "{apalache:#}");
        assert_eq!(apalache["trace"]["steps"][1]["action"]["name"], action);
        assert!(
            !text.contains("inductive: proved"),
            "{path} {property}: {text}"
        );
        assert!(
            text.contains(&format!("trace replayed: state 0 holds {property}")),
            "{text}"
        );
    }

    let (code, report, text) = talia_check(
        INDUCTION,
        &["--engine", "apalache", "--inductive", "strengthened"],
    );
    assert_eq!(code, Some(0), "{text}");
    let proved = job(&report, "strengthened", "apalache");
    assert_eq!(proved["actual"], "InductiveHolds", "{proved:#}");
    assert_eq!(proved["matched"], true, "{proved:#}");
    assert!(proved["trace"].is_null(), "{proved:#}");

    let (code, report, text) = talia_check(
        INDUCTION,
        &["--engine", "apalache", "--inductive", "false_at_init"],
    );
    assert_eq!(code, Some(1), "{text}");
    let base = job(&report, "false_at_init", "apalache");
    assert_eq!(base["actual"], "Counterexample", "{base:#}");
    assert_eq!(
        base["trace"]["steps"].as_array().unwrap().len(),
        1,
        "{base:#}"
    );
    assert_eq!(base["replay"]["checked"], true, "{base:#}");
}

#[test]
fn false_at_three_has_a_counterexample_and_a_z3_counterexample_to_induction() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "false_at_three_has_a_counterexample_and_a_z3_counterexample_to_induction",
    ) {
        return;
    }
    let (code, report, text) = talia_check(FALSE_AT_THREE, &["--engine", "native"]);
    assert_eq!(code, Some(0), "{text}");
    let native = job(&report, "below_three", "native");
    assert_eq!(native["actual"], "Counterexample", "{native:#}");
    assert_eq!(native["matched"], true, "{native:#}");
    assert_eq!(native["trace"]["steps"].as_array().unwrap().len(), 4);
    assert_eq!(native["replay"]["checked"], true, "{native:#}");
    assert!(native["replay"]["fault"].is_null(), "{native:#}");

    let (code, report, text) = talia_check(
        FALSE_AT_THREE,
        &["--engine", "symbolic", "--inductive", "below_three"],
    );
    assert_eq!(code, Some(1), "{text}");
    assert_replayed_cti(job(&report, "below_three", "symbolic"));
    for line in [
        "0 induction pre-state",
        "n: 2 → 3",
        "trace replayed: state 0 holds below_three, 1 step is a step of the model, and the last state breaks below_three",
    ] {
        assert!(text.contains(line), "{line}: {text}");
    }
}

#[test]
fn parity_symbolic_inductive_agrees_on_each_invariant() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "parity_symbolic_inductive_agrees_on_each_invariant",
    ) || support::skip_without(
        "Apalache",
        apalache().is_some(),
        "parity_symbolic_inductive_agrees_on_each_invariant",
    ) {
        return;
    }
    for (path, property, class, code) in [
        (INDUCTION, "strengthened", "InductiveHolds", 0),
        (INDUCTION, "true_but_not_inductive", "NotInductive", 1),
        (INDUCTION, "false_at_init", "Counterexample", 1),
        (FALSE_AT_THREE, "below_three", "NotInductive", 1),
        (COUNTER, "small", "NotInductive", 1),
    ] {
        let (exit, report, text) = talia_check_inductive_parity(path, property);
        assert_eq!(exit, Some(code), "{path} {property}: {text}");
        for engine in ["symbolic", "apalache"] {
            let side = job(&report, property, engine);
            assert_eq!(side["actual"], class, "{path} {property}: {side:#}");
            if class != "InductiveHolds" {
                assert_eq!(side["replay"]["checked"], true, "{side:#}");
            }
        }
        assert_eq!(report["comparison"]["definite_count"], 1, "{report:#}");
    }
}

#[test]
fn apalache_inductive_proves_what_z3_proves() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "apalache_inductive_proves_what_z3_proves",
    ) || support::skip_without(
        "Apalache",
        apalache().is_some(),
        "apalache_inductive_proves_what_z3_proves",
    ) {
        return;
    }
    let source = include_str!("../../../fixtures/symbolic/induction.tal");
    let (checked, mut native) = compile_texts(&[("induction.tal", source)]);
    native
        .artifacts
        .jobs
        .retain(|job| job.property == "strengthened");
    let native_report = symbolic::check_inductive(
        &native.source,
        &checked,
        &native.artifacts.jobs,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    let apalache_report = trace::check_apalache_inductive(
        &checked,
        &native.artifacts.jobs,
        |mut jobs| {
            jobs.retain(|job| job.property == "strengthened");
            Ok(jobs)
        },
        Duration::from_secs(60),
        talia::memory::JvmBudget {
            total_mb: 4096,
            heap_mb: 2048,
            direct_mb: 2048,
        },
    )
    .unwrap();

    assert_eq!(native_report.jobs[0].actual, trace::Actual::InductiveHolds);
    assert_eq!(apalache_report.jobs.len(), 1);
    let proved = &apalache_report.jobs[0];
    assert_eq!(proved.actual, trace::Actual::InductiveHolds, "{proved:?}");
    assert!(proved.matched);
    assert_eq!(proved.engine, "apalache");
    assert_eq!(proved.error, None);
    let (matched, _) = trace::compare_symbolic_apalache(&native_report, &apalache_report);
    assert!(matched);
}
