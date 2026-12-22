use super::*;
use crate::support;
use std::time::Duration;
use talia::{explore, symbolic};

const FOLDER: &str = "fair_patterns";

const PATTERN_CELLS: [(&str, Actual); 10] = [
    ("weak_all_still", Actual::Holds),
    ("weak_skip_still", Actual::Counterexample),
    ("weak_all_toggle", Actual::Holds),
    ("weak_skip_toggle", Actual::Holds),
    ("weak_unfair", Actual::Counterexample),
    ("strong_all_still", Actual::Holds),
    ("strong_skip_still", Actual::Counterexample),
    ("strong_all_toggle", Actual::Holds),
    ("strong_skip_toggle", Actual::Counterexample),
    ("strong_unfair", Actual::Counterexample),
];

const INDEXED_CELLS: [(&str, Actual); 4] = [
    ("weak_all", Actual::Holds),
    ("weak_skip", Actual::Counterexample),
    ("strong_all", Actual::Holds),
    ("strong_skip", Actual::Counterexample),
];

fn value(state: &BTreeMap<String, String>, path: &str) -> String {
    if let Some(value) = state.get(path) {
        return value.clone();
    }
    let (parent, key) = path
        .strip_suffix(']')
        .and_then(|rest| rest.rsplit_once('['))
        .unwrap_or_else(|| panic!("no {path} in {state:#?}"));
    let parent = value(state, parent);
    let mut depth = 0;
    let mut entry_start = 1;
    let inner = &parent[..parent.len() - 1];
    for (position, character) in inner.char_indices() {
        match character {
            '{' => depth += 1,
            '}' => depth -= 1,
            ',' if depth == 1 => {
                if let Some(found) = entry(&inner[entry_start..position], key) {
                    return found;
                }
                entry_start = position + 1;
            }
            _ => {}
        }
    }
    entry(&inner[entry_start..], key).unwrap_or_else(|| panic!("no {path} in {state:#?}"))
}

fn entry(text: &str, key: &str) -> Option<String> {
    let (found, value) = text.split_once(':')?;
    (found.trim() == key).then(|| value.trim().to_string())
}

type LassoPaths<'a> = (&'a str, &'a str, &'a [&'a str]);

fn real_lasso(engine: &str, spec: &str, (skipped, cg, done): LassoPaths<'_>, trace: &Trace) {
    let states = states(trace);
    let start = match trace.end.as_ref() {
        Some(TraceEnd::Stuttering { step }) | Some(TraceEnd::Loop { step }) => *step,
        None => panic!("{engine} {spec}: a counterexample without a loop: {trace:#?}"),
    };
    let on_loop = &states[start..];
    let unfair = spec.ends_with("unfair");
    let path = if unfair { "w[1]" } else { skipped };
    assert!(
        on_loop.iter().all(|state| value(state, path) == "0"),
        "{engine} {spec}: {path} changes on the loop: {trace:#?}"
    );
    assert!(
        on_loop.iter().any(|state| value(state, cg) == "1"),
        "{engine} {spec}: t is not enabled on the loop: {trace:#?}"
    );
    if unfair {
        return;
    }
    for path in done {
        assert!(
            on_loop.iter().all(|state| value(state, path) == "1"),
            "{engine} {spec}: the fair move at {path} is not taken: {trace:#?}"
        );
    }
    if spec.ends_with("toggle") {
        assert!(
            on_loop.iter().any(|state| value(state, cg) == "0"),
            "{engine} {spec}: the fair toggle is not taken on the loop: {trace:#?}"
        );
    }
}

fn cells(
    test: &str,
    (model, files): (&str, &[&str]),
    table: &[(&str, Actual)],
    lasso: LassoPaths<'_>,
    length: usize,
) {
    let checked = load(FOLDER, files, model);
    let mut compilation = backend::compile(&checked, "Model").unwrap();
    compilation
        .artifacts
        .jobs
        .retain(|job| job.kind == "refinement" || job.kind == "refinement_fairness");
    assert_eq!(
        compilation.artifacts.jobs.len(),
        2 * table.len(),
        "{model}: {:#?}",
        compilation.artifacts.jobs
    );
    let expected = |report: &JobReport| {
        if report.kind == "refinement" {
            return Actual::Holds;
        }
        table
            .iter()
            .find(|(spec, _)| *spec == report.spec)
            .unwrap_or_else(|| panic!("{model}: no cell for spec {}", report.spec))
            .1
            .clone()
    };
    let verify = |engine: &str, reports: &[JobReport]| {
        assert_eq!(reports.len(), 2 * table.len(), "{engine}: {reports:#?}");
        for job in reports {
            let mut want = expected(job);
            if engine == "z3" && want == Actual::Holds {
                want = Actual::BoundedHolds;
            }
            assert_eq!(
                job.actual, want,
                "{model} {engine} {} {}: {job:#?}",
                job.spec, job.property
            );
            if want == Actual::Counterexample {
                let trace = job.trace.as_ref().expect("a counterexample trace");
                real_lasso(engine, &job.spec, lasso, trace);
            }
        }
    };
    let jobs = &compilation.artifacts.jobs;
    verify(
        "native",
        &explore::check(&compilation.source, &checked, jobs).jobs,
    );
    if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        let report = talia::trace::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(120),
            false,
        )
        .unwrap();
        verify("tlc", &report.jobs);
    }
    if !support::skip_without("Z3", symbolic::solver::discover().is_ok(), test) {
        let report = symbolic::check(
            &compilation.source,
            &checked,
            jobs,
            length,
            Duration::from_secs(120),
            symbolic::DEFAULT_MEMORY_LIMIT_MB,
            None,
        );
        verify("z3", &report.jobs);
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn indexed_tuple_pattern_fair_values_agree_on_native_tlc_and_z3() {
        cells(
            "indexed_tuple_pattern_fair_values_agree_on_native_tlc_and_z3",
            ("model_indexed.tal", &["abs_two.tal", "model_indexed.tal"]),
            &INDEXED_CELLS,
            (
                "w[2][3]",
                "cg[2]",
                &["w[1][1]", "w[1][2]", "w[1][3]", "w[2][1]", "w[2][2]"],
            ),
            7,
        );
    }

    #[test]
    fn tuple_pattern_fair_values_agree_on_native_tlc_and_z3() {
        for name in ["two", "three", "deep"] {
            let model = format!("model_{name}.tal");
            let abstract_file = format!("abs_{name}.tal");
            cells(
                "tuple_pattern_fair_values_agree_on_native_tlc_and_z3",
                (&model, &[abstract_file.as_str(), model.as_str()]),
                &PATTERN_CELLS,
                ("w[3]", "cg", &["w[1]", "w[2]"]),
                8,
            );
        }
    }

    #[test]
    fn an_index_named_like_an_abstract_parameter_keeps_the_verdicts() {
        cells(
            "an_index_named_like_an_abstract_parameter_keeps_the_verdicts",
            (
                "model_indexed_i.tal",
                &["abs_two.tal", "model_indexed_i.tal"],
            ),
            &INDEXED_CELLS,
            (
                "w[2][3]",
                "cg[2]",
                &["w[1][1]", "w[1][2]", "w[1][3]", "w[2][1]", "w[2][2]"],
            ),
            7,
        );
    }
}
