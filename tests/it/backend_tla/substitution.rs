use talia::{
    backend, check, explore, modules,
    trace::{Actual, JobReport},
};

mod tool_tlc;
mod tool_z3;

const FOLDER: &str = "tests/self/substitution";

pub(super) type Row = (&'static str, &'static str, Actual);

pub(super) type Case = (&'static str, &'static [Row], u64);

const HOLDS: Actual = Actual::Holds;
const FAILS: Actual = Actual::Counterexample;

pub(super) const CASES: &[Case] = &[
    (
        "call_under_binder",
        &[
            ("main", "ok", HOLDS),
            ("main", "ok_state", HOLDS),
            ("main", "bad", FAILS),
        ],
        2,
    ),
    (
        "swapped_params",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        2,
    ),
    (
        "update_twice",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        3,
    ),
    (
        "lambda_names",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        3,
    ),
    (
        "shadowed_names",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        2,
    ),
    (
        "generated_lookalikes",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        3,
    ),
    (
        "enabled_in_argument",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        4,
    ),
    (
        "recursive_quantifier",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        2,
    ),
    (
        "recursive_quantifier_parity",
        &[
            ("even", "yes", HOLDS),
            ("even", "no", FAILS),
            ("odd", "yes", FAILS),
            ("odd", "no", HOLDS),
        ],
        2,
    ),
    (
        "recursive_fold",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        2,
    ),
    (
        "recursive_callback_kept",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        2,
    ),
    (
        "lambda_two_fns",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        2,
    ),
    (
        "lambda_in_lambda",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        2,
    ),
];

pub(super) const RECURSIVE_LAMBDAS: &[Case] = &[
    (
        "recursive_lambda",
        &[
            ("main", "ok", HOLDS),
            ("main", "ok_constant", HOLDS),
            ("main", "bad", FAILS),
        ],
        2,
    ),
    (
        "recursive_lambda_scaled",
        &[("main", "is15", HOLDS), ("main", "is5", FAILS)],
        2,
    ),
    (
        "recursive_lambda_binder",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        2,
    ),
    (
        "recursive_lambda_pattern",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        2,
    ),
    (
        "recursive_lambda_nested",
        &[("main", "ok", HOLDS), ("main", "bad", FAILS)],
        2,
    ),
];

pub(super) const ENUMS: &[Row] = &[
    ("main", "kept", HOLDS),
    ("main", "no_f", FAILS),
    ("plain", "kept", HOLDS),
    ("plain", "no_f", FAILS),
];

pub(super) fn compile(model: &str) -> (check::Checked, backend::Compilation) {
    let file = format!("{model}.tal");
    let source = std::fs::read_to_string(format!("{FOLDER}/{file}")).unwrap();
    let provider =
        modules::FileMapProvider::new(std::collections::BTreeMap::from([(file.clone(), source)]))
            .unwrap();
    let loaded = modules::load(&provider, &file).unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

pub(super) fn select<'a>(
    model: &str,
    engine: &str,
    reports: &'a [JobReport],
    rows: &[Row],
) -> Vec<&'a JobReport> {
    rows.iter()
        .map(|(spec, property, verdict)| {
            let found = reports
                .iter()
                .filter(|job| job.spec == *spec && job.property == *property)
                .collect::<Vec<_>>();
            assert_eq!(
                found.len(),
                1,
                "{model} {engine} {spec} {property}: {reports:#?}"
            );
            let mut want = verdict.clone();
            if engine == "z3" && want == Actual::Holds {
                want = Actual::BoundedHolds;
            }
            assert_eq!(
                found[0].actual, want,
                "{model} {engine} {spec} {property}: {:#?}",
                found[0]
            );
            found[0]
        })
        .collect()
}

pub(super) fn native(model: &str) -> Vec<JobReport> {
    let (checked, compilation) = compile(model);
    explore::check(&compilation.source, &checked, &compilation.artifacts.jobs).jobs
}

#[test]
fn native_verdicts_and_states_of_the_substitution_models() {
    for (model, rows, states) in CASES {
        let reports = native(model);
        for (row, job) in rows.iter().zip(select(model, "native", &reports, rows)) {
            if row.2 == Actual::Holds {
                assert_eq!(job.states, Some(*states), "{model} {}: {job:#?}", row.1);
            }
        }
    }
    let reports = native("enum_value_names");
    let jobs = select("enum_value_names", "native", &reports, ENUMS);
    assert_eq!((jobs[0].states, jobs[2].states), (Some(2), Some(4)));
}

#[test]
fn native_lambda_reads_the_binding_of_the_call_that_made_it() {
    let disabled = explore::DisabledOptimizations {
        memo: true,
        invariant_memo: true,
        check_skip: true,
        operand_fusion: true,
        constructor_cache: true,
        intern_front: true,
        guard_cache: true,
        ..Default::default()
    };
    for (model, rows, states) in RECURSIVE_LAMBDAS.iter().chain(CASES) {
        let (checked, compilation) = compile(model);
        let jobs = &compilation.artifacts.jobs;
        let options = explore::Options {
            disabled_optimizations: disabled,
            ..Default::default()
        };
        let plain =
            explore::check_with_options(&compilation.source, &checked, jobs, &options, true);
        for reports in [native(model), plain.jobs] {
            for (row, job) in rows.iter().zip(select(model, "native", &reports, rows)) {
                if row.2 == Actual::Holds {
                    assert_eq!(job.states, Some(*states), "{model} {}: {job:#?}", row.1);
                }
            }
        }
    }
}
