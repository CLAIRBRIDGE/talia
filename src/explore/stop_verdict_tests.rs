use super::*;
use crate::{backend, check, parser};

const MODELS: [(&str, &str); 13] = [
    (
        "m01_chain",
        include_str!("../../tests/fixtures/stop-verdict/m01_chain.tal"),
    ),
    (
        "m02_deadlock",
        include_str!("../../tests/fixtures/stop-verdict/m02_deadlock.tal"),
    ),
    (
        "m03_liveness",
        include_str!("../../tests/fixtures/stop-verdict/m03_liveness.tal"),
    ),
    (
        "m04_constraint",
        include_str!("../../tests/fixtures/stop-verdict/m04_constraint.tal"),
    ),
    (
        "m05_view_unsafe",
        include_str!("../../tests/fixtures/stop-verdict/m05_view_unsafe.tal"),
    ),
    (
        "m06_view_safe",
        include_str!("../../tests/fixtures/stop-verdict/m06_view_safe.tal"),
    ),
    (
        "m07_symmetry",
        include_str!("../../tests/fixtures/stop-verdict/m07_symmetry.tal"),
    ),
    (
        "m08_multi_init",
        include_str!("../../tests/fixtures/stop-verdict/m08_multi_init.tal"),
    ),
    (
        "m09_branch",
        include_str!("../../tests/fixtures/stop-verdict/m09_branch.tal"),
    ),
    (
        "m10_good",
        include_str!("../../tests/fixtures/stop-verdict/m10_good.tal"),
    ),
    (
        "m11_step_always",
        include_str!("../../tests/fixtures/stop-verdict/m11_step_always.tal"),
    ),
    (
        "m13_view_unsafe_big",
        include_str!("../../tests/fixtures/stop-verdict/m13_view_unsafe_big.tal"),
    ),
    (
        "m14_early_deadlock",
        include_str!("../../tests/fixtures/stop-verdict/m14_early_deadlock.tal"),
    ),
];

#[derive(Clone, Copy)]
enum Path {
    Bounded,
    Worker { workers: usize, exact: bool },
    Ordered { workers: usize, exact: bool },
}

type Verdict = (String, String, u64, bool);

fn run(source: &str, limit: Option<usize>, path: Path) -> Vec<Verdict> {
    let checked = check::check(parser::parse("stop-verdict.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let cancelled = AtomicBool::new(false);
    let report = match (limit, path) {
        (Some(max_states), Path::Bounded) => checking::check_bounded(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            Duration::from_secs(60),
            max_states,
            &cancelled,
        ),
        _ => {
            let (workers, exact, ordered) = match path {
                Path::Bounded => (1, false, false),
                Path::Worker { workers, exact } => (workers, exact, false),
                Path::Ordered { workers, exact } => (workers, exact, true),
            };
            checking::check_with_limit(
                &compilation.source,
                &checked,
                &compilation.artifacts.jobs,
                limit.map(|max_states| ExploreLimit {
                    max_duration: Duration::from_secs(60),
                    max_states,
                    cancelled: &cancelled,
                }),
                false,
                &Options {
                    workers,
                    fingerprint: !exact,
                    disabled_optimizations: DisabledOptimizations {
                        seen_disk: ordered,
                        ..DisabledOptimizations::default()
                    },
                    ..Options::default()
                },
            )
        }
    };
    report
        .jobs
        .iter()
        .filter(|job| job.property != "<structural>")
        .map(|job| {
            (
                job.property.clone(),
                format!("{:?}", job.actual),
                job.states.unwrap_or(0),
                job.replay.as_ref().is_some_and(|replay| replay.checked),
            )
        })
        .collect()
}

#[test]
fn a_stopped_run_is_sound_on_every_entry_and_path() {
    let paths = [
        ("bounded", Path::Bounded),
        (
            "worker-w1",
            Path::Worker {
                workers: 1,
                exact: false,
            },
        ),
        (
            "worker-w4",
            Path::Worker {
                workers: 4,
                exact: false,
            },
        ),
        (
            "worker-exact",
            Path::Worker {
                workers: 1,
                exact: true,
            },
        ),
        (
            "ordered-w1",
            Path::Ordered {
                workers: 1,
                exact: false,
            },
        ),
        (
            "ordered-w4",
            Path::Ordered {
                workers: 4,
                exact: false,
            },
        ),
        (
            "ordered-exact",
            Path::Ordered {
                workers: 1,
                exact: true,
            },
        ),
    ];
    let mut failures: Vec<String> = Vec::new();
    let mut cells = 0usize;
    for (name, source) in MODELS {
        let whole = run(
            source,
            None,
            Path::Worker {
                workers: 1,
                exact: false,
            },
        );
        let states = {
            let checked = check::check(parser::parse("n.tal", source).unwrap()).unwrap();
            let compilation = backend::compile(&checked, "Model").unwrap();
            let report = checking::check_with_options(
                &compilation.source,
                &checked,
                &compilation.artifacts.jobs,
                &Options::default(),
                false,
            );
            report
                .jobs
                .iter()
                .filter_map(|job| job.states)
                .max()
                .unwrap_or(8) as usize
        };
        for (path_name, path) in paths {
            let mut first_ce: Vec<Option<usize>> = vec![None; whole.len()];
            for limit in 1..=states + 2 {
                cells += 1;
                let got = run(source, Some(limit), path);
                for (prop, verdict, ..) in &got {
                    if let Some(suffix) = prop.strip_prefix("inv")
                        && let Some((_, other, ..)) =
                            got.iter().find(|g| g.0 == format!("alw{suffix}"))
                        && other != verdict
                    {
                        eprintln!(
                            "STOPDIFF-P {name} {prop}={verdict} alw{suffix}={other} limit={limit} {path_name}"
                        );
                        if other != "NotChecked" {
                            failures.push(format!(
                                "S3p {name} {prop}={verdict} alw{suffix}={other} limit={limit} {path_name}"
                            ));
                        }
                    }
                }
                for (index, (prop, verdict, _, replayed)) in got.iter().enumerate() {
                    let (_, oracle, ..) = &whole[index];
                    let at = format!("{name} {prop} limit={limit} {path_name}");
                    if verdict == "Counterexample" {
                        if oracle != "Counterexample" {
                            failures.push(format!("S1 {at}: CE, unbounded {oracle}"));
                        }
                        if !replayed {
                            failures.push(format!("S1 {at}: trace does not replay"));
                        }
                        first_ce[index].get_or_insert(limit);
                    } else if first_ce[index].is_some() {
                        failures.push(format!(
                            "S4 {at}: {verdict} after a CE at {:?}",
                            first_ce[index]
                        ));
                    }
                    if verdict == "Holds" && (oracle != "Holds" || limit <= states) {
                        failures.push(format!("S2 {at}: Holds, unbounded {oracle}"));
                    }
                }
            }
        }
        for (a, b) in [
            ("bounded", "worker-w1"),
            ("worker-w1", "ordered-w1"),
            ("worker-w4", "ordered-w4"),
            ("worker-exact", "ordered-exact"),
        ] {
            let pa = paths.iter().find(|p| p.0 == a).unwrap().1;
            let pb = paths.iter().find(|p| p.0 == b).unwrap().1;
            for limit in 1..=states + 2 {
                let va = run(source, Some(limit), pa);
                let vb = run(source, Some(limit), pb);
                for ((prop, x, ..), (_, y, ..)) in va.iter().zip(&vb) {
                    if x != y {
                        let late = a != "bounded"
                            && y == "NotChecked"
                            && (x == "Counterexample" || x == "Holds");
                        eprintln!("STOPDIFF {name} {prop} limit={limit} {a}={x} {b}={y}");
                        if !late {
                            failures
                                .push(format!("S3 {name} {prop} limit={limit}: {a}={x} {b}={y}"));
                        }
                    }
                }
            }
        }
    }
    eprintln!("STOPVERDICT cells={cells} failures={}", failures.len());
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
