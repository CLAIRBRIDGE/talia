use super::*;
use crate::{backend, check, parser};

fn compile(source: &str) -> (Checked, backend::Compilation) {
    let checked = check::check(parser::parse("always-limit.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

type Verdict = (String, Actual, Option<u64>, bool);

fn verdicts(report: &Report) -> Vec<Verdict> {
    report
        .jobs
        .iter()
        .filter(|job| job.property != "<structural>")
        .map(|job| {
            let replayed = job.replay.as_ref().is_some_and(|replay| replay.checked);
            (
                job.property.clone(),
                job.actual.clone(),
                job.states,
                replayed,
            )
        })
        .collect()
}

fn run(
    source: &str,
    limit: Option<usize>,
    workers: usize,
    ordered: bool,
    bounded: bool,
) -> Vec<Verdict> {
    let (checked, compilation) = compile(source);
    let cancelled = AtomicBool::new(false);
    let report = match (limit, bounded) {
        (Some(max_states), true) => checking::check_bounded(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            Duration::from_secs(60),
            max_states,
            &cancelled,
        ),
        _ => checking::check_with_limit(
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
                disabled_optimizations: DisabledOptimizations {
                    seen_disk: ordered,
                    ..DisabledOptimizations::default()
                },
                ..Options::default()
            },
        ),
    };
    verdicts(&report)
}

fn assert_agree(case: &str, source: &str, limits: &[usize]) {
    let unbounded = run(source, None, 1, false, false);
    eprintln!("LIMIT {case}: unbounded {unbounded:?}");
    for &limit in limits {
        for workers in [1, 4] {
            let worker = run(source, Some(limit), workers, false, false);
            let ordered = run(source, Some(limit), workers, true, false);
            eprintln!(
                "LIMIT {case} limit={limit} workers={workers}: worker {worker:?} ordered {ordered:?}"
            );
            for (index, (name, actual, _, replayed)) in worker.iter().enumerate() {
                let (_, ordered_actual, _, ordered_replayed) = &ordered[index];
                let (_, whole, _, _) = &unbounded[index];
                let context = format!("{case} limit={limit} workers={workers} {name}");
                if actual == &Actual::Counterexample {
                    assert!(replayed, "{context}: the counterexample does not replay");
                    assert_eq!(
                        whole,
                        &Actual::Counterexample,
                        "{context}: contradicts the unbounded run"
                    );
                }
                if ordered_actual == &Actual::Counterexample {
                    assert!(ordered_replayed, "{context}: ordered trace does not replay");
                }
                if actual != &Actual::NotChecked {
                    assert_eq!(actual, whole, "{context}: differs from the unbounded run");
                }
                if ordered_actual != &Actual::NotChecked && actual != &Actual::NotChecked {
                    assert_eq!(
                        actual, ordered_actual,
                        "{context}: the paths decide differently"
                    );
                }
                assert_ne!(actual, &Actual::Holds, "{context}: a stopped search holds");
            }
        }
        let entry = run(source, Some(limit), 1, false, true);
        let worker = run(source, Some(limit), 1, false, false);
        for ((_, a, ..), (_, b, ..)) in entry.iter().zip(&worker) {
            assert_eq!(a, b, "{case} limit={limit}: check_bounded differs");
        }
    }
}

#[test]
fn a_state_the_constraint_excludes_is_not_a_wrong_counterexample() {
    let source = "state x: 0..6
init { x = 0 }
action up { require x < 6
  next { x' = x + 1 } }
step { up }
derived low = x <= 2
temporal never_three { always { x != 3 } }
spec main {
  constraint low
  allow Deadlock
}
";
    assert_agree("constraint", source, &[2, 3, 4, 5]);
}

const UNSAFE_VIEW: &str = "state x: 0..6
init { x = 0 }
action up { require x < 6
  next { x' = x + 1 } }
step { up }
derived parity = x % 2
temporal never_two { always { x != 2 } }
spec main {
  view parity
  allow Deadlock
}
";

#[test]
fn a_state_folded_by_a_view_is_not_a_wrong_counterexample() {
    assert_agree("view", UNSAFE_VIEW, &[1, 2, 3]);
}

#[test]
fn a_state_folded_by_symmetry_is_not_a_wrong_counterexample() {
    let source = "type Node {
  N1
  N2
  N3
}
const nodes = {N1, N2, N3}
state owner: Node
state n: 0..4
init { choose o in nodes { owner = o
  n = 0 } }
action up { require n < 4
  next { n' = n + 1 } }
step { up }
temporal n_small { always { n < 2 } }
spec main {
  symmetric nodes
  allow Deadlock
}
";
    assert_agree("symmetry", source, &[1, 2, 3, 4]);
}

fn view_marks(options: &Options) -> Vec<(String, Actual, Option<trace::ViewState>)> {
    let (checked, compilation) = compile(UNSAFE_VIEW);
    let report = checking::check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        options,
        false,
    );
    report
        .jobs
        .iter()
        .map(|job| {
            (
                job.property.clone(),
                job.actual.clone(),
                job.view.as_ref().map(|view| view.state),
            )
        })
        .collect()
}

#[test]
fn check_with_options_gives_the_answer_of_the_default_route_for_an_unsafe_view_on_every_route() {
    let default = view_marks(&Options::default());
    assert!(
        default
            .iter()
            .any(|(_, actual, view)| actual == &Actual::ToolError
                && view == &Some(trace::ViewState::ProvedUnsafe)),
        "{default:?}"
    );
    let routes: [(&str, Options); 4] = [
        (
            "seen_disk",
            Options {
                disabled_optimizations: DisabledOptimizations {
                    seen_disk: true,
                    ..DisabledOptimizations::default()
                },
                ..Options::default()
            },
        ),
        (
            "seen_disk and tlc_parity",
            Options {
                tlc_parity: true,
                disabled_optimizations: DisabledOptimizations {
                    seen_disk: true,
                    ..DisabledOptimizations::default()
                },
                ..Options::default()
            },
        ),
        (
            "seen_disk and deterministic",
            Options {
                deterministic: true,
                disabled_optimizations: DisabledOptimizations {
                    seen_disk: true,
                    ..DisabledOptimizations::default()
                },
                ..Options::default()
            },
        ),
        (
            "four workers",
            Options {
                workers: 4,
                ..Options::default()
            },
        ),
    ];
    for (name, options) in routes {
        assert_eq!(view_marks(&options), default, "{name}");
    }
}
