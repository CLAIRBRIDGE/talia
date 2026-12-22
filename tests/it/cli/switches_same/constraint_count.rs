use super::{parallel, run};
use serde_json::Value;

const ONE: &str = "tests/fixtures/constraints/limit-one.tal";
const TWO: &str = "tests/fixtures/constraints/limit-two.tal";

struct ByHand {
    model: &'static str,
    limit: u32,
    counts: &'static [(&'static str, u32)],
    cut: &'static str,
    varies: Option<(&'static str, u32, u32)>,
    fail_both: u32,
}

const BY_HAND: [ByHand; 6] = [
    ByHand {
        model: ONE,
        limit: 20,
        counts: &[("keep", 7)],
        cut: "on the boundary of level 0: the 20 initial states, of which 7 fail keep",
        varies: None,
        fail_both: 0,
    },
    ByHand {
        model: ONE,
        limit: 25,
        counts: &[("keep", 10)],
        cut: "inside level 1: 5 of its 13 states, of which 7 fail keep; one thread stores 21, 22, 24, 25, 27",
        varies: Some(("keep", 7, 12)),
        fail_both: 0,
    },
    ByHand {
        model: ONE,
        limit: 35,
        counts: &[("keep", 16)],
        cut: "inside level 2: 2 of its 6 states, x = 42 to 57, and every one fails keep",
        varies: None,
        fail_both: 0,
    },
    ByHand {
        model: TWO,
        limit: 20,
        counts: &[("keep", 7), ("keep2", 5)],
        cut: "on the boundary of level 0: the 20 initial states; 0 and 12 fail both",
        varies: None,
        fail_both: 2,
    },
    ByHand {
        model: TWO,
        limit: 25,
        counts: &[("keep", 10), ("keep2", 5)],
        cut: "inside level 1: 5 of its 10 states, of which 5 fail keep and none keep2; one thread stores 21, 22, 25, 27, 30",
        varies: Some(("keep", 7, 12)),
        fail_both: 2,
    },
    ByHand {
        model: TWO,
        limit: 30,
        counts: &[("keep", 12), ("keep2", 5)],
        cut: "on the boundary of level 1: all its 10 states",
        varies: None,
        fail_both: 2,
    },
];
const ROUTES: [&[&str]; 3] = [
    &[],
    &["--disable-opt", "deterministic-at-once"],
    &["--disable-opt", "seen-disk"],
];
const WORKERS: [&str; 4] = ["1", "2", "4", "8"];

fn counts(report: &Value) -> Vec<(String, u32)> {
    report["clauses"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(Value::as_str)
        .filter_map(|line| {
            line.strip_prefix("constraint ")?
                .strip_suffix(" states not expanded")
        })
        .map(|rest| {
            let (name, count) = rest.split_once(": ").unwrap();
            (name.to_owned(), count.parse().unwrap())
        })
        .collect()
}

fn wrong(case: &ByHand, exact: bool, report: &Value) -> Option<String> {
    let got = counts(report);
    let names: Vec<&str> = got.iter().map(|(name, _)| name.as_str()).collect();
    let expected: Vec<&str> = case.counts.iter().map(|(name, _)| *name).collect();
    if names != expected {
        return Some(format!("constraints {names:?}, by hand {expected:?}"));
    }
    for ((name, count), (_, by_hand)) in got.iter().zip(case.counts) {
        let fits = match case.varies {
            Some((varying, least, most)) if !exact && name == varying => {
                (least..=most).contains(count)
            }
            _ => count == by_hand,
        };
        if !fits {
            return Some(format!(
                "{name}: {count}, by hand {by_hand} ({}; {:?})",
                case.cut, case.varies
            ));
        }
    }
    let stopped: u32 = got.iter().map(|(_, count)| count).sum::<u32>() - case.fail_both;
    let states = report["jobs"][0]["states"].as_u64().unwrap();
    (states != u64::from(case.limit - stopped)).then(|| {
        format!(
            "{states} states not stopped, but the counts stop {stopped} of the {} stored",
            case.limit
        )
    })
}

#[test]
fn the_count_of_a_constraint_at_a_state_limit_is_over_the_stored_states() {
    let mut cases = vec![];
    for case in &BY_HAND {
        for route in ROUTES {
            for deterministic in [false, true] {
                for workers in WORKERS {
                    cases.push((case, route, deterministic, workers));
                }
            }
        }
    }
    let wrong: Vec<String> = parallel(&cases, |(case, route, deterministic, workers)| {
        let limit = case.limit.to_string();
        let mut args = vec!["--exact", "--max-states", &limit, "--workers", workers];
        if *deterministic {
            args.push("--deterministic");
        }
        args.extend(route.iter());
        let (_, report) = run(case.model, &args);
        let exact = *deterministic || *workers == "1";
        wrong(case, exact, &report).map(|why| format!("{} {args:?}: {why}", case.model))
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn deterministic_gives_the_one_thread_output_at_every_worker_count_at_a_state_limit() {
    for model in [ONE, TWO] {
        let outputs = parallel(&WORKERS, |workers| {
            let args = [
                "--deterministic",
                "--exact",
                "--max-states",
                "25",
                "--workers",
                workers,
            ];
            let (code, report) = run(model, &args);
            super::deterministic_each::full_output(code, &report)
        });
        for (workers, output) in WORKERS.iter().zip(&outputs) {
            assert_eq!(output, &outputs[0], "{model}: {workers} workers against 1");
        }
        let (code, report) = run(model, &["--exact", "--max-states", "25", "--workers", "1"]);
        let one_thread = super::deterministic_each::full_output(code, &report);
        assert_eq!(outputs[0], one_thread, "{model}: the order of one thread");
    }
}
