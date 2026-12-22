use super::{parallel, run};
use serde_json::Value;

const ONE: &str = "tests/fixtures/constraints/limit-one.tal";
const NEG: &str = "tests/fixtures/constraints/neg-initial.tal";
const GRID: &str = "tests/fixtures/constraints/grid-clock.tal";
const GRID_STATES: u64 = 22_801;
const WORKERS: [&str; 4] = ["1", "2", "4", "8"];
const ROUTES: [&[&str]; 6] = [
    &["--deterministic"],
    &["--deterministic", "--exact"],
    &["--deterministic", "--disable-opt", "deterministic-at-once"],
    &["--deterministic", "--disable-opt", "seen-disk"],
    &[],
    &["--disable-opt", "seen-disk"],
];

#[test]
fn deterministic_gives_the_one_thread_output_below_at_and_above_the_initial_states() {
    let mut cases = vec![];
    for model in [ONE, NEG] {
        for limit in ["10", "19", "20", "21", "25"] {
            cases.push((model, limit));
        }
    }
    let wrong: Vec<String> = parallel(&cases, |(model, limit)| {
        let (code, report) = run(model, &["--exact", "--max-states", limit, "--workers", "1"]);
        let one_thread = super::deterministic_each::full_output(code, &report);
        WORKERS
            .iter()
            .filter_map(|workers| {
                let args = [
                    "--deterministic",
                    "--exact",
                    "--max-states",
                    limit,
                    "--workers",
                    workers,
                ];
                let (code, report) = run(model, &args);
                let got = super::deterministic_each::full_output(code, &report);
                (got != one_thread)
                    .then(|| format!("{model} {args:?}: {got}\none thread: {one_thread}"))
            })
            .collect::<Vec<_>>()
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

fn incomplete_states(report: &Value) -> Option<u64> {
    report["jobs"][0]["incomplete"]["states"].as_u64()
}

#[test]
fn a_state_budget_stop_reports_the_states_of_the_job() {
    let mut cases = vec![];
    for route in ROUTES {
        for workers in WORKERS {
            cases.push((route, workers));
        }
    }
    let wrong: Vec<String> = parallel(&cases, |(route, workers)| {
        let mut args = vec!["--max-states", "5000", "--workers", workers];
        args.extend(route.iter());
        let (_, report) = run(GRID, &args);
        let job = &report["jobs"][0];
        (incomplete_states(&report) != job["states"].as_u64()).then(|| {
            format!(
                "{args:?}: incomplete {}, job {}",
                job["incomplete"], job["states"]
            )
        })
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_clock_stop_reports_no_more_states_than_the_search_kept() {
    let folder = std::env::temp_dir().join(format!("talia-initial-limit-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let mut cases = vec![];
    for (index, route) in ROUTES.iter().enumerate() {
        for workers in ["1", "8"] {
            for millis in ["25", "40", "60", "80", "120"] {
                cases.push((index, route, workers, millis));
            }
        }
    }
    let results = parallel(&cases, |(index, route, workers, millis)| {
        let log = folder.join(format!("{index}-{workers}-{millis}.jsonl"));
        let log_name = log.to_string_lossy().into_owned();
        let mut args = vec![
            "--max-millis",
            millis,
            "--workers",
            workers,
            "--engine-log",
            &log_name,
        ];
        args.extend(route.iter());
        let (_, report) = run(GRID, &args);
        let kept = std::fs::read_to_string(&log)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .find(|event| event["event"] == "search")
            .and_then(|event| event["states"].as_u64());
        let states = kept.and(incomplete_states(&report));
        (*index, states, kept.unwrap_or(0), format!("{args:?}"))
    });
    std::fs::remove_dir_all(&folder).unwrap();
    for (index, _) in ROUTES.iter().enumerate() {
        assert!(
            results
                .iter()
                .any(|(at, states, ..)| *at == index && states.is_some()),
            "no clock stop inside the search on route {:?}",
            ROUTES[index]
        );
    }
    for (_, states, kept, args) in &results {
        if let Some(states) = states {
            assert!(
                *states <= *kept && *states <= GRID_STATES,
                "{args}: incomplete states {states}, the search kept {kept}"
            );
        }
    }
}
