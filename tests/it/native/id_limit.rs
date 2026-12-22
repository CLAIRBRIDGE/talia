use serde_json::Value;
use std::process::Command;

const GRID: &str = "tests/fixtures/level_disk/grid.tal";
const RING: &str = "tests/fixtures/seen_disk/ring.tal";
const CHAIN: &str = "tests/fixtures/liveness/id_limit_chain.tal";
const DISK: &[(&str, &str)] = &[
    ("TALIA_TEST_SEEN_AT_STATES", "100"),
    ("TALIA_TEST_SPILL_AT_STATES", "60"),
];
const GRID_IDS: &str = "6561";

type Job = (String, String, String);

fn jobs(model: &str, limit: Option<&str>, settings: &[(&str, &str)], args: &[&str]) -> Vec<Job> {
    let folder = crate::support::test_folder("id-limit");
    std::fs::create_dir_all(&folder).unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args([
            "check",
            model,
            "--json",
            "--engine",
            "native",
            "--workers",
            "4",
        ])
        .args(args)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("TMPDIR", &folder)
        .env_remove("TALIA_TEST_ID_LIMIT")
        .envs(settings.iter().copied());
    if let Some(limit) = limit {
        command.env("TALIA_TEST_ID_LIMIT", limit);
    }
    let output = command.output().unwrap();
    let report: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{model}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            let text = |field: &str| job[field].as_str().unwrap_or("").to_string();
            (text("property"), text("actual"), text("error"))
        })
        .collect()
}

fn limit_text(limit: &str, what: &str) -> String {
    format!(
        "Talia: the native search found more than {limit} {what}; a native search with more than {limit} {what} is not supported"
    )
}

fn assert_all_stopped(jobs: &[Job], limit: &str, what: &str, case: &str) {
    assert!(!jobs.is_empty(), "{case}");
    for (property, actual, error) in jobs {
        assert!(
            ["ToolError", "Deadlock", "Counterexample"].contains(&actual.as_str()),
            "{case}: {property}: {actual}: {error}"
        );
        assert!(
            error.contains(&limit_text(limit, "states"))
                || error.contains(&limit_text(limit, "edges")),
            "{case}: {property}: {error}"
        );
    }
    assert!(
        jobs.iter()
            .any(|(_, _, error)| error.contains(&limit_text(limit, what))),
        "{case}: {jobs:?}"
    );
}

fn assert_unchanged(
    model: &str,
    limit: &str,
    settings: &[(&str, &str)],
    args: &[&str],
    case: &str,
) {
    assert_eq!(
        jobs(model, Some(limit), settings, args),
        jobs(model, None, settings, args),
        "{case}"
    );
}

#[test]
fn a_search_past_the_state_id_limit_ends_with_the_limit_error_on_each_route() {
    let cases: [(&str, &str, &[(&str, &str)], &[&str]); 5] = [
        ("arrival order", RING, &[], &[]),
        ("ids at once", GRID, &[], &[]),
        (
            "deferred ids",
            GRID,
            &[],
            &["--deterministic", "--max-states", "100000"],
        ),
        ("seen set on disk", GRID, DISK, &[]),
        (
            "ordered publication",
            GRID,
            &[],
            &["--disable-opt", "seen-disk"],
        ),
    ];
    for (case, model, settings, args) in cases {
        let (limit, grouped) = if model == RING {
            ("500", "500")
        } else {
            ("1000", "1,000")
        };
        assert_all_stopped(
            &jobs(model, Some(limit), settings, args),
            grouped,
            "states",
            case,
        );
    }
}

#[test]
fn the_initial_states_and_the_ordered_publication_stop_at_the_state_id_limit() {
    assert_all_stopped(
        &jobs(RING, Some("1"), &[], &[]),
        "1",
        "states",
        "initial states",
    );
    let chain = jobs(CHAIN, Some("10"), &[], &["--disable-opt", "seen-disk"]);
    let liveness = chain
        .iter()
        .find(|(property, _, _)| property == "reaches_top")
        .unwrap();
    assert_eq!(liveness.1, "ToolError", "{liveness:?}");
    assert!(
        liveness.2.contains(&limit_text("10", "states")),
        "{liveness:?}"
    );
}

#[test]
fn a_liveness_graph_past_the_edge_id_limit_ends_with_the_limit_error() {
    for (case, settings, args) in [
        ("ids at once", &[][..], &[][..]),
        ("seen set on disk", DISK, &[]),
        ("ordered publication", &[], &["--disable-opt", "seen-disk"]),
    ] {
        for limit in ["1681", "6560"] {
            let jobs = jobs(GRID, Some(limit), settings, args);
            let liveness = jobs
                .iter()
                .find(|(property, _, _)| property == "reaches_far")
                .unwrap();
            assert_eq!(liveness.1, "ToolError", "{case} {limit}: {liveness:?}");
            let grouped = if limit == "1681" { "1,681" } else { "6,560" };
            assert!(
                liveness.2.contains(&limit_text(grouped, "edges")),
                "{case} {limit}: {liveness:?}"
            );
        }
    }
}

#[test]
fn a_search_just_under_the_id_limit_keeps_its_answer() {
    assert_unchanged(GRID, GRID_IDS, &[], &[], "ids at once");
    assert_unchanged(GRID, GRID_IDS, DISK, &[], "seen set on disk");
    assert_unchanged(
        GRID,
        GRID_IDS,
        &[],
        &["--disable-opt", "seen-disk"],
        "ordered publication",
    );
    assert_unchanged(RING, "961", &[], &[], "arrival order");
}

fn stdout(model: &str, limit: &str, args: &[&str]) -> Vec<u8> {
    let folder = crate::support::test_folder("id-limit");
    std::fs::create_dir_all(&folder).unwrap();
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            model,
            "--json",
            "--engine",
            "native",
            "--deterministic",
        ])
        .args(args)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("TMPDIR", &folder)
        .env("TALIA_TEST_ID_LIMIT", limit)
        .output()
        .unwrap()
        .stdout
}

#[test]
fn a_lowered_id_limit_cuts_a_deterministic_level_at_its_join_alike_at_every_worker_count() {
    for (limit, what) in [
        ("1000", "1,000 states"),
        ("1681", "1,681 edges"),
        ("6560", "6,560 edges"),
    ] {
        let first = stdout(GRID, limit, &["--workers", "1"]);
        let text = String::from_utf8_lossy(&first).into_owned();
        assert!(
            text.contains(&format!("more than {what}")),
            "{limit}: {text}"
        );
        let mut runs = vec![];
        for workers in ["2", "4", "8"] {
            runs.push((workers, stdout(GRID, limit, &["--workers", workers])));
        }
        for _ in 0..5 {
            runs.push(("8", stdout(GRID, limit, &["--workers", "8"])));
        }
        for (workers, output) in runs {
            assert!(
                output == first,
                "{limit} at {workers} workers: {}",
                String::from_utf8_lossy(&output)
            );
        }
    }
}

const SYMMETRIC_REFINEMENT: &str = "tests/self/liveness/repros/sf_refinement_symmetric/model.tal";

fn verdict(jobs: &[Job], property: &str) -> Job {
    jobs.iter().find(|job| job.0 == property).unwrap().clone()
}

#[test]
fn a_liveness_product_past_its_limit_ends_with_the_limit_error() {
    for (model, property, states, edges, under) in [
        (GRID, "reaches_far", "2", "100", "3000"),
        (SYMMETRIC_REFINEMENT, "m.fairness", "1", "2", "3"),
    ] {
        for (limit, what) in [(states, "product states"), (edges, "product edges")] {
            let job = verdict(
                &jobs(model, Some(&format!("100000,{limit}")), &[], &[]),
                property,
            );
            assert_eq!(job.1, "ToolError", "{model} {limit}: {job:?}");
            assert!(
                job.2.contains(&limit_text(limit, what)),
                "{model} {limit}: {job:?}"
            );
        }
        let plain = verdict(&jobs(model, None, &[], &[]), property);
        let lowered = verdict(
            &jobs(model, Some(&format!("100000,{under}")), &[], &[]),
            property,
        );
        assert_eq!(lowered.1, plain.1, "{model} {under}: {lowered:?}");
    }
}
