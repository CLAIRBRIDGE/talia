use super::*;

const MODELS: [&str; 2] = [
    "tests/fixtures/batch-publication/always-stop.tal",
    "tests/fixtures/always-stop/knock.tal",
];

fn on_worker(run: &Run) -> bool {
    let routes = run.events("search_route");
    !routes.is_empty() && routes.iter().all(|event| event["route"] == "worker")
}

#[test]
fn a_stopped_always_state_run_keeps_its_witness_as_the_ordered_path_does() {
    for model in MODELS {
        for table in ["--exact", "--fingerprint"] {
            for workers in ["1", "4"] {
                let args = vec!["--workers", workers, table];
                let new = run(model, &args, &[]);
                let name = format!("{model} {args:?}");
                assert!(on_worker(&new), "{name}: not on the worker route");
                let mut ordered_args = args.clone();
                ordered_args.extend(["--disable-opt", "seen-disk"]);
                let ordered = run(model, &ordered_args, &[]);
                assert!(
                    !on_worker(&ordered),
                    "{name}: ordered run on the worker route"
                );
                assert_eq!(new.code, ordered.code, "{name}");
                assert_eq!(
                    results(&new, workers == "1"),
                    results(&ordered, workers == "1"),
                    "{name}"
                );
            }
        }
    }
}

#[test]
fn a_search_stopped_at_the_first_state_counts_no_site_on_either_path() {
    let model = "tests/fixtures/seen_disk/first_state.tal";
    for table in ["--exact", "--fingerprint"] {
        let args = ["--workers", "1", table, "--stop-at-first"];
        let new = run(model, &args, &[]);
        assert!(on_worker(&new), "{table}: not on the worker route");
        let mut ordered_args = args.to_vec();
        ordered_args.extend(["--deterministic", "--disable-opt", "seen-disk"]);
        let ordered = run(model, &ordered_args, &[]);
        assert!(
            !on_worker(&ordered),
            "{table}: ordered run on the worker route"
        );
        for run in [&new, &ordered] {
            for job in run.report["jobs"].as_array().unwrap() {
                assert_eq!(job["transitions"], 0, "{table}: {job}");
                assert_eq!(
                    job["transitions_by_site"],
                    serde_json::json!([]),
                    "{table}: {job}"
                );
            }
        }
        assert_eq!(new.code, ordered.code, "{table}");
    }
}
