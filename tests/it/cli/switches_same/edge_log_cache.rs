use super::{results, run};
use serde_json::Value;

const MODEL: &str = "examples/public/ports/CoffeeCan/model.tal";

fn loads(log: &std::path::Path) -> u64 {
    let text = std::fs::read_to_string(log).unwrap();
    let last = text
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .rfind(|event| event["event"] == "liveness_search")
        .expect("a liveness search ran");
    last["edge_block_loads"].as_u64().unwrap()
}

#[test]
fn the_edge_log_cache_changes_no_result_and_the_block_loads() {
    let folder = std::env::temp_dir().join(format!(
        "talia-edge-log-cache-switch-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&folder).unwrap();
    let mut outcome = Vec::new();
    for off in [false, true] {
        let log = folder.join(format!("engine-{off}.jsonl"));
        let log_text = log.to_str().unwrap();
        let mut arguments = vec![
            "--engine",
            "native",
            "--workers",
            "1",
            "--scenario",
            "coffee_can_100_beans",
            "--engine-log",
            log_text,
            "--engine-log-counters",
        ];
        if off {
            arguments.extend(["--disable-opt", "edge-log-cache"]);
        }
        let (code, report) = run(MODEL, &arguments);
        outcome.push((results(code, &report, true), loads(&log)));
    }
    let _ = std::fs::remove_dir_all(&folder);
    assert_eq!(outcome[0].0, outcome[1].0, "the results differ");
    let (with, without) = (outcome[0].1, outcome[1].1);
    assert!(
        with * 10 < without,
        "loads with the cache {with}, without {without}"
    );
}
