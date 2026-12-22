use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;

const DIR: &str = "tests/fixtures/growth";

const NS: [u64; 5] = [2, 3, 4, 5, 6];

#[derive(Debug)]
struct Cost {
    tableaux: Vec<u64>,
    verdicts: Vec<String>,
}

impl Cost {
    fn total(&self) -> u64 {
        self.tableaux.iter().sum()
    }
}

fn scratch(test: &str) -> PathBuf {
    let folder = std::env::temp_dir().join(format!("talia-growth-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    folder
}

fn cost(folder: &Path, model: &str, arguments: &[&str]) -> Cost {
    let name = format!("{model}-{}", arguments.join("-")).replace([' ', '/'], "_");
    let log = folder.join(format!("{name}.jsonl"));
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", &format!("{DIR}/{model}.tal")])
        .args(["--engine", "native", "--workers", "1", "--json"])
        .args(arguments)
        .arg("--engine-log")
        .arg(&log)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("XDG_CACHE_HOME", folder.join("cache"))
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(0),
        "{model} {arguments:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = std::fs::read_to_string(&log).unwrap();
    let _ = std::fs::remove_file(&log);
    let events: Vec<Value> = text
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let named = |name: &str| {
        events
            .iter()
            .filter(move |event| event["event"] == name)
            .collect::<Vec<_>>()
    };
    let searches = named("search");
    assert_eq!(searches.len(), 1, "{model} {arguments:?}: one scenario");
    let states = searches[0]["states"].as_u64().unwrap();
    let tableaux = named("liveness_search")
        .iter()
        .map(|event| {
            let vertices = event["vertices"].as_u64().unwrap();
            assert_eq!(vertices % states, 0, "{model} {arguments:?}: {event}");
            vertices / states
        })
        .collect();
    let verdicts = named("liveness_check")
        .iter()
        .map(|event| event["actual"].as_str().unwrap().to_string())
        .collect();
    Cost { tableaux, verdicts }
}

fn totals(folder: &Path, model: &str, arguments: impl Fn(u64) -> Vec<String>) -> Vec<u64> {
    NS.iter()
        .map(|&n| {
            let arguments = arguments(n);
            let arguments: Vec<&str> = arguments.iter().map(String::as_str).collect();
            let cost = cost(folder, model, &arguments);
            assert!(
                !cost.verdicts.is_empty() && cost.verdicts.iter().all(|v| v == "Holds"),
                "{model} {arguments:?}: {cost:?}"
            );
            cost.total()
        })
        .collect()
}

fn over(counts: &[u64], bound: impl Fn(u64) -> u64) -> Option<(u64, u64, u64)> {
    NS.iter()
        .zip(counts)
        .map(|(&n, &count)| (n, count, bound(n)))
        .find(|(_, count, bound)| count > bound)
}

fn assert_bound(case: &str, counts: &[u64], bound: impl Fn(u64) -> u64) {
    if let Some((n, count, bound)) = over(counts, bound) {
        panic!(
            "{case}: {count} tableau states at N = {n} pass the bound {bound}; all N: {counts:?}"
        );
    }
}

fn property(name: &str) -> impl Fn(u64) -> Vec<String> + '_ {
    move |n| vec!["--property".into(), format!("{name}_{n}")]
}

fn scenario(name: &str) -> impl Fn(u64) -> Vec<String> + '_ {
    move |n| {
        vec![
            "--scenario".into(),
            format!("n{n}"),
            "--property".into(),
            name.into(),
        ]
    }
}

const A1_BOUND: fn(u64) -> u64 = |_| 2;

const A1_OLD_LEADS: [u64; 5] = [18, 54, 162, 486, 1458];
const A1_OLD_RECURRING: [u64; 5] = [8, 16, 32, 64, 128];

#[test]
fn a1_tableau_of_n_assumption_clauses_is_constant() {
    let folder = scratch("a1");
    for form in ["leads_lhs", "gf_lhs"] {
        let counts = totals(&folder, "a1_tableau", property(form));
        assert_bound(&format!("A1 {form}"), &counts, A1_BOUND);
    }
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a1_the_bound_rejects_the_old_growth() {
    for (form, old) in [("leads_lhs", A1_OLD_LEADS), ("gf_lhs", A1_OLD_RECURRING)] {
        assert_eq!(over(&old, A1_BOUND).map(|(n, ..)| n), Some(2), "A1 {form}");
    }
}

#[test]
fn a2_unrolled_quantifier_grows_at_most_linearly() {
    let folder = scratch("a2");
    let counts = totals(&folder, "a2_quantified", scenario("quantified_lhs"));
    assert_bound("A2 quantified_lhs", &counts, |_| 2);
    let counts = totals(&folder, "a2_quantified", scenario("quantified"));
    assert_bound("A2 quantified", &counts, |n| 6 * n);
    let _ = std::fs::remove_dir_all(&folder);
}

const A3_TODAY: [u64; 5] = [56, 240, 992, 4032, 16256];

#[test]
fn a3_nested_temporal_equivalence_grows_no_worse_than_today() {
    let folder = scratch("a3");
    let counts = totals(&folder, "a3_equiv", property("equiv"));
    let today = |n: u64| A3_TODAY[(n - 2) as usize];
    assert_bound("A3 equiv (open item)", &counts, today);
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn a7_symmetry_encodes_one_renaming_per_key() {
    let folder = scratch("a7");
    let counts = |n: u64, switch: &[&str]| {
        let log = folder.join(format!("a7-{n}-{}.jsonl", switch.len()));
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", &format!("{DIR}/a7_symmetry.tal")])
            .args(["--engine", "native", "--workers", "1", "--json"])
            .args(["--scenario", &format!("s{n}")])
            .args(switch)
            .arg("--engine-log")
            .arg(&log)
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .env("XDG_CACHE_HOME", folder.join("cache"))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(0), "s{n} {switch:?}");
        let text = std::fs::read_to_string(&log).unwrap();
        let event: Value = text
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .find(|event| event["event"] == "symmetry")
            .unwrap();
        (
            event["keys"].as_u64().unwrap(),
            event["candidates"].as_u64().unwrap(),
        )
    };
    for n in NS {
        let (keys, candidates) = counts(n, &[]);
        assert!(
            keys > 0 && candidates <= keys,
            "A7 s{n}: {candidates} for {keys} keys"
        );
        let (keys, candidates) = counts(n, &["--disable-opt", "symmetry-prune"]);
        let others: u64 = (2..=n).product::<u64>() - 1;
        assert_eq!(candidates, keys * others, "A7 s{n}, every renaming");
        assert!(
            n == 2 || candidates > keys,
            "A7 s{n}: the bound rejects the old count"
        );
    }
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn the_instruction_count_models_still_check() {
    let cases: &[(&str, &[&str], u64, u64)] = &[
        ("a3_equiv", &["--property", "reused_10"], 4, 4),
        ("a4_range", &["--scenario", "r2_m0"], 64, 63),
        ("a5_derived", &["--scenario", "n2_m0"], 401, 400),
        ("a7_symmetry", &["--scenario", "s2"], 15, 20),
        ("a7_symmetry", &["--scenario", "p2"], 25, 40),
        (
            "a8_deterministic",
            &["--scenario", "l2", "--deterministic"],
            10001,
            10000,
        ),
        ("a9_map_write", &["--scenario", "k3_m2"], 2001, 2000),
    ];
    let folder = scratch("ic-models");
    for (model, arguments, states, transitions) in cases {
        let log = folder.join(format!("{model}.jsonl"));
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", &format!("{DIR}/{model}.tal")])
            .args(["--engine", "native", "--workers", "1", "--json"])
            .args(*arguments)
            .arg("--engine-log")
            .arg(&log)
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .env("XDG_CACHE_HOME", folder.join("cache"))
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(0),
            "{model}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        let text = std::fs::read_to_string(&log).unwrap();
        let search: Value = text
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .find(|event| event["event"] == "search")
            .unwrap();
        assert_eq!(search["states"], *states, "{model} {arguments:?}");
        assert_eq!(search["transitions"], *transitions, "{model} {arguments:?}");
    }
    let _ = std::fs::remove_dir_all(&folder);
}
