use serde_json::Value;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

const STEP: &str = "  next { n' = if n < 3 { n + 1 } else { 0 } }";

struct Row {
    name: &'static str,
    body: String,
    full: &'static [(&'static str, &'static str)],
    simulate: &'static [(&'static str, &'static str)],
    edges: usize,
    self_loops: usize,
}

fn plain(action: &str) -> String {
    format!(
        "state n: 0..3\n\ninit {{ n = 0 }}\n\n{action}\n\nstep {{ go }}\n\ninvariant ind {{ n != 2 }}\n\nspec main {{}}\n"
    )
}

fn rows() -> Vec<Row> {
    let assert_and_ind = &[
        ("small", "Counterexample"),
        ("ind", "Counterexample"),
        ("<structural>", "Holds"),
    ][..];
    let simulated = &[
        ("small", "Counterexample"),
        ("ind", "Counterexample"),
        ("<structural>", "NotViolatedInSimulation"),
    ][..];
    vec![
        Row {
            name: "action",
            body: plain(&format!("action go {{\n  assert small {{ n < 1 }}\n{STEP}\n}}")),
            full: assert_and_ind,
            simulate: simulated,
            edges: 4,
            self_loops: 0,
        },
        Row {
            name: "called",
            body: plain(&format!(
                "action inc {{\n  assert small {{ n < 1 }}\n{STEP}\n}}\n\naction go {{\n  inc\n}}"
            )),
            full: assert_and_ind,
            simulate: simulated,
            edges: 4,
            self_loops: 0,
        },
        Row {
            name: "process",
            body: format!(
                "const ids = 1..1\n\nprocess worker(ids) tracks phase: Phase start Idle {{\n  Idle\n  Busy\n}}\n\nstate n: 0..3\n\ninit {{ n = 0 }}\n\naction take(self: worker[Idle -> Busy]) {{\n  assert small {{ n < 1 }}\n{STEP}\n}}\n\naction back(self: worker[Busy -> Idle]) {{\n  next {{ n' = n }}\n}}\n\nstep {{ worker }}\n\ninvariant ind {{ n != 2 }}\n\nspec main {{}}\n"
            ),
            full: assert_and_ind,
            simulate: simulated,
            edges: 8,
            self_loops: 0,
        },
        Row {
            name: "two",
            body: plain(&format!(
                "action go {{\n  assert small {{ n < 1 }}\n  assert tiny {{ n < 2 }}\n{STEP}\n}}"
            )),
            full: &[
                ("small", "Counterexample"),
                ("tiny", "Counterexample"),
                ("ind", "Counterexample"),
                ("<structural>", "Holds"),
            ],
            simulate: &[
                ("small", "Counterexample"),
                ("tiny", "Counterexample"),
                ("ind", "Counterexample"),
                ("<structural>", "NotViolatedInSimulation"),
            ],
            edges: 4,
            self_loops: 0,
        },
        Row {
            name: "first",
            body: plain(&format!("action go {{\n  assert positive {{ n > 0 }}\n{STEP}\n}}")),
            full: &[
                ("positive", "Counterexample"),
                ("ind", "Counterexample"),
                ("<structural>", "Holds"),
            ],
            simulate: &[
                ("positive", "Counterexample"),
                ("ind", "Counterexample"),
                ("<structural>", "NotViolatedInSimulation"),
            ],
            edges: 4,
            self_loops: 0,
        },
        Row {
            name: "choose",
            body: plain(
                "action go {\n  choose k in 1..2 {\n    assert small { n + k < 2 }\n    next { n' = if n + k <= 3 { n + k } else { 0 } }\n  }\n}",
            ),
            full: assert_and_ind,
            simulate: simulated,
            edges: 8,
            self_loops: 0,
        },
        Row {
            name: "require",
            body: "state n: 0..3\n\ninit { n = 0 }\n\naction go {\n  require n < 1\n  next { n' = n + 1 }\n}\n\naction idle {\n  next { n' = n }\n}\n\nstep {\n  choose {\n    go\n    idle\n  }\n}\n\ninvariant ind { n != 2 }\n\nspec main {}\n".into(),
            full: &[("ind", "Holds"), ("<structural>", "Holds")],
            simulate: &[
                ("ind", "NotViolatedInSimulation"),
                ("<structural>", "NotViolatedInSimulation"),
            ],
            edges: 3,
            self_loops: 2,
        },
        Row {
            name: "control",
            body: plain(&format!("action go {{\n{STEP}\n}}")),
            full: &[("ind", "Counterexample"), ("<structural>", "Holds")],
            simulate: &[
                ("ind", "Counterexample"),
                ("<structural>", "NotViolatedInSimulation"),
            ],
            edges: 4,
            self_loops: 0,
        },
    ]
}

fn model(name: &str, body: &str) -> PathBuf {
    let folder = crate::support::test_folder("simulate-assert");
    std::fs::create_dir_all(&folder).unwrap();
    let path = folder.join(format!("{name}.tal"));
    std::fs::write(&path, body).unwrap();
    path
}

fn talia(arguments: &[&str]) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(arguments)
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{arguments:?}: {error}\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn verdicts(report: &Value, what: &str) -> BTreeMap<String, String> {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            let property = job["property"].as_str().unwrap().to_string();
            let actual = job["actual"].as_str().unwrap().to_string();
            if actual == "Counterexample" {
                assert_eq!(job["replay"]["checked"], true, "{what} {property}: {job}");
            }
            (property, actual)
        })
        .collect()
}

fn expected(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
    pairs
        .iter()
        .map(|(property, actual)| (property.to_string(), actual.to_string()))
        .collect()
}

#[test]
fn an_action_assert_has_the_same_verdict_in_the_full_search_and_in_simulation() {
    for row in rows() {
        let path = model(row.name, &row.body);
        let path = path.to_str().unwrap();
        let full = talia(&["check", path, "--deterministic", "--json"]);
        assert_eq!(
            verdicts(&full, row.name),
            expected(row.full),
            "full {}",
            row.name
        );
        let simulated = talia(&[
            "check",
            path,
            "--simulate",
            "30",
            "--depth",
            "6",
            "--seed",
            "1",
            "--json",
        ]);
        assert_eq!(
            verdicts(&simulated, row.name),
            expected(row.simulate),
            "simulate {}",
            row.name
        );
    }
}

#[test]
fn view_graph_draws_no_edge_for_a_failed_assert() {
    for row in rows() {
        let path = model(row.name, &row.body);
        let view = talia(&["view", "--graph", "--json", path.to_str().unwrap()]);
        let edges = view["graph"]["edges"].as_array().unwrap();
        let loops = edges
            .iter()
            .filter(|edge| edge["from"] == edge["to"])
            .count();
        assert_eq!(
            (edges.len(), loops),
            (row.edges, row.self_loops),
            "{}",
            row.name
        );
    }
}

#[test]
fn every_seed_reports_the_assert_and_each_trace_replays() {
    let path = model("seeds", &rows()[0].body);
    let path = path.to_str().unwrap();
    for seed in 1..=50 {
        let seed = seed.to_string();
        let report = talia(&[
            "check",
            path,
            "--simulate",
            "1",
            "--depth",
            "5",
            "--seed",
            &seed,
            "--json",
        ]);
        let found = verdicts(&report, &seed);
        assert_eq!(found["small"], "Counterexample", "seed {seed}");
        assert_eq!(found["ind"], "Counterexample", "seed {seed}");
        let small = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "small")
            .unwrap();
        let steps = small["trace"]["steps"].as_array().unwrap();
        assert_eq!(steps.len(), 3, "seed {seed}: {small}");
        assert_eq!(steps[1]["changes"][0]["after"], 1, "seed {seed}");
        assert!(
            steps[2]["changes"].as_array().unwrap().is_empty(),
            "seed {seed}"
        );
    }
}
