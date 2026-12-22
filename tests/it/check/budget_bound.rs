use serde_json::{Value, json};
fn sources(text: &str) -> String {
    json!([{"name":"w1.tal", "text":text}]).to_string()
}
fn model(ty: &str, init: &str) -> String {
    format!("state value: {ty}\ninit {{ value = {init} }}\nstep {{ next {{}} }}\nspec main {{}}\n")
}
fn bound(text: &str) -> Value {
    let result: Value =
        serde_json::from_str(&talia::wasm::bound_json(&sources(text), None)).unwrap();
    assert_eq!(result["format"], "talia-bound-v1", "{result}");
    result
}
pub(super) fn check(text: &str, states: u32, millis: u32, graph: u32) -> Value {
    serde_json::from_str(&talia::wasm::check_json(
        &sources(text),
        None,
        states,
        millis,
        graph,
        0,
        0,
    ))
    .unwrap()
}
pub(super) fn counter(n: u32) -> String {
    format!(
        "state count: 0..{n}\ninit {{ count = 0 }}\naction tick {{ require count < {n}\n next {{ count' = count + 1 }} }}\nstep {{ choose {{ tick }} }}\ninvariant safe {{ count <= {n} }}\nspec main {{ allow Deadlock }}\n"
    )
}
#[test]
fn bound_bool_range_enum_record_tuple_set_map_option_and_list() {
    for (ty, init, size) in [
        ("Bool", "False", "2"),
        ("-2..2", "0", "5"),
        ("Set(Bool)", "{True}", "4"),
        ("Map(Bool, Bool)", "{True: False, False: True}", "4"),
        ("(Bool, 0..2)", "(True, 1)", "6"),
        ("Option(Bool)", "Some(True)", "3"),
        ("List(Bool)", "[True, False]", "7"),
        ("List(Int)", "[]", "1"),
    ] {
        assert_eq!(bound(&model(ty, init))["at_most"], size, "{ty}");
    }
    assert_eq!(
        bound(&format!(
            "type Phase {{ A\n B\n C }}\n{}",
            model("Phase", "A")
        ))["at_most"],
        "3"
    );
    assert_eq!(
        bound(&format!(
            "type Pair {{ Pair(flag: Bool, number: 0..2) }}\n{}",
            model("Pair", "Pair(flag: True, number: 1)")
        ))["at_most"],
        "6"
    );
}
#[test]
fn bound_arithmetic_exceeds_u128() {
    assert_eq!(
        bound(&model("Set(0..199)", "{0}"))["at_most"],
        "1606938044258990275541962092341162602522202993782792835301376"
    );
    let text = (0..200)
        .map(|i| format!("state b_{i}: Bool\n"))
        .collect::<String>()
        + "init {"
        + &(0..200)
            .map(|i| format!("b_{i} = False\n"))
            .collect::<String>()
        + "}\nstep { next {} }\nspec main {}";
    assert_eq!(
        bound(&text)["at_most"],
        bound(&model("Set(0..199)", "{0}"))["at_most"]
    );
}
#[test]
fn unbounded_types_report_locations() {
    let text = "state count: Int\nstate queue: List(Bool)\ninit { count = 0\n queue = [] }\nstep { next { count' = count + 1\n queue' = list.append(queue, True) } }\nspec main {}";
    let result = bound(text);
    assert!(result["at_most"].is_null());
    assert_eq!(result["unbounded_by"].as_array().unwrap().len(), 2);
    assert_eq!(
        result["unbounded_by"][0],
        json!({"state":"count", "type":"Int", "source":{"line":1,"column":1}})
    );
}
#[test]
fn scenario_parameters_and_fixed_map_keys() {
    let text = "param n: Int\nstate values[0..n]: Bool\ninit { values |-> False }\nstep { next {} }\nscenario small { n = 1 }\nscenario large { n = 3 }\nspec main {}";
    for (scenario, expected) in [(Some("small"), "4"), (Some("large"), "16"), (None, "20")] {
        let value: Value = serde_json::from_str(&talia::wasm::bound_json(
            &sources(text),
            scenario.map(str::to_owned),
        ))
        .unwrap();
        assert_eq!(value["at_most"], expected, "{value}");
    }
}
pub(super) fn scalar<'a>(graph: &'a Value, state: usize, name: &str) -> &'a Value {
    let variable = graph["variables"]
        .as_array()
        .unwrap()
        .iter()
        .position(|v| v == name)
        .unwrap();
    let path = graph["paths"]
        .as_array()
        .unwrap()
        .iter()
        .position(|p| p["variable"] == variable && p["steps"] == json!([]))
        .unwrap();
    let index = graph["states"][state][path].as_u64().unwrap() as usize;
    &graph["values"][path][index]
}
#[test]
fn graph_requested_and_completed() {
    let report = check(&counter(3), 100, 10000, 1);
    let graph = &report["graph"];
    assert_eq!(graph["states"].as_array().unwrap().len(), 4, "{report}");
    assert_eq!(graph["edges"].as_array().unwrap().len(), 3 * 3);
    assert_eq!(graph["variables"], json!(["count"]));
    assert_eq!(scalar(graph, 0, "count"), 0);
    assert_eq!(graph["initial"], json!([0]));
    assert_eq!(graph["actions"].as_array().unwrap().len(), 1);
    assert_eq!(graph["actions"][0]["action"], "tick");
    assert!(graph["actions"][0]["line"].as_u64().unwrap() > 0);
    assert!(
        graph["edges"]
            .as_array()
            .unwrap()
            .chunks(3)
            .all(|edge| edge[2] == 0)
    );
    assert!(report.get("graph_omitted").is_none());
}
#[test]
fn graph_omission_reasons() {
    assert_eq!(
        check(&counter(3), 100, 10000, 0)["graph_omitted"],
        "not_requested"
    );
    let report = check(&counter(1001), 2000, 10000, 1);
    assert_eq!(report["graph"]["states"].as_array().unwrap().len(), 1002);
    assert!(report.get("graph_omitted").is_none());
    let report = check(&counter(1001), 5, 10000, 1);
    assert_eq!(report["graph_omitted"], "incomplete");
    assert!(report.get("graph").is_none());
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "NotChecked");
        assert!(job["matched"].is_null());
        assert_eq!(job["incomplete"]["budget"], "max_states");
        assert_eq!(job["incomplete"]["states"], 5);
        assert!(job["trace"].is_null());
    }
}
#[test]
fn whole_call_budget_lists_later_scenarios_as_not_run() {
    let text = counter(20) + "\nscenario alpha {}\nscenario beta {}";
    let report = check(&text, 5, 10000, 0);
    let jobs = report["jobs"].as_array().unwrap();
    assert!(
        jobs.iter()
            .any(|j| j["scenario"] == "alpha" && j["incomplete"]["states"] == 5),
        "{report}"
    );
    assert!(
        jobs.iter()
            .filter(|j| j["scenario"] == "beta")
            .all(|j| j["actual"] == "NotRun" && j["matched"].is_null())
    );
}
#[test]
fn whole_call_state_count_is_summed_across_completed_graphs() {
    let text = counter(3) + "\nscenario alpha {}\nscenario beta {}\nscenario gamma {}";
    let report = check(&text, 6, 10000, 0);
    assert!(
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .any(|j| j["scenario"] == "alpha" && j["actual"] == "Holds"),
        "{report}"
    );
    assert!(
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .any(|j| j["scenario"] == "beta" && j["incomplete"]["states"] == 6)
    );
    assert!(
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|j| j["scenario"] == "gamma")
            .all(|j| j["actual"] == "NotRun")
    );
}
#[test]
fn time_budget_is_incomplete_and_never_a_verdict() {
    let report = check(&counter(100000000), u32::MAX, 5, 1);
    let jobs = report["jobs"].as_array().unwrap();
    assert!(
        jobs.iter()
            .any(|j| j["incomplete"]["budget"] == "max_millis"),
        "{report}"
    );
    assert!(
        jobs.iter()
            .all(|j| j["matched"].is_null() && j["trace"].is_null())
    );
}
#[test]
fn zero_budgets_and_invalid_graph_are_diagnostics() {
    for (states, millis, graph) in [(0, 100, 0), (100, 0, 0), (100, 100, 2)] {
        let report = check(&counter(3), states, millis, graph);
        assert!(report["diagnostics"][0]["message"].is_string(), "{report}");
    }
}

#[test]
fn scenario_list_capacities_are_bound_to_values() {
    let text = "param seed: List(Bool)\nstate queue: List(Bool)\ninit { queue = seed }\nstep { next {} }\nscenario small { seed = [] }\nscenario large { seed = [True, False] }\nspec main {}";
    for (scenario, expected) in [("small", "1"), ("large", "7")] {
        let value: Value = serde_json::from_str(&talia::wasm::bound_json(
            &sources(text),
            Some(scenario.into()),
        ))
        .unwrap();
        assert_eq!(value["at_most"], expected, "{value}");
    }
}
#[test]
fn multiple_initial_states_obey_state_budget() {
    let text = "state count: 0..99\ninit { choose n in 0..99 { count = n } }\nstep { next {} }\nspec main {}";
    let report = check(text, 3, 10000, 1);
    assert!(
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .any(|j| j["incomplete"]["states"] == 3),
        "{report}"
    );
}

#[test]
fn range_endpoints_use_exact_arbitrary_precision() {
    let text = model("0..340282366920938463463374607431768211456", "0");
    assert_eq!(
        bound(&text)["at_most"],
        "340282366920938463463374607431768211457"
    );
    let text = "param limit: Int\nstate count: 0..limit\ninit { count = 0 }\nstep { next {} }\nscenario large { limit = 340282366920938463463374607431768211456 }\nspec main {}";
    assert_eq!(
        bound(text)["at_most"],
        "340282366920938463463374607431768211457"
    );
}

fn without_cli_fields(text: &str) -> String {
    let at = [",\"memory_default\":", ",\"optimize\":"]
        .iter()
        .filter_map(|field| text.find(field))
        .min();
    match at {
        Some(at) => format!("{}{}", &text[..at], &text[text.rfind('}').unwrap()..]),
        None => text.to_string(),
    }
}

fn strip_timing(value: &mut Value) {
    match value {
        Value::Object(fields) => {
            fields.remove("elapsed_ms");
            fields.remove("memory_default");
            fields.remove("optimize");
            for v in fields.values_mut() {
                strip_timing(v);
            }
        }
        Value::Array(items) => {
            for v in items {
                strip_timing(v);
            }
        }
        _ => {}
    }
}
#[test]
fn cli_and_wasm_wrapper_are_byte_equal_apart_from_timing() {
    use std::process::Command;
    let dir = std::env::temp_dir().join(format!("talia-w1-parity-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("w1.tal");
    let text = counter(8) + "\nscenario alpha {}\nscenario beta {}";
    std::fs::write(&path, &text).unwrap();
    let input = json!([{"name": path.to_str().unwrap(), "text": text}]).to_string();
    for (states, graph, scenario) in [
        (100, false, None),
        (100, true, Some("alpha")),
        (5, true, None),
    ] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_talia"));
        cmd.arg("check").arg(&path).args([
            "--json",
            "--deterministic",
            "--exact",
            "--max-states",
            &states.to_string(),
            "--max-millis",
            "10000",
        ]);
        if graph {
            cmd.arg("--graph");
        }
        if let Some(s) = scenario {
            cmd.args(["--scenario", s]);
        }
        let output = cmd.output().unwrap();
        let cli_text = String::from_utf8(output.stdout).unwrap();
        let wasm_text = talia::wasm::check_json(
            &input,
            scenario.map(str::to_owned),
            states,
            10000,
            u32::from(graph),
            0,
            1,
        );
        let mut cli: Value = serde_json::from_str(&cli_text).unwrap();
        let mut wasm: Value = serde_json::from_str(&wasm_text).unwrap();
        strip_timing(&mut cli);
        strip_timing(&mut wasm);
        assert_eq!(cli, wasm, "CLI {cli_text}\nwasm {wasm_text}");
        if states == 100 {
            assert_eq!(without_cli_fields(&cli_text), wasm_text);
        }
    }
    for (fixture, states) in [
        ("limit-one", 10),
        ("limit-one", 20),
        ("limit-one", 21),
        ("limit-one", 25),
        ("limit-one", 35),
        ("limit-one", 1000),
        ("neg-initial", 10),
        ("neg-initial", 21),
    ] {
        let limited =
            std::fs::read_to_string(format!("tests/fixtures/constraints/{fixture}.tal")).unwrap();
        std::fs::write(&path, &limited).unwrap();
        let input = json!([{"name": path.to_str().unwrap(), "text": limited}]).to_string();
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("check")
            .arg(&path)
            .args(["--json", "--deterministic", "--exact", "--max-states"])
            .arg(states.to_string())
            .args(["--max-millis", "10000"])
            .output()
            .unwrap();
        let cli_text = String::from_utf8(output.stdout).unwrap();
        let wasm_text = talia::wasm::check_json(&input, None, states, 10000, 0, 0, 1);
        let mut cli: Value = serde_json::from_str(&cli_text).unwrap();
        let mut wasm: Value = serde_json::from_str(&wasm_text).unwrap();
        strip_timing(&mut cli);
        strip_timing(&mut wasm);
        assert_eq!(
            cli, wasm,
            "{states} states: CLI {cli_text}\nwasm {wasm_text}"
        );
    }
    let scenarios = text;
    let text = counter(8).replace("count <= 8", "count < 3");
    std::fs::write(&path, &text).unwrap();
    let input = json!([{"name": path.to_str().unwrap(), "text": text}]).to_string();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(&path)
        .args(["--json", "--exact", "--workers", "1"])
        .args(["--max-states", "5", "--max-millis", "10000"])
        .output()
        .unwrap();
    let cli_text = String::from_utf8(output.stdout).unwrap();
    let wasm_text = talia::wasm::check_json(&input, None, 5, 10000, 0, 0, 0);
    let mut cli: Value = serde_json::from_str(&cli_text).unwrap();
    let mut wasm: Value = serde_json::from_str(&wasm_text).unwrap();
    strip_timing(&mut cli);
    strip_timing(&mut wasm);
    assert_eq!(cli, wasm, "CLI {cli_text}\nwasm {wasm_text}");
    let safe = cli["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "safe")
        .unwrap();
    assert_eq!(safe["actual"], "Counterexample", "{safe}");
    assert_eq!(safe["matched"], false, "{safe}");
    assert_eq!(safe["reason"], "search stopped", "{safe}");
    assert!(safe["trace"].is_object(), "{safe}");
    std::fs::write(&path, &scenarios).unwrap();
    let bad = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(&path)
        .args(["--max-states", "0"])
        .output()
        .unwrap();
    assert!(!bad.status.success());
    assert!(
        String::from_utf8(bad.stderr)
            .unwrap()
            .contains("positive integer")
    );
    let text = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(&path)
        .args(["--max-states", "5"])
        .output()
        .unwrap();
    let text = String::from_utf8(text.stdout).unwrap();
    assert!(text.contains("at most 18 states"), "{text}");
    assert!(text.contains("stopped at 5 states (incomplete)"), "{text}");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn fingerprint_graph_uses_captured_states_and_keeps_initial_markers() {
    let text = counter(4);
    let checked = talia::check::check(talia::parser::parse("w1.tal", &text).unwrap()).unwrap();
    let compilation = talia::backend::compile(&checked, "Model").unwrap();
    let report = talia::explore::check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &talia::explore::Options {
            graph: true,
            fingerprint: true,
            ..Default::default()
        },
        true,
    );
    let graph = report.graph.unwrap();
    assert_eq!(graph.states.len(), 5);
    assert_eq!(graph.edges.len(), 4);
    assert_eq!(graph.initial, [0]);
    assert_eq!(
        scalar(&serde_json::to_value(&graph).unwrap(), 4, "count"),
        4
    );
}

#[test]
fn bound_arithmetic_on_negative_and_empty_ranges() {
    for (ty, expected) in [
        ("-10..10", "21"),
        (
            "-1000000000000000000000000000000..1000000000000000000000000000000",
            "2000000000000000000000000000001",
        ),
    ] {
        assert_eq!(bound(&model(ty, "0"))["at_most"], expected);
    }
    let text = "const keys: Set(Int) = set.empty()\nstate table[keys]: Int\ninit { table |-> 0 }\nstep { next {} }\nspec main {}";
    assert_eq!(bound(text)["at_most"], "1");
}

#[test]
fn growing_list_does_not_hide_an_independent_finite_list() {
    let text = "state fixed: List(Bool)\nstate growing: List(Bool)\ninit { fixed = [True]\n growing = [] }\nstep { next { growing' = list.append(growing, False) } }\nspec main {}";
    let value = bound(text);
    assert_eq!(
        value["unbounded_by"].as_array().unwrap().len(),
        1,
        "{value}"
    );
    assert_eq!(value["unbounded_by"][0]["state"], "growing");
}
#[test]
fn graph_is_the_checked_view_quotient() {
    let text = include_str!("../../fixtures/constraints/view.tal");
    let report = check(text, 100, 10000, 1);
    let graph = &report["graph"];
    let states = graph["states"].as_array().unwrap();
    assert_eq!(states.len(), 3, "{report}");
    assert!((0..states.len()).all(|s| scalar(graph, s, "counter").as_u64().unwrap() < 3));
}
