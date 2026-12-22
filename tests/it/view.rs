use crate::support;
use std::{fs, process::Command};
use support::parse_file;
use talia::{ast::DeclKind, check, parser, structure, view};

pub(crate) mod layout_order;
pub(crate) mod layout_random;
mod layout_route;
mod promise;
mod tag_machines;

#[test]
fn shared_expression_text_uses_valid_constructor_puns() {
    let source = parser::parse(
        "view-puns.tal",
        "const value = Snapshot(..old, acceptor: acceptor, ballot: current)\n",
    )
    .unwrap();
    let DeclKind::Const(value, _) = &source[0].kind else {
        panic!("constant")
    };
    assert_eq!(
        structure::expression_text(value),
        "Snapshot(..old, acceptor, ballot: current)"
    );
}

#[test]
fn shared_expression_text_prints_pick_in_prefix_form() {
    for (source, expected) in [
        (
            "const value = pick {n in nodes | n > 1}",
            "pick {n in nodes | n > 1}",
        ),
        ("const value = set.pick(nodes)", "pick nodes"),
        ("const value = pick (a union b)", "pick (a union b)"),
    ] {
        let parsed = parser::parse("view-pick.tal", &format!("{source}\n")).unwrap();
        let DeclKind::Const(value, _) = &parsed[0].kind else {
            panic!("constant")
        };
        assert_eq!(structure::expression_text(value), expected);
    }
}

#[test]
fn view_keeps_authored_summaries_when_backend_resolution_rejects_the_model() {
    let cases = [
        include_str!("../generated/corpus/crash_fuzz/002-view-overlapping-updates/main.tal"),
        include_str!("../generated/corpus/crash_fuzz/003-view-primed-cycle/main.tal"),
        include_str!("../generated/corpus/crash_fuzz/005-view-parameter-domains/main.tal"),
    ];
    let rejected = parser::parse(
        "view-recursion-decrease.tal",
        include_str!("../generated/corpus/crash_fuzz/004-view-recursion-decrease/main.tal"),
    )
    .and_then(check::check)
    .map(|_| ())
    .unwrap_err();
    assert!(
        rejected.message.contains("must shrink a parameter"),
        "{rejected}"
    );
    for (index, source) in cases.into_iter().enumerate() {
        let file = format!("view-lowering-error-{index}.tal");
        let authored = parser::parse(&file, source).unwrap();
        let checked = check::check(authored.clone()).unwrap();
        let model = view::analyze(&checked, &authored);
        assert_eq!(model.state_variables.len(), model.states.len());
        assert_eq!(
            model.actions.len(),
            authored
                .iter()
                .filter(|declaration| matches!(declaration.kind, DeclKind::Action(..)))
                .count()
        );
    }
}

#[test]
fn simple_has_the_expected_phase_transitions() {
    let source = parse_file("examples/public/drafts/simple.tal");
    let checked = check::check(source.clone()).unwrap();
    let model = view::analyze(&checked, &source);
    let phase = model
        .diagrams
        .iter()
        .find(|diagram| diagram.state == "phase")
        .unwrap();

    assert!(phase.initial.contains(&"Publish".into()));
    for (action, from, to) in [
        ("publish_flag", "Publish", "Observe"),
        ("observe_neighbor", "Observe", "Done"),
    ] {
        assert!(
            phase
                .edges
                .iter()
                .any(|edge| edge.action == action && edge.from == from && edge.to == to),
            "missing {from} -> {to} edge for {action}: {:?}",
            phase.edges
        );
    }

    let finished = phase
        .edges
        .iter()
        .find(|edge| edge.action == "finished")
        .expect("finished edge");
    assert_eq!(finished.from, "Done");
    assert_eq!(finished.to, "Done");
    assert!(finished.preserves);
    assert_eq!(finished.qualifier.as_deref(), Some("all"));

    let json: serde_json::Value =
        serde_json::from_str(&view::json(&model, &["simple.tal".into()])).unwrap();
    let edge = json["machines"][0]["edges"]
        .as_array()
        .unwrap()
        .iter()
        .find(|edge| edge["action"] == "finished")
        .unwrap();
    assert_eq!(edge["from"], "Done");
    assert_eq!(
        edge["to"],
        serde_json::json!({"kind": "state", "name": "Done"})
    );
    assert_eq!(edge["preserves"], true);
    assert_eq!(edge["qualifier"], "all");
    let html = view::render(&model, "simple.tal", &["simple.tal".into()], false);
    assert!(html.contains("finished (when all are Done)"));
    assert!(html.contains("when all are Done"));
}

#[test]
fn helper_arguments_are_substituted_before_direct_guard_equalities() {
    let text = r#"
type Phase {
  Ready
  Done
}
const workers = set.of(0)
state phase[workers]: Phase
init { phase |-> Ready }
fn is_phase(phases, expected) { phases[0] == expected }
action finish {
  require is_phase(phase, Ready)
  next { phase'[0] = Done }
}
step { finish }
"#;
    let source = talia::parser::parse("helper.tal", text).unwrap();
    let checked = check::check(source.clone()).unwrap();
    let model = view::analyze(&checked, &source);
    let edge = model.diagrams[0]
        .edges
        .iter()
        .find(|edge| edge.action == "finish")
        .unwrap();
    assert_eq!((edge.from.as_str(), edge.to.as_str()), ("Ready", "Done"));
    assert_eq!(edge.qualifier, None);
}

#[test]
fn environment_actions_are_flagged_in_model_json() {
    let declarations = support::parse_file("tests/fixtures/contracts/env_fairness.tal");
    let checked = talia::check::check(declarations.clone()).unwrap();
    let json: serde_json::Value = serde_json::from_str(&talia::view::json(
        &talia::view::analyze(&checked, &declarations),
        &[],
    ))
    .unwrap();
    let deliver = json["actions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|action| action["name"] == "deliver")
        .unwrap();
    assert_eq!(deliver["env"], true);
}

#[test]
fn option_type_shorthand_uses_canonical_type_text_in_view() {
    let text = "state optional: Int?\nstate nested: Int??\ninit { optional = None\nnested = None }\nstep { next {} }\nspec main {}\n";
    let declarations = parser::parse("option-view.tal", text).unwrap();
    let checked = check::check(declarations.clone()).unwrap();
    let model = view::analyze(&checked, &declarations);
    assert_eq!(model.states[0].type_text.as_deref(), Some("Option(Int)"));
    assert_eq!(
        model.states[1].type_text.as_deref(),
        Some("Option(Option(Int))")
    );
}

#[test]
fn jugs_uses_the_action_data_flow_fallback() {
    let source = parse_file("examples/public/drafts/jugs.tal");
    let checked = check::check(source.clone()).unwrap();
    let model = view::analyze(&checked, &source);
    let html = view::render(&model, "jugs.tal", &["jugs.tal".into()], false);

    assert!(model.diagrams.is_empty());
    assert!(model.actions.iter().any(|action| {
        action.name == "pour_small_into_big"
            && action.reads == ["big", "small"]
            && action.writes == ["big", "small"]
    }));
    assert!(html.contains("<h2>Action data flow</h2>"));
    assert!(html.contains("pour_small_into_big"));
}

#[test]
fn imported_file_view_titles_and_cli_output_describe_the_rendering() {
    let output = std::env::temp_dir().join(format!("talia-view-{}.html", std::process::id()));
    let result = Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args([
            "view",
            "examples/public/drafts/simple-execution.tal",
            "--out",
        ])
        .arg(&output)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(String::from_utf8_lossy(&result.stdout).contains("Rendered 1 diagram into"));
    let html = fs::read_to_string(&output).unwrap();
    assert!(html.contains("<title>simple-execution.tal</title>"));
    assert!(html.contains("<h1>simple-execution.tal</h1>"));
    assert!(html.contains("<details class=sources><summary>2 source files</summary>"));
    assert!(html.contains("examples/public/drafts/simple.tal</li>"));
    assert!(html.contains("examples/public/drafts/simple-execution.tal</li>"));
    assert!(html.contains("class=node-source href=\"file://"));
    assert!(html.contains("/examples/public/drafts/simple.tal#L"));
    assert!(html.contains("class=edge-source href=\"file://"));
    fs::remove_file(output).unwrap();

    let scenario =
        std::env::temp_dir().join(format!("talia-view-scenario-{}.html", std::process::id()));
    let result = Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args([
            "view",
            "examples/public/drafts/simple-execution.tal",
            "--scenario",
            "two_workers",
            "--out",
        ])
        .arg(&scenario)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let html = fs::read_to_string(&scenario).unwrap();
    assert!(html.contains(">phase[0]</a>"));
    assert!(html.contains(">phase[1]</a>"));
    assert!(!html.contains("Generic per-key diagram"));
    fs::remove_file(scenario).unwrap();

    let fallback =
        std::env::temp_dir().join(format!("talia-view-fallback-{}.html", std::process::id()));
    let result = Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .args(["view", "examples/public/drafts/jugs.tal", "--out"])
        .arg(&fallback)
        .output()
        .unwrap();
    assert!(result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stdout).contains("Rendered action data-flow view into")
    );
    fs::remove_file(fallback).unwrap();
}

#[test]
fn map_state_uses_generic_and_selected_scenario_instance_lanes() {
    let source = parse_file("tests/fixtures/contracts/int_range_tuple_map.tal");
    let checked = check::check(source.clone()).unwrap();

    let generic = view::analyze(&checked, &source);
    let status = generic
        .diagrams
        .iter()
        .find(|diagram| diagram.state == "status")
        .unwrap();
    assert!(status.map);
    assert!(status.instances.generic);
    assert_eq!(status.instances.keys, ["key"]);
    let html = view::render(&generic, "orders.tal", &["orders.tal".into()], false);
    assert!(html.contains(">status[key]</a>"));
    assert!(html.contains("Generic per-key diagram; select one scenario"));

    let selected = view::analyze_scenario(&checked, &source, Some("two_orders"), &[]);
    let status = selected
        .diagrams
        .iter()
        .find(|diagram| diagram.state == "status")
        .unwrap();
    assert_eq!(status.instances.keys, ["1", "2"]);
    assert_eq!(status.instances.total, 2);
    assert!(!status.instances.generic);
    let html = view::render(&selected, "orders.tal", &["orders.tal".into()], false);
    assert!(html.contains(">status[1]</a>"));
    assert!(html.contains(">status[2]</a>"));
}

#[test]
fn constant_map_domains_are_capped_with_an_explicit_total() {
    let small = r#"
type Worker {
  Ada
  Bob
}
type Phase {
  Ready
  Done
}
const workers = set.of(Ada, Bob)
state phase[workers]: Phase
init { phase |-> Ready }
step { next {} }
"#;
    let source = talia::parser::parse("small-workers.tal", small).unwrap();
    let checked = check::check(source.clone()).unwrap();
    let model = view::analyze(&checked, &source);
    assert_eq!(model.diagrams[0].instances.keys, ["Ada", "Bob"]);
    let html = view::render(
        &model,
        "small-workers.tal",
        &["small-workers.tal".into()],
        false,
    );
    assert!(html.contains(">phase[Ada]</a>"));
    assert!(html.contains(">phase[Bob]</a>"));

    let text = r#"
type Phase {
  Ready
  Done
}
const workers = 0..9
state phase[workers]: Phase
init { phase |-> Ready }
action finish(id) {
  require phase[id] == Ready
  next { phase'[id] = Done }
}
step { choose id in workers { finish(id) } }
"#;
    let source = talia::parser::parse("many-workers.tal", text).unwrap();
    let checked = check::check(source.clone()).unwrap();
    let model = view::analyze(&checked, &source);
    let phase = &model.diagrams[0];
    assert_eq!(phase.instances.total, 10);
    assert_eq!(phase.instances.keys.len(), 8);
    let html = view::render(
        &model,
        "many-workers.tal",
        &["many-workers.tal".into()],
        false,
    );
    assert!(html.contains("10 instances, showing first 8."));
    assert!(html.contains(">phase[7]</a>"));
    assert!(!html.contains(">phase[8]</a>"));
}

#[test]
fn fragments_are_attributed_to_the_calling_actions() {
    let source = parse_file("tests/fixtures/contracts/fragment_updates.tal");
    let checked = check::check(source.clone()).unwrap();
    let model = view::analyze(&checked, &source);
    assert!(model.actions.iter().all(|action| {
        !["set_pair", "nested", "choose_z", "conditional"].contains(&action.name.as_str())
    }));
    let pair = model
        .actions
        .iter()
        .find(|action| action.name == "pair")
        .unwrap();
    assert_eq!(pair.writes, ["x", "y", "z"]);
}

#[test]
fn action_edges_group_when_updates_and_conditional_writes() {
    let source = parse_file("tests/fixtures/tool-structure.tal");
    let checked = check::check(source.clone()).unwrap();
    let model = view::analyze(&checked, &source);
    let timeout = model
        .actions
        .iter()
        .find(|action| action.name == "timeout")
        .unwrap();
    assert_eq!(timeout.edges.len(), 2, "{:?}", timeout.edges);
    assert_eq!(
        timeout.edges[0].condition.as_deref(),
        Some("retries < max_retries")
    );
    assert_eq!(timeout.edges[1].condition.as_deref(), Some("else"));
    assert!(timeout.edges[0].delta.iter().any(|group| {
        group.via.as_deref() == Some("finish_round") && group.writes == ["rounds'"]
    }));
    assert!(timeout.edges[0].delta.iter().any(|group| {
        group
            .writes
            .contains(&"phase' = Idle if pending' == 0".into())
    }));

    let html = view::render(
        &model,
        "tool-structure.tal",
        &["tool-structure.tal".into()],
        false,
    );
    assert!(html.contains("[retries &lt; max_retries]"), "{html}");
    assert!(html.contains("[else]"), "{html}");
    assert!(
        html.contains("phase&#39; = Idle if pending&#39; == 0"),
        "{html}"
    );
    assert!(html.contains("via finish_round"), "{html}");

    let json = view::json(&model, &[]);
    assert!(
        json.contains("\"condition\":{\"source\":\"retries < max_retries\""),
        "{json}"
    );
    assert!(json.contains("\"via\":\"finish_round\""), "{json}");
}

fn view_text(path: &str) -> String {
    view_text_with(path, &[])
}

fn view_text_with(path: &str, flags: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("view")
        .args(flags)
        .arg(path)
        .env("NO_COLOR", "1")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn view_without_out_prints_branch_edges_and_deltas() {
    assert_eq!(
        view_text("tests/fixtures/tool-structure.tal"),
        fs::read_to_string("tests/fixtures/view-text/tool-structure.txt").unwrap()
    );
}

#[test]
fn view_text_shows_message_flow_collapsed_keys_and_property_reads() {
    let text = view_text("tests/fixtures/paxos-view.tal");
    assert_eq!(
        text,
        fs::read_to_string("tests/fixtures/view-text/paxos.txt").unwrap()
    );
    assert!(
        text.contains("phase1a ─Prepare→ phase1b ─Promise→ phase2a ─Accept→ phase2b ─Accepted→")
    );
    let full = view_text_with("tests/fixtures/paxos-view.tal", &["--full"]);
    assert_eq!(
        full.matches("max_value[acceptors]: Value").count(),
        1,
        "{full}"
    );
    assert!(!text.contains("reads no state"), "{text}");
}

#[test]
fn view_watch_needs_an_output_file() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["view", "tests/fixtures/tool-structure.tal", "--watch"])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("--watch needs --out"));
}

#[test]
fn view_full_shows_the_whole_delta_on_machine_edges() {
    for (source, golden) in [
        (
            "tests/fixtures/tool-structure.tal",
            "tool-structure-full.txt",
        ),
        ("tests/fixtures/paxos-view.tal", "paxos-full.txt"),
    ] {
        let full = view_text_with(source, &["--full"]);
        assert_eq!(
            full,
            fs::read_to_string(format!("tests/fixtures/view-text/{golden}")).unwrap(),
            "{source}"
        );
        let narrow = view_text(source);
        let actions = |text: &str| text[text.find("\nActions\n").unwrap()..].to_string();
        assert_eq!(actions(&full), actions(&narrow), "{source}");
    }
}

#[test]
fn view_full_is_rejected_with_html_output() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "view",
            "--full",
            "--out",
            "unused.html",
            "tests/fixtures/tool-structure.tal",
        ])
        .output()
        .unwrap();
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("--full applies to text output"));
}

#[test]
fn view_card_lists_each_binder_of_a_choose() {
    let text = view_text("tests/fixtures/card-binders.tal");
    assert!(
        text.contains(
            "  promise\n  ├─ takes    acceptor in acceptors\n  │           Prepare(ballot) from messages\n"
        ),
        "{text}"
    );
}

#[test]
fn view_card_shows_tuple_binders_and_tuple_writes() {
    let text = view_text("tests/fixtures/card-tuples.tal");
    assert!(text.contains("├─ takes    (from, to) in edges\n"), "{text}");
    assert!(text.contains("visited' adds (from, to)\n"), "{text}");
}

fn relative_paths(value: serde_json::Value) -> serde_json::Value {
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/");
    match value {
        serde_json::Value::String(text) => {
            serde_json::Value::String(text.strip_prefix(root).unwrap_or(&text).to_string())
        }
        serde_json::Value::Array(items) => items.into_iter().map(relative_paths).collect(),
        serde_json::Value::Object(fields) => fields
            .into_iter()
            .map(|(key, value)| (key, relative_paths(value)))
            .collect(),
        other => other,
    }
}

#[test]
fn view_json_is_talia_view_v1() {
    for (source, golden) in [
        ("tests/fixtures/paxos-view.tal", "paxos.json"),
        ("tests/fixtures/tool-structure.tal", "tool-structure.json"),
    ] {
        let printed = view_text_with(source, &["--json"]);
        assert!(
            printed.ends_with('\n') && printed.lines().count() == 1,
            "{source}"
        );
        let actual = relative_paths(serde_json::from_str(&printed).unwrap());
        let expected: serde_json::Value = serde_json::from_str(
            &fs::read_to_string(format!("tests/fixtures/view-json/{golden}")).unwrap(),
        )
        .unwrap();
        assert_eq!(actual, expected, "{source}");
        assert_eq!(actual["format"], "talia-view-v1");
    }
}

#[test]
fn view_json_property_body_is_the_authored_source_slice() {
    let path = "examples/public/ports/tcp/model.tal";
    let text = fs::read_to_string(path).unwrap();
    let json: serde_json::Value = serde_json::from_str(&view_text_with(path, &["--json"])).unwrap();
    let property = |name: &str| {
        json["properties"]
            .as_array()
            .unwrap()
            .iter()
            .find(|property| property["name"] == name)
            .unwrap_or_else(|| panic!("property {name}"))
            .clone()
    };
    let slice = |source: &serde_json::Value| {
        let offset = |key: &str| source["span"][key].as_u64().unwrap() as usize;
        let cut = &text[offset("start")..offset("end")];
        assert_eq!(source["source"], cut, "{source}");
        cut.to_string()
    };

    let type_ok = property("type_ok");
    assert_eq!(
        slice(&type_ok["body"]),
        "all p in peers {\n    connstate[p] in states && list.to_set(network[p]) subseteq messages\n  }"
    );
    assert!(type_ok.get("parts").is_none(), "{type_ok}");

    let prop = property("prop");
    assert!(
        slice(&prop["body"]).starts_with("always {\n    all p in peers {\n"),
        "{prop}"
    );
    let parts = prop["parts"].as_array().unwrap();
    assert_eq!(
        parts
            .iter()
            .map(|part| part["operator"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["always", "eventually"]
    );
    assert!(
        slice(&parts[0]["body"])
            .starts_with("all p in peers {\n      connstate[p] == SynSent => eventually {"),
        "{prop}"
    );
    assert_eq!(
        slice(&parts[1]["body"]),
        "connstate[p] in {Established, Listen, Closed}"
    );
}

#[test]
fn paxos_flow_names_property_readers_and_hides_the_trivial_machine() {
    let text = view_text("tests/fixtures/paxos-view.tal");
    assert!(
        text.contains("Accepted is read only by properties agreement, inv, value_can_be_chosen"),
        "{text}"
    );
    assert!(
        text.contains("max_value: any → value only, hidden; --full shows it"),
        "{text}"
    );
    let full = view_text_with("tests/fixtures/paxos-view.tal", &["--full"]);
    assert!(full.contains("any ──phase2b──▶ value"), "{full}");
    let json: serde_json::Value = serde_json::from_str(&view_text_with(
        "tests/fixtures/paxos-view.tal",
        &["--json"],
    ))
    .unwrap();
    assert_eq!(json["machines"][0]["trivial"], true);
    let accepted = json["flow"]
        .as_array()
        .unwrap()
        .iter()
        .find(|flow| flow["message"] == "Accepted")
        .unwrap();
    assert_eq!(
        accepted["read_by"],
        serde_json::json!([
            {"kind": "property", "name": "agreement", "how": "reads"},
            {"kind": "property", "name": "inv", "how": "reads"},
            {"kind": "property", "name": "value_can_be_chosen", "how": "reads"},
        ])
    );
}

#[test]
fn view_html_embeds_the_view_json() {
    let source = support::parse_file("tests/fixtures/tool-structure.tal");
    let checked = check::check(source.clone()).unwrap();
    let model = view::analyze(&checked, &source);
    let html = view::render(
        &model,
        "tool-structure.tal",
        &["tool-structure.tal".into()],
        false,
    );
    let start = html
        .find("<script type=application/json id=talia-view>")
        .expect("embedded view JSON")
        + "<script type=application/json id=talia-view>".len();
    let end = start + html[start..].find("</script>").unwrap();
    let embedded: serde_json::Value = serde_json::from_str(&html[start..end]).unwrap();
    assert_eq!(embedded["format"], "talia-view-v1");
    assert_eq!(embedded["files"], serde_json::json!(["tool-structure.tal"]));
}

#[test]
fn view_html_tcp_diagram_has_no_overlapping_edge_labels_and_left_aligned_deltas() {
    let source = support::parse_file("examples/public/ports/tcp/model.tal");
    let checked = check::check(source.clone()).unwrap();
    let model = view::analyze(&checked, &source);
    let html = view::render(
        &model,
        "tcp/model.tal",
        &["examples/public/ports/tcp/model.tal".into()],
        false,
    );

    assert!(html.contains(".edge-row>span:last-child{text-align:right}"));
    assert!(!html.contains(".edge-row span:last-child{text-align:right}"));

    let svg_start = html.find("<svg ").expect("diagram svg");
    let svg_end = svg_start + html[svg_start..].find("</svg>").expect("end svg");
    let svg = &html[svg_start..svg_end];

    let mut boxes: Vec<(f64, f64, f64, f64, String)> = Vec::new();
    let needle = "<text class=edge-label x=\"";
    let mut rest = svg;
    while let Some(pos) = rest.find(needle) {
        rest = &rest[pos + needle.len()..];
        let x_end = rest.find('"').unwrap();
        let x: f64 = rest[..x_end].parse().unwrap();
        let y_prefix = "\" y=\"";
        let y_pos = rest.find(y_prefix).unwrap() + y_prefix.len();
        rest = &rest[y_pos..];
        let y_end = rest.find('"').unwrap();
        let y: f64 = rest[..y_end].parse().unwrap();
        let text_start = rest.find('>').unwrap() + 1;
        let text_end = rest.find("</text>").unwrap();
        let text = rest[text_start..text_end].to_string();
        rest = &rest[text_end + "</text>".len()..];

        let half_w = (text.chars().count() as f64 * 6.8 + 8.0) * 0.5;
        boxes.push((x - half_w, y - 12.0, x + half_w, y + 4.0, text));
    }
    assert!(
        boxes.len() >= 10,
        "expected TCP connstate diagram to draw edge labels, got {}",
        boxes.len()
    );
    for i in 0..boxes.len() {
        for j in (i + 1)..boxes.len() {
            let a = &boxes[i];
            let b = &boxes[j];
            let overlaps = a.0 < b.2 && b.0 < a.2 && a.1 < b.3 && b.1 < a.3;
            assert!(
                !overlaps,
                "overlapping TCP diagram labels: {:?} ({:.1},{:.1}..{:.1},{:.1}) vs {:?} ({:.1},{:.1}..{:.1},{:.1})",
                a.4, a.0, a.1, a.2, a.3, b.4, b.0, b.1, b.2, b.3
            );
        }
    }
}

#[test]
fn view_json_rejects_html_output() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "view",
            "--json",
            "--out",
            "unused.html",
            "tests/fixtures/tool-structure.tal",
        ])
        .output()
        .unwrap();
    assert!(!output.status.success());
}

fn run_talia(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn view_graph_matches_native_state_count_and_marks_violations() {
    let model = "examples/public/ports/DieHard/model.tal";
    let output = run_talia(&["view", "--json", "--graph", "--max-states", "1000", model]);
    assert!(output.status.success(), "{:?}", output);
    let view: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let graph = &view["graph"];
    let check = run_talia(&["check", model, "--engine", "native", "--json"]);
    let report: serde_json::Value = serde_json::from_slice(&check.stdout).unwrap();
    let states = report["jobs"][0]["states"].as_u64().unwrap();
    assert_eq!(graph["states"].as_array().unwrap().len() as u64, states);
    assert_eq!(graph["scenario"], "main");
    assert!(!graph["initial"].as_array().unwrap().is_empty());
    assert!(!graph["edges"].as_array().unwrap().is_empty());
    let violating = graph["states"]
        .as_array()
        .unwrap()
        .iter()
        .any(|state| state["marks"] == serde_json::json!(["not_solved"]));
    assert!(violating, "the solving state is marked");
}

#[test]
fn view_graph_above_the_cap_stops_without_a_partial_graph() {
    let output = run_talia(&[
        "view",
        "--graph",
        "--max-states",
        "3",
        "examples/public/ports/DieHard/model.tal",
    ]);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    let message = String::from_utf8_lossy(&output.stderr);
    assert!(
        message.contains("exceeds --max-states 3") && message.contains("at least 4 states"),
        "{message}"
    );
}

#[test]
fn view_graph_text_lists_states_and_labelled_edges() {
    let output = run_talia(&["view", "--graph", "examples/public/ports/DieHard/model.tal"]);
    assert!(output.status.success(), "{:?}", output);
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(
        text.contains(
            "State graph, scenario main: 16 states, 96 labelled transitions (74 distinct state pairs)"
        ),
        "{text}"
    );
    assert!(text.contains("s0: ") && text.contains("[initial"), "{text}");
    assert!(text.contains("──") && text.contains("──▶ s"), "{text}");
    assert!(text.contains("violates not_solved"), "{text}");
}

#[test]
fn view_graph_options_need_graph() {
    let output = run_talia(&[
        "view",
        "--max-states",
        "5",
        "examples/public/ports/DieHard/model.tal",
    ]);
    assert!(!output.status.success());
}

#[test]
fn view_json_lists_reach_properties_with_reads_and_body() {
    let path = "examples/public/ports/Paxos/model.tal";
    let json: serde_json::Value = serde_json::from_str(&view_text_with(path, &["--json"])).unwrap();
    let reach = json["properties"]
        .as_array()
        .unwrap()
        .iter()
        .find(|property| property["name"] == "value_can_be_chosen")
        .expect("reach property in view JSON");
    assert_eq!(reach["kind"], "reach", "{reach}");
    assert!(reach.get("parts").is_none(), "{reach}");
    assert!(
        reach["reads"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v == "messages"),
        "{reach}"
    );
    assert!(
        reach["body"]["source"].as_str().unwrap().contains("chosen"),
        "{reach}"
    );
}

#[test]
fn the_watch_messages_are_sentences_with_no_dot_between_items() {
    let source = parse_file("examples/public/drafts/jugs.tal");
    let checked = check::check(source.clone()).unwrap();
    let model = view::analyze(&checked, &source);
    let html = view::render(&model, "jugs.tal", &["jugs.tal".into()], true);
    assert!(
        html.contains(
            "<p class=status>Watching source files. The page refreshes every second.</p>"
        )
    );
    let error = view::render_error(
        "jugs.tal",
        &["jugs.tal".into()],
        "jugs.tal:1:1: error",
        true,
    );
    assert!(error.contains("<h2>Source error: the diagram could not be regenerated</h2>"));
    assert!(error.contains("<p class=status>Still watching. Save a valid model to retry.</p>"));
    for page in [html, error] {
        assert!(!page.contains('·') && !page.contains('•') && !page.contains("eyebrow"));
    }
}
