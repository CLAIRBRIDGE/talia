use super::*;
use serde_json::Value as Json;

const FOLDER: &str = "tests/fixtures/trace_forms";

fn native_report(entry: &str) -> Report {
    let sources = ["counter.tal", "pair.tal", "single.tal", entry]
        .into_iter()
        .map(|file| {
            let text = std::fs::read_to_string(format!("{FOLDER}/{file}")).unwrap();
            (file.to_string(), text)
        })
        .collect::<BTreeMap<_, _>>();
    let provider = modules::FileMapProvider::new(sources).unwrap();
    let loaded = modules::load(&provider, entry).unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    explore::check(&compilation.source, &checked, &compilation.artifacts.jobs)
}

fn job<'a>(report: &'a Report, property: &str) -> &'a JobReport {
    report
        .jobs
        .iter()
        .find(|job| job.property == property)
        .unwrap_or_else(|| panic!("no job {property}: {:#?}", report.jobs))
}

fn json_action(json: &Json, property: &str) -> Json {
    let job = json["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap();
    job["trace"]["steps"][1]["action"].clone()
}

fn roles(action: &Json) -> Vec<(String, String)> {
    action["arguments"]
        .as_array()
        .unwrap()
        .iter()
        .map(|argument| {
            (
                argument["name"].as_str().unwrap().to_string(),
                argument["role"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn pairs(values: &[(&str, &str)]) -> Vec<(String, String)> {
    values
        .iter()
        .map(|(name, role)| (name.to_string(), role.to_string()))
        .collect()
}

#[test]
fn trace_step_of_an_instance_reads_with_its_index_and_without_choose_values() {
    let report = native_report("forms.tal");
    let json: Json = serde_json::from_str(&report.json()).unwrap();
    let text = report.human();
    let expected = [
        (
            "enum_index",
            "a[W2].bump(1)",
            Some("a[W2]"),
            pairs(&[("node", "index"), ("node", "argument"), ("w", "choose")]),
        ),
        (
            "range_index",
            "r[2].bump(1)",
            Some("r[2]"),
            pairs(&[("slot", "index"), ("node", "argument"), ("s", "choose")]),
        ),
        (
            "plain_instance",
            "p.bump(2)",
            Some("p"),
            pairs(&[("node", "argument")]),
        ),
        (
            "plain_action",
            "set(2)",
            None,
            pairs(&[("v", "argument"), ("k", "choose")]),
        ),
        ("inner_choose", "pick", None, pairs(&[("k", "choose")])),
    ];
    for (property, call, instance, arguments) in expected {
        let action = json_action(&json, property);
        assert_eq!(action["call"], call, "{property}: {action}");
        assert_eq!(
            action["instance"].as_str(),
            instance,
            "{property}: {action}"
        );
        assert_eq!(roles(&action), arguments, "{property}: {action}");
        assert!(action.get("arguments_known").is_none(), "{action}");
        assert!(
            text.contains(&format!("  1 {call} (")),
            "{property}:\n{text}"
        );
    }
    assert_eq!(json_action(&json, "enum_index")["name"], "a.bump");
    assert!(!report.json().contains("$index_"), "{}", report.json());
    assert!(!text.contains("$index_"), "{text}");
}

#[test]
fn trace_step_of_a_nested_instance_reads_with_the_index_of_its_level() {
    let report = native_report("nested.tal");
    let json: Json = serde_json::from_str(&report.json()).unwrap();
    for (property, call, instance, arguments) in [
        (
            "inner_index",
            "n.b[1].bump(3)",
            "n.b[1]",
            pairs(&[("j", "index"), ("node", "argument")]),
        ),
        (
            "outer_index",
            "m[2].b.bump(3)",
            "m[2].b",
            pairs(&[("i", "index"), ("node", "argument"), ("k", "choose")]),
        ),
    ] {
        let action = json_action(&json, property);
        assert_eq!(action["call"], call, "{property}: {action}");
        assert_eq!(action["instance"], instance, "{property}: {action}");
        assert_eq!(roles(&action), arguments, "{property}: {action}");
    }
}

#[test]
fn trace_step_with_unknown_arguments_prints_no_guessed_argument() {
    let report = native_report("forms.tal");
    let mut job = job(&report, "enum_index").clone();
    job.trace.as_mut().unwrap().steps[1]
        .action
        .arguments
        .clear();
    let shown = display_job(job, &report.names);
    let form = &shown.forms[1];
    assert_eq!(form.call, "a.bump");
    assert_eq!(form.instance, None);
    assert!(!form.arguments_known);
    let json = serde_json::to_value(&shown).unwrap();
    let action = &json["trace"]["steps"][1]["action"];
    assert_eq!(action["arguments_known"], false, "{action}");
    assert!(action.get("instance").is_none(), "{action}");
}

#[test]
fn trace_step_with_no_name_prints_no_name() {
    let mut report = native_report("forms.tal");
    let job = report
        .jobs
        .iter_mut()
        .find(|job| job.property == "plain_action")
        .unwrap();
    job.trace.as_mut().unwrap().steps[1].action = Action {
        name: String::new(),
        arguments: vec![],
        source: None,
    };
    let json: Json = serde_json::from_str(&report.json()).unwrap();
    let action = json_action(&json, "plain_action");
    assert_eq!(action["name"], "", "{action}");
    assert_eq!(action["call"], "", "{action}");
    assert_eq!(action["name_known"], false, "{action}");
    assert_eq!(action["arguments_known"], false, "{action}");
    let named = json_action(&json, "inner_choose");
    assert!(named.get("name_known").is_none(), "{named}");
    let text = report.human();
    assert!(text.contains("  1 (action not known)\n"), "{text}");
}

#[test]
fn trace_step_wire_adds_fields_and_keeps_every_step_field() {
    let report = native_report("forms.tal");
    let shown = display_job(job(&report, "enum_index").clone(), &report.names);
    let mut step = shown.trace.as_ref().unwrap().steps[1].clone();
    step.branch = Some("a.count[node] < 1".into());
    step.mapped = Some(BTreeMap::from([("a[W2]".into(), BTreeMap::new())]));
    let plain = serde_json::to_value(&step).unwrap();
    let mut wire = serde_json::to_value(step_wire::StepWire::new(&step, &shown.forms[1])).unwrap();
    let action = wire["action"].as_object_mut().unwrap();
    for added in ["call", "instance", "arguments_known", "name_known"] {
        action.remove(added);
    }
    for argument in action["arguments"].as_array_mut().unwrap() {
        assert!(argument.as_object_mut().unwrap().remove("role").is_some());
    }
    assert_eq!(wire, plain);
}

#[test]
fn trace_branch_names_the_index_by_its_authored_name() {
    assert_eq!(
        step_form::replace_word(
            "a.count[$index_node] < $index_node_2",
            "$index_node",
            "node"
        ),
        "a.count[node] < $index_node_2"
    );
    assert_eq!(
        step_form::replace_word("x$index_node", "$index_node", "node"),
        "x$index_node"
    );
}

#[test]
fn empty_tlc_functions_decode_as_maps_and_recover_insert_keys() {
    let (checked, build) = contract("tests/fixtures/contracts/dynamic_map_growth.tal");
    let decoder = Decoder::new(&build, &checked);
    let mut decoded = parse_decoded_trace(
        include_str!("../../../tests/fixtures/traces/empty-map-growth.log"),
        &decoder,
    )
    .unwrap();
    let initial = |name: &str| {
        decoded.trace.steps[0]
            .changes
            .iter()
            .find(|change| change.path == name)
            .unwrap()
            .after
            .human()
    };
    assert_eq!(initial("empty_map"), "{:}");
    assert_eq!(initial("grown"), "{:}");
    assert_eq!(initial("empty_list"), "[]");
    assert_eq!(
        decoded.trace.steps[1].changes,
        vec![Change {
            path: "grown[0]".into(),
            before: None,
            after: Value::Bool(false),
            via: None,
        }]
    );
    assert!(decoded.trace.steps[1].action.arguments.is_empty());
    let compilation = backend::compile(&checked, "Model").unwrap();
    explore::annotate_reconstructed_trace(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs[0].scenario,
        &mut decoded.trace,
        &decoded.states,
    );
    assert_eq!(decoded.trace.steps[1].action.human(), "grow(0)");
    assert_eq!(decoded.trace.steps[2].action.human(), "grow(1)");
}

#[test]
fn a_tlc_step_labeled_next_is_named_by_the_native_replay() {
    let (checked, build) = contract(&format!("{FOLDER}/forced_call.tal"));
    let line = 1 + build
        .source
        .lines()
        .position(|line| line.starts_with("Next =="))
        .unwrap();
    let state = |header: &str, g: &str| {
        format!(
            "@!@!@STARTMSG 2217:4 @!@!@\n{header}\n/\\ v_xs = <<5>>\n/\\ v_g = {g}\n\n@!@!@ENDMSG 2217 @!@!@\n"
        )
    };
    let output = state("1: <Initial predicate>", "<<<<0, 0>>, <<0, 0>>>>")
        + &state(
            &format!("2: <Next line {line}, col 1 to line {line}, col 9 of module Model>"),
            "<<<<1, 0>>, <<0, 0>>>>",
        );
    let mut decoded = parse_decoded_trace(&output, &Decoder::new(&build, &checked)).unwrap();
    assert_eq!(decoded.trace.steps[1].action.name, "");
    let compilation = backend::compile(&checked, "Model").unwrap();
    let scenario = &compilation.artifacts.jobs[0].scenario;
    crate::trace::apalache::name_steps(
        &compilation.source,
        &checked,
        scenario,
        &mut decoded,
        None,
        None,
    );
    explore::annotate_reconstructed_trace(
        &compilation.source,
        &checked,
        scenario,
        &mut decoded.trace,
        &decoded.states,
    );
    assert_eq!(decoded.trace.steps[1].action.human(), "keep(5)");
}

const SPANNING_STATES: &str =
    include_str!("../../../tests/fixtures/traces/spanning-mc-tlc-states.txt");

fn replay_spanning_states(output: &str) -> JobReport {
    let (checked, build) = contract("examples/public/ports/spanning/model.tal");
    let decoder = Decoder::new(&build, &checked);
    let mut decoded = parse_decoded_trace(output, &decoder).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.scenario == "mc_spanning" && job.property == "type_ok")
        .unwrap();
    let jobs = std::slice::from_ref(job);
    super::super::apalache::name_steps(
        &compilation.source,
        &checked,
        &job.scenario,
        &mut decoded,
        Some(&decoder),
        None,
    );
    explore::annotate_reconstructed_trace(
        &compilation.source,
        &checked,
        &job.scenario,
        &mut decoded.trace,
        &decoded.states,
    );
    let mut report = explore::check(&compilation.source, &checked, jobs);
    let result = &mut report.jobs[0];
    assert_eq!(result.actual, Actual::Counterexample);
    result.engine = "tlc".into();
    result.trace = Some(decoded.trace);
    result.replay = None;
    explore::replay_traces(&compilation.source, &checked, jobs, &mut report, &|_| {
        "1 worker".into()
    });
    report.jobs.remove(0)
}

#[test]
fn tlc_dispatch_labels_recover_the_spanning_leaf_actions() {
    let result = replay_spanning_states(SPANNING_STATES);
    assert_eq!(result.actual, Actual::Counterexample);
    assert!(result.replay.unwrap().checked);
    let steps = result.trace.unwrap().steps;
    assert_eq!(steps[1].action.human(), "send(P1)");
    assert_eq!(steps[2].action.human(), "update_prnt(P2, P1)");
}

#[test]
fn tlc_dispatch_labels_do_not_repair_an_invalid_state_or_invocation() {
    for (original, invalid) in [
        ("{<<Node_P1, Node_P2>>}", "{<<Node_P2, Node_P1>>}"),
        (
            "2: <action_next_for line",
            "2: <action_next_for(Node_P2, Node_P1) line",
        ),
        ("2: <action_next_for line", "2: <action_parent line"),
    ] {
        let output = SPANNING_STATES.replacen(original, invalid, 1);
        assert_ne!(output, SPANNING_STATES);
        let result = replay_spanning_states(&output);
        assert_eq!(result.actual, Actual::ToolError);
        let replay = result.replay.unwrap();
        assert!(!replay.checked);
        assert!(replay.fault.unwrap().starts_with("step 1 ("));
    }
}
