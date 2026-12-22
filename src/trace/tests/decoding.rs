use super::*;

include!("decoding_outcomes.rs");

#[test]
fn initial_temporal_property_violation_is_named_and_has_its_initial_trace() {
    let (checked, build) =
        contract("tests/tlc-regression/test-model/DoInitFunctor__DoInitFunctorProperty/model.tal");
    let mut job = build
        .jobs
        .iter()
        .find(|job| job.kind == "temporal")
        .unwrap()
        .clone();
    let output = format!(
        "@!@!@STARTMSG 2108:1 @!@!@\nProperty {} is violated by the initial state:\nv_x = 9\n\n@!@!@ENDMSG 2108 @!@!@",
        job.checked_operator
    );
    assert_eq!(
        classify(Some(13), false, &output, &job),
        (Actual::Counterexample, None)
    );
    let trace = parse_trace(&output, &Decoder::new(&build, &checked)).unwrap();
    assert_eq!(trace.steps.len(), 1);
    assert!(trace.steps[0].initial);
    assert_eq!(trace.steps[0].changes[0].after, Value::Int("9".into()));
    job.checked_operator.push_str("_other");
    assert_eq!(
        classify(Some(13), false, &output, &job).0,
        Actual::ToolError
    );
    assert_eq!(classify(Some(13), true, &output, &job).0, Actual::Timeout);
}

#[test]
fn an_initial_temporal_violation_location_must_refer_to_a_reachable_operator_in_model() {
    let (_, build) = contract("tests/fixtures/contracts/tlc_initial_via_property.tal");
    let job = build.jobs.iter().find(|job| job.property == "t").unwrap();
    let sites = &build.tlc_property_sites[&job.checked_operator];
    let first = build
        .source
        .lines()
        .position(|line| line.starts_with("def_other =="))
        .unwrap()
        + 1;
    for (description, expected) in [
        (
            format!("line {first}, col 14 to line {first}, col 20 of module Model"),
            Actual::Counterexample,
        ),
        (
            format!("line {first}, col 14 to line {first}, col 20 of module Instance"),
            Actual::ToolError,
        ),
        ("line 1, col 1 of module Model".into(), Actual::ToolError),
        ("unrelated_operator".into(), Actual::ToolError),
    ] {
        let output = format!("Property {description} is violated by the initial state:\nv_k = 0");
        let messages = [tlc_output::Message {
            code: 2108,
            severity: 1,
            body: &output,
        }];
        assert_eq!(
            tlc_output::classify_in(Some(13), false, &messages, job, sites).0,
            expected,
            "{output}"
        );
    }
}

#[test]
fn parses_temporal_trace_with_decoded_enums_and_stuttering() {
    let (checked, build) = simple();
    let decoder = Decoder::new(&build, &checked);
    let mut decoded = parse_decoded_trace(
        include_str!("../../../tests/fixtures/traces/simple-temporal.log"),
        &decoder,
    )
    .unwrap();
    let trace = &decoded.trace;
    assert_eq!(trace.steps.len(), 2);
    assert_eq!(
        trace.steps[0].changes[1].after,
        Value::Map(vec![
            (Value::Int("0".into()), Value::Atom("Publish".into())),
            (Value::Int("1".into()), Value::Atom("Publish".into()))
        ])
    );
    assert_eq!(trace.steps[1].action.name, "publish_flag");
    assert_eq!(trace.end, Some(TraceEnd::Stuttering { step: 1 }));
    assert!(trace.steps[1].action.arguments.is_empty());
    let compilation = backend::compile(&checked, "Model").unwrap();
    explore::annotate_reconstructed_trace(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs[0].scenario,
        &mut decoded.trace,
        &decoded.states,
    );
    assert_eq!(
        decoded.trace.steps[1].action.arguments[0].value,
        Value::Int("0".into())
    );
}

#[test]
fn decodes_tlc_records_and_sequences_as_talia_values() {
    let fieldless = Value::Record("Ack".into(), vec![]);
    assert_eq!(fieldless.human(), "Ack");
    let json = serde_json::to_string(&fieldless).unwrap();
    assert!(json.contains("Ack"), "{json}");
    assert!(!json.contains("Ack()"), "{json}");

    let (messages, build) = contract("tests/fixtures/contracts/paxos_messages.tal");
    let decoder = Decoder::new(&build, &messages);
    let decoded = decoder.state_value("v_messages", "{[tag |-> \"Ack\"]}");
    assert_eq!(decoded.human(), "{Ack}");
    let json = serde_json::to_string(&decoded).unwrap();
    assert!(json.contains("Ack"), "{json}");
    assert!(!json.contains("Ack()"), "{json}");

    let (checked, build) = contract("tests/fixtures/contracts/records.tal");
    let decoder = Decoder::new(&build, &checked);
    let trace = parse_trace(
        include_str!("../../../tests/fixtures/traces/record-value.log"),
        &decoder,
    )
    .unwrap();
    let value = &trace.steps[0].changes[0].after;
    assert_eq!(
        value,
        &Value::Record(
            "Reply".into(),
            vec![
                ("process".into(), Value::Int("1".into())),
                ("code".into(), Value::Atom("Refused".into())),
                ("readable".into(), Value::Bool(false)),
            ],
        )
    );
    assert_eq!(
        value.human(),
        "Reply(process: 1, code: Refused, readable: False)"
    );

    let (checked, build) = contract("tests/fixtures/contracts/lists.tal");
    let decoder = Decoder::new(&build, &checked);
    let trace = parse_trace(
        include_str!("../../../tests/fixtures/traces/list-value.log"),
        &decoder,
    )
    .unwrap();
    let value = &trace.steps[0].changes[0].after;
    assert_eq!(
        value,
        &Value::List(vec![
            Value::Int("1".into()),
            Value::Int("2".into()),
            Value::Int("3".into()),
            Value::Int("4".into()),
        ])
    );
    assert_eq!(value.human(), "[1, 2, 3, 4]");
}

#[test]
fn parses_lasso_and_function_override_maps() {
    let (checked, build) = simple();
    let decoder = Decoder::new(&build, &checked);
    let trace = parse_trace(
        include_str!("../../../tests/fixtures/traces/simple-lasso.log"),
        &decoder,
    )
    .unwrap();
    assert_eq!(trace.end, Some(TraceEnd::Loop { step: 0 }));
    assert!(matches!(trace.steps[0].changes[0].after, Value::Map(_)));
}

#[test]
fn integer_range_map_tuples_decode_as_maps_and_recover_action_keys() {
    let path = "tests/fixtures/contracts/int_range_tuple_map.tal";
    let (checked, build) = contract(path);
    let decoder = Decoder::new(&build, &checked);
    let trace = parse_trace(
        include_str!("../../../tests/fixtures/traces/int-range-tuple-map.log"),
        &decoder,
    )
    .unwrap();
    assert_eq!(trace.steps[1].action.human(), "pay(1)");
    assert_eq!(
        trace.steps[1].changes,
        vec![Change {
            path: "status[1]".into(),
            before: Some(Value::Atom("Placed".into())),
            after: Value::Atom("Paid".into()),
            via: None,
        }]
    );
    assert_eq!(
        trace.steps[0].changes[0].after,
        Value::Map(vec![
            (Value::Int("1".into()), Value::Atom("Placed".into())),
            (Value::Int("2".into()), Value::Atom("Placed".into())),
        ])
    );
}

#[test]
fn fragment_writes_are_attributed_to_the_calling_action() {
    let path = "tests/fixtures/contracts/fragment_updates.tal";
    let (checked, build) = contract(path);
    let decoder = Decoder::new(&build, &checked);
    assert!(decoder.actions.iter().all(|action| {
        !["set_pair", "nested", "choose_z", "conditional"].contains(&action.name.as_str())
    }));
    let pair = decoder
        .actions
        .iter()
        .find(|action| action.name == "pair")
        .unwrap();
    assert_eq!(
        pair.writes,
        BTreeSet::from(["x".into(), "y".into(), "z".into()])
    );
    assert_eq!(decoder.action("action_pair", None, &[]).name, "pair");
}

#[test]
fn scalar_initial_state_is_reported_in_full() {
    let path = "tests/fixtures/contracts/deadlock.tal";
    let (checked, build) = contract(path);
    let decoder = Decoder::new(&build, &checked);
    let output = "@!@!@STARTMSG 2217:4 @!@!@\nState 1: <Initial predicate>\nv_phase = \"Phase.Waiting\"\n@!@!@ENDMSG 2217 @!@!@";
    let trace = parse_trace(output, &decoder).unwrap();
    assert_eq!(
        trace.steps[0].changes,
        vec![Change {
            path: "phase".into(),
            before: None,
            after: Value::Atom("Waiting".into()),
            via: None,
        }]
    );
}

#[test]
fn initial_state_invariant_violation_has_a_trace() {
    let path = "tests/fixtures/contracts/deadlock.tal";
    let (checked, build) = contract(path);
    let decoder = Decoder::new(&build, &checked);
    let output = "@!@!@STARTMSG 2107:1 @!@!@\nInvariant TaliaTypeOK is violated by the initial state:\nv_phase = \"Phase.Waiting\"\n\n@!@!@ENDMSG 2107 @!@!@";
    let trace = parse_trace(output, &decoder).unwrap();
    assert_eq!(trace.steps.len(), 1);
    assert!(trace.steps[0].initial);
}

#[test]
fn reconstructs_tlc_branch_only_from_a_unique_native_edge() {
    let path = "tests/fixtures/tool-structure.tal";
    let source = std::fs::read_to_string(path).unwrap();
    let declarations = parser::parse(path, &source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = report
        .jobs
        .iter()
        .find(|job| job.property == "stays_waiting")
        .unwrap();
    let mut trace = job.trace.clone().unwrap();
    trace.steps[1].branch = None;
    for change in &mut trace.steps[1].changes {
        change.via = None;
    }
    let states = vec![
        BTreeMap::from([
            ("pending".into(), Value::Int("1".into())),
            ("phase".into(), Value::Atom("Waiting".into())),
            ("retries".into(), Value::Int("0".into())),
            ("rounds".into(), Value::Int("0".into())),
        ]),
        BTreeMap::from([
            ("pending".into(), Value::Int("0".into())),
            ("phase".into(), Value::Atom("Idle".into())),
            ("retries".into(), Value::Int("1".into())),
            ("rounds".into(), Value::Int("1".into())),
        ]),
    ];
    explore::annotate_reconstructed_trace(
        &compilation.source,
        &checked,
        &job.scenario,
        &mut trace,
        &states,
    );
    assert_eq!(
        trace.steps[1].branch.as_deref(),
        Some("retries < max_retries")
    );
    assert_eq!(
        trace.steps[1]
            .changes
            .iter()
            .find(|change| change.path == "rounds")
            .and_then(|change| change.via.as_deref()),
        Some("finish_round")
    );
}

#[test]
fn tlc_traces_skip_unregistered_variables() {
    let (checked, build) = simple();
    let decoder = Decoder::new(&build, &checked);
    let fixture = include_str!("../../../tests/fixtures/traces/simple-temporal.log");
    let output = fixture.replace("/\\ v_published", "/\\ unregistered = 99\n/\\ v_published");
    assert_eq!(
        parse_trace(&output, &decoder),
        parse_trace(fixture, &decoder)
    );
    assert_eq!(
        decoder.state_value("unregistered", "99"),
        Value::Int("99".into())
    );
}

#[test]
fn map_deletions_replace_the_containing_map_without_changing_the_wire_type() {
    let key = Value::Int("0".into());
    let original = Value::Map(vec![(key.clone(), Value::Bool(false))]);
    for replacement in [
        Value::Map(vec![]),
        Value::Map(vec![(Value::Int("1".into()), Value::Bool(true))]),
    ] {
        let changes = state_changes(
            &BTreeMap::from([("m".into(), original.clone())]),
            &BTreeMap::from([("m".into(), replacement.clone())]),
            false,
        );
        assert_eq!(
            changes,
            vec![Change {
                path: "m".into(),
                before: Some(original.clone()),
                after: replacement,
                via: None
            }]
        );
    }
    let before = Value::Map(vec![(key.clone(), original.clone())]);
    let after = Value::Map(vec![(key, Value::Map(vec![]))]);
    let changes = state_changes(
        &BTreeMap::from([("m".into(), before)]),
        &BTreeMap::from([("m".into(), after)]),
        false,
    );
    assert_eq!(changes[0].path, "m[0]");
    assert_eq!(changes[0].before, Some(original));
    assert_eq!(changes[0].after, Value::Map(vec![]));
}

#[test]
fn a_string_with_the_text_of_an_enum_value_stays_a_string() {
    let source = "type Phase {\n  Waiting\n}\nstate name: String\nstate phase: Phase\n\
                  init {\n  name = \"Phase.Waiting\"\n  phase = Waiting\n}\n\
                  step { next {} }\nspec main {}\n";
    let checked = check::check(parser::parse("strings.tal", source).unwrap()).unwrap();
    let build = backend::emit(&checked, "Model").unwrap();
    let decoder = Decoder::new(&build, &checked);
    for text in ["Phase.Waiting", "Phase_Waiting"] {
        let quoted = format!("\"{text}\"");
        assert_eq!(
            decoder.state_value("v_name", &quoted),
            Value::String(text.into())
        );
        assert_eq!(
            decoder.state_value("v_phase", text),
            Value::Atom("Waiting".into())
        );
    }
}
