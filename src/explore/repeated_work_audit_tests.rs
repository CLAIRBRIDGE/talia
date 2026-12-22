use super::*;
use crate::{backend, check, parser};

fn compile(source: &str) -> (check::Checked, backend::Compilation) {
    let checked = check::check(parser::parse("repeated-work.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "RepeatedWork").unwrap();
    (checked, compilation)
}

const CHAIN: &str = "state n: Int\ninit { n = 0 }\naction advance { require n < 24\n next { n' = n + 1 } }\naction duplicate { require n < 24\n next { n' = n + 1 } }\nstep { choose { advance\n duplicate } }\ninvariant safe { n < 24 }\nspec main { allow Deadlock }\n";

#[test]
fn audit21_nested_field_reads_visit_each_projection_once() {
    let mut source = String::from("type R0 { R0(value: Int) }\n");
    for i in 1..24 {
        source.push_str(&format!("type R{i} {{ R{i}(value: R{}) }}\n", i - 1));
    }
    let path = format!("item{}", ".value".repeat(24));
    source.push_str(&format!("fn read(item: R23) -> Int {{ {path} }}\nstate n: Int\ninit {{ n = 0 }}\nstep {{ next {{}} }}\nspec main {{}}\n"));
    let (checked, compilation) = compile(&source);
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut value = Value::Int(7);
    for i in 0..24 {
        let owner = explorer.generated_symbols[format!("R{i}").as_str()];
        value = Value::Record(owner, arena.values(vec![value]));
    }
    let (parameters, body) = explorer
        .model
        .definitions
        .iter()
        .find_map(|definition| {
            if let DefinitionKind::Function { parameters, body } = &definition.kind {
                Some((parameters, *body))
            } else {
                None
            }
        })
        .unwrap();
    let mut environment = Environment::new(explorer.model.symbols.len());
    let mut cache = EvalCache::default();
    read_value::PROJECTION_READS.with(|count| count.set(0));
    for _ in 0..24 {
        environment[parameters[0].0] = Some(value);
        let read = explorer
            .eval_read(body, None, &mut environment, &mut cache)
            .unwrap();
        assert_eq!(read.get(&explorer, None, &environment), &Value::Int(7));
    }
    read_value::PROJECTION_READS.with(|count| assert!(count.get() <= 24 * 47));
}

#[test]
fn audit22_wide_record_metadata_uses_one_lookup_per_field() {
    let fields = (0..30)
        .rev()
        .map(|i| format!("f{i}: 0..40"))
        .collect::<Vec<_>>()
        .join(", ");
    let (checked, compilation) = compile(&format!(
        "type Wide {{ Wide({fields}) }}\nstate n: Int\ninit {{ n = 0 }}\nstep {{ next {{}} }}\nspec main {{}}\n"
    ));
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let owner = explorer.generated_symbols["Wide"];
    let order = explorer.record_orders[owner.0].as_ref().unwrap();
    let value = Value::Record(
        owner,
        arena.values(
            order
                .iter()
                .map(|source| Value::Int(*source as i64))
                .collect(),
        ),
    );
    value_types::FIELD_LOOKUPS.with(|count| count.set(0));
    for _ in 0..24 {
        assert_eq!(
            explorer.value_order(&ValueType::Record(owner), &value, &value),
            CmpOrdering::Equal
        );
        explorer
            .check_refinement(
                &ValueType::Record(owner),
                &core::Refinement::None,
                &value,
                None,
                &mut explorer.scenario_environment("main").unwrap(),
                &explorer.model.symbol(owner).origin,
                "record",
            )
            .unwrap();
        let trace::Value::Record(_, fields) = trace_value(&explorer, &value) else {
            panic!()
        };
        for (source, (name, value)) in fields.iter().enumerate() {
            assert_eq!(name, &format!("f{}", 29 - source));
            assert_eq!(value, &trace::Value::Int(source.to_string()));
            assert_eq!(
                explorer.constructor_positions[&(owner, "Wide".into())][name],
                explorer.record_positions[owner.0].as_ref().unwrap()[source]
            );
        }
    }
    value_types::FIELD_LOOKUPS.with(|count| assert_eq!(count.get(), 24 * 90));
}

#[test]
fn audit23_order_keys_prepare_shared_diamond_once() {
    let (checked, compilation) = compile(CHAIN);
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut diamond = Value::Int(0);
    for _ in 0..24 {
        diamond = Value::Tuple(arena.values(vec![diamond, diamond]));
    }
    let mut memo = order::Keys::default();
    order::KEY_PREPARATIONS.with(|count| count.set(0));
    let key = explorer.order_key(diamond, &mut memo);
    for _ in 0..24 {
        assert!(Arc::ptr_eq(&key, &explorer.order_key(diamond, &mut memo)));
    }
    order::KEY_PREPARATIONS.with(|count| assert_eq!(count.get(), 25));
    let values: Vec<_> = (0..20)
        .map(|i| {
            Value::Map(
                (0..20)
                    .map(|j| (Value::Int(j), Value::Int((i + j) % 20)))
                    .collect_map(&arena),
            )
        })
        .collect();
    let mut old = values.clone();
    old.sort_by(|a, b| explorer.tlc_order(a, b));
    let mut new = values;
    new.sort_by_cached_key(|v| explorer.order_key(*v, &mut memo));
    assert_eq!(old, new);
    let prepared = order::KEY_PREPARATIONS.with(|count| count.get());
    for _ in 0..24 {
        assert_eq!(
            new.iter()
                .min_by_key(|v| explorer.order_key(**v, &mut memo)),
            new.first()
        );
    }
    order::KEY_PREPARATIONS.with(|count| assert_eq!(count.get(), prepared));
}

#[test]
fn audit24_fingerprint_trace_replays_each_edge_once() {
    let (checked, compilation) = compile(CHAIN);
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let options = Options {
        workers: 1,
        deterministic: true,
        ..Options::default()
    };
    let exact = explore_graph(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        None,
        &options,
    );
    let compact = explore_graph(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        None,
        &Options {
            fingerprint: true,
            ..options
        },
    );
    assert_eq!(compact.states.len(), 25);
    graph_read::REPLAY_STEPS.with(|count| count.set(0));
    graph_read::REPLAY_ENCODINGS.with(|count| count.set(0));
    let actual = trace_values::graph_trace(&explorer, &compact, 24);
    assert_eq!(actual, trace_values::graph_trace(&explorer, &exact, 24));
    graph_read::REPLAY_STEPS.with(|count| assert_eq!(count.get(), 24));
    graph_read::REPLAY_ENCODINGS.with(|count| assert_eq!(count.get(), 48));
}

#[test]
fn audit25_converging_successors_share_exact_state_classification() {
    let source = "state n: Int\ninit { n = 0 }\nstep { next { n' = n + 2 } }\nderived bounded = n < 3\nderived projected = n % 2\ninvariant safe { n < 4 }\nspec main { constraint bounded\n view projected }\n";
    let (checked, compilation) = compile(source);
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let state = explorer.initial_states("main").unwrap().remove(0);
    let transition = explorer.successors("main", &state).unwrap().remove(0);
    let encoded = EncodedState::encode(&transition.successor);
    let mut environment = explorer.scenario_environment("main").unwrap();
    successor::CLASSIFICATIONS.with(|count| count.set(0));
    let seen = Visited::new(1, true);
    for stopped in [false, true] {
        for _ in 0..24 {
            let prepared = successor::prepare(
                &explorer,
                "main",
                "main",
                transition.clone(),
                stopped,
                &seen,
                None,
            )
            .unwrap();
            assert_eq!(prepared.stopped, stopped);
            let key = if stopped {
                encoded.clone()
            } else {
                EncodedState::encode(&State(vec![Value::Int(0)]))
            };
            assert_eq!(prepared.key, key.tagged(u8::from(stopped)));
            assert_eq!(
                explorer.cached_constraints("main", "main", &encoded),
                Some(vec![])
            );
        }
    }
    successor::CLASSIFICATIONS.with(|count| assert_eq!(count.get(), 1));
    for n in 0..600 {
        let state = State(vec![Value::Int(n)]);
        explorer
            .classify_successor(
                "main",
                "main",
                &state,
                &EncodedState::encode(&state),
                false,
                None,
                &mut environment,
            )
            .unwrap();
    }
    assert!(explorer.classifications.len() <= 512);
}
