use super::*;
use crate::{backend, check, parser};

#[test]
fn nested_reads_borrow_state_and_parameter_elements() {
    let source = r#"
fn lookup(values: Map(Int, Map(Int, String)), key: Int) -> String { values[key + 1][2] }
state values: Map(Int, Map(Int, String))
init { values = {1: {2: "kept"}} }
step { next {} }
invariant correct { values[1][2] == lookup(values, 0) }
spec main {}
"#;
    let checked = check::check(parser::parse("borrowed.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let arena = crate::explore::ValueArena::default();
    let mut explorer = Explorer::new(&compilation.source, &checked, &arena);
    explorer.no_read_owned = true;
    explorer.compiled = compiled_eval::compile(&explorer);
    let nested = Value::Map(
        [(
            Value::Int(1),
            Value::Map(
                [(Value::Int(2), Value::String(arena.string("kept")))]
                    .into_iter()
                    .collect_map(&arena),
            ),
        )]
        .into_iter()
        .collect_map(&arena),
    );
    let state = State(vec![nested]);
    let mut environment = Environment::new(explorer.model.symbols.len());
    let mut cache = EvalCache::default();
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
    environment[parameters[0].0] = Some(nested);
    environment[parameters[1].0] = Some(Value::Int(0));
    let borrowed = explorer
        .eval_read(body, Some(&state), &mut environment, &mut cache)
        .unwrap();
    let Value::Map(map) = environment[parameters[0].0].as_ref().unwrap() else {
        unreachable!()
    };
    let Value::Map(inner) = map.get(&Value::Int(1)).unwrap() else {
        unreachable!()
    };
    assert!(std::ptr::eq(
        borrowed.get(&explorer, Some(&state), &environment),
        inner.get(&Value::Int(2)).unwrap()
    ));
    let state_index = explorer
        .model
        .expressions
        .iter()
        .enumerate()
        .find_map(|(id, expression)| {
            let ExprKind::Index(base, _) = expression.kind else {
                return None;
            };
            let ExprKind::Index(root, _) = explorer.model.expression(base).kind else {
                return None;
            };
            let ExprKind::Name(symbol) = explorer.model.expression(root).kind else {
                return None;
            };
            explorer.state_indices[symbol.0].map(|_| ExprId(id))
        })
        .unwrap();
    let borrowed = explorer
        .eval_read(state_index, Some(&state), &mut environment, &mut cache)
        .unwrap();
    let Value::Map(map) = &state.0[0] else {
        unreachable!()
    };
    let Value::Map(inner) = map.get(&Value::Int(1)).unwrap() else {
        unreachable!()
    };
    assert!(std::ptr::eq(
        borrowed.get(&explorer, Some(&state), &environment),
        inner.get(&Value::Int(2)).unwrap()
    ));
    assert_eq!(cache.expression_depth, 0);
}

#[test]
fn recursive_reads_and_inline_argument_overflow_keep_results() {
    let source = r#"
fn same(value: String, n: Int) -> Bool {
  if n == 0 { value == "other" } else {
    value == if same("other", n - 1) { "kept" } else { "bad" }
  }
}
fn sum(a: Int, b: Int, c: Int, d: Int, e: Int) -> Int { a + b + c + d + e }
state n: Int
init { n = 0 }
step { next {} }
invariant correct {
  same("kept", 1) && sum(1, 2, 3, 4, 5) == 15 &&
  {1, 2, 3} - {2} == {1, 3} && set.size({1, 2}) == 2 &&
  list.length(list.of(1, 2, 3, 4, 5)) == 5
}
spec main {}
"#;
    let checked = check::check(parser::parse("reads-and-arguments.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &Options {
            workers: 1,
            ..Options::default()
        },
        true,
    );
    assert!(
        report.jobs.iter().all(|job| job.actual == Actual::Holds),
        "{report:#?}"
    );
}

#[test]
fn default_parallel_order_keeps_exhaustive_verdicts_and_counts() {
    let source = r#"
state n: Int
init { n = 0 }
step { choose k in {1, 2, 3} { next { n' = (n + k) % 7 } } }
invariant bounded { n < 7 }
spec main {}
"#;
    let checked = check::check(parser::parse("arrival-order.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let run = |workers, deterministic| {
        check_with_options(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            &Options {
                workers,
                deterministic,
                ..Options::default()
            },
            true,
        )
    };
    let serial = run(1, false);
    for (workers, deterministic) in [(1, true), (4, false), (4, true)] {
        let report = run(workers, deterministic);
        for (expected, actual) in serial.jobs.iter().zip(&report.jobs) {
            assert_eq!(
                (&actual.actual, actual.states, actual.transitions),
                (&expected.actual, expected.states, expected.transitions)
            );
        }
    }
}
