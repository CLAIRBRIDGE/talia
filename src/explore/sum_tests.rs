use super::*;
use crate::{backend, check, parser};

fn evaluate(map: &str, keys: &str) -> Result<i64, RuntimeError> {
    let source = format!(
        "fn total() -> Int {{ map.sum_on({map}, {keys}) }}\n\
         state n: Int\ninit {{ n = 0 }}\nstep {{ next {{}} }}\nspec main {{}}"
    );
    let checked = check::check(parser::parse("sum.tal", &source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let body = explorer
        .model
        .definitions
        .iter()
        .find_map(|d| match d.kind {
            DefinitionKind::Function { body, .. } => Some(body),
            _ => None,
        })
        .unwrap();
    let mut environment = Environment::new(explorer.model.symbols.len());
    match explorer.eval_cached(body, None, &mut environment, &mut EvalCache::default())? {
        Value::Int(value) => Ok(value),
        _ => panic!("sum must return an integer"),
    }
}

#[test]
fn empty_set_sums_to_zero() {
    assert_eq!(evaluate("{1: 7}", "{}").unwrap(), 0);
    assert_eq!(evaluate("{:}", "{1} - {1}").unwrap(), 0);
}

#[test]
fn negative_values_and_selected_keys() {
    assert_eq!(evaluate("{1: -7, 2: 3, 3: 100}", "{1, 2}").unwrap(), -4);
    assert_eq!(
        evaluate("{\"a\": -7, \"b\": 7}", "{\"a\", \"b\"}").unwrap(),
        0
    );
}

#[test]
fn missing_key_is_a_lookup_error() {
    let error = evaluate("{1: 7}", "{1, 2}").unwrap_err();
    assert_eq!(error.message, "map lookup key is absent");
    assert_eq!(error.source.file, "sum.tal");
}

#[test]
fn integer_overflow_is_an_error() {
    assert_eq!(
        evaluate("{1: 9223372036854775807, 2: 1}", "{1, 2}")
            .unwrap_err()
            .message,
        NATIVE_INTEGER_LIMIT
    );
}
