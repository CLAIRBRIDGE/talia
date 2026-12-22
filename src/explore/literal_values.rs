use super::*;

pub(super) fn collect<'a>(model: &core::Model, arena: &'a ValueArena) -> Vec<Option<Value<'a>>> {
    let mut values: Vec<Option<Value<'a>>> = Vec::with_capacity(model.expressions.len());
    for expression in &model.expressions {
        let value = match &expression.kind {
            ExprKind::Literal(Literal::Int(value)) => value
                .parse::<i32>()
                .ok()
                .map(|value| Value::Int(i64::from(value))),
            ExprKind::Literal(Literal::Bool(value)) => Some(Value::Bool(*value)),
            ExprKind::Literal(Literal::String(value)) => Some(Value::String(arena.string(value))),
            ExprKind::Builtin(Builtin::SetEmpty, _) => Some(Value::Set(ValueSet::empty(arena))),
            ExprKind::Builtin(Builtin::SetOf, arguments) => arguments
                .iter()
                .map(|argument| values.get(argument.0).and_then(Clone::clone))
                .collect::<Option<Vec<_>>>()
                .map(|v| ValueSet::new(arena, v))
                .map(Value::Set),
            ExprKind::Builtin(Builtin::ListEmpty | Builtin::ListOf, arguments) => arguments
                .iter()
                .map(|argument| values.get(argument.0).and_then(Clone::clone))
                .collect::<Option<Vec<_>>>()
                .map(|values| Value::List(arena.values(values))),
            ExprKind::Tuple(arguments) => arguments
                .iter()
                .map(|argument| values.get(argument.0).and_then(Clone::clone))
                .collect::<Option<Vec<_>>>()
                .map(|values| Value::Tuple(arena.values(values))),
            _ => None,
        };
        values.push(value);
    }
    values
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literal_sets_share_storage_but_bound_sets_and_large_integers_stay_lazy() {
        let source = r#"
param n: Int
const letters = {"white", "black"}
const numbers = {n}
const unused = 2147483648
state x: Int
init { x = 0 }
step { next {} }
scenario small { n = 2 }
scenario large { n = 4 }
spec main { allow Deadlock }
"#;
        let checked =
            crate::check::check(crate::parser::parse("literals.tal", source).unwrap()).unwrap();
        let compilation = crate::backend::compile(&checked, "Literals").unwrap();
        let arena = crate::explore::ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let expression = |name: &str| {
            let symbol = compilation
                .source
                .symbols
                .iter()
                .position(|s| s.source_name == name)
                .unwrap();
            let Some(DefinitionKind::Value(id)) = explorer.definitions[symbol] else {
                panic!("value")
            };
            *id
        };
        let letters = expression("letters");
        let numbers = expression("numbers");
        assert!(explorer.literal_values[numbers.0].is_none());
        assert!(explorer.literal_values[expression("unused").0].is_none());
        assert!(explorer.integer_range.warning().is_none());
        let mut environment = explorer.scenario_environment("small").unwrap();
        let Value::Set(first) = explorer.eval(letters, None, &mut environment).unwrap() else {
            panic!("set")
        };
        let Value::Set(second) = explorer.eval(letters, None, &mut environment).unwrap() else {
            panic!("set")
        };
        assert!(first.shares_storage(&second));
        for (scenario, expected) in [("small", 2), ("large", 4)] {
            let mut environment = explorer.scenario_environment(scenario).unwrap();
            let Value::Set(values) = explorer.eval(numbers, None, &mut environment).unwrap() else {
                panic!("set")
            };
            assert_eq!(
                values,
                [Value::Int(expected)].into_iter().collect_set(&arena)
            );
        }
        assert!(explorer.integer_range.warning().is_none());
        explorer
            .eval(expression("unused"), None, &mut environment)
            .unwrap();
        assert!(explorer.integer_range.warning().is_some());
    }
}
