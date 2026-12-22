use super::*;

pub(super) fn constant_pattern_environment(
    pattern: &Pattern,
    value: &ConstantValue,
    outer: &ConstantEnv,
) -> Option<ConstantEnv> {
    if let (Pattern::Tuple(patterns), ConstantValue::Tuple(values)) = (pattern, value) {
        if patterns.len() != values.len() {
            return None;
        }
        let mut inner = outer.clone();
        for (pattern, value) in patterns.iter().zip(values) {
            match pattern {
                Pattern::Name(name) if name == "_" => {}
                Pattern::Name(name) if !Pattern::names_constructor(name) => {
                    inner.insert(name.clone(), Some(value.clone()));
                }
                _ => inner = constant_pattern_environment(pattern, value, &inner)?,
            }
        }
        return Some(inner);
    }
    let constructor = match value {
        ConstantValue::Record(constructor, _) | ConstantValue::Symbol(constructor) => constructor,
        ConstantValue::Bool(true) => "True",
        ConstantValue::Bool(false) => "False",
        _ => return None,
    };
    if pattern.constructor_name() == "_" {
        return Some(outer.clone());
    }
    if pattern.constructor_name() != constructor {
        return None;
    }
    let mut inner = outer.clone();
    if let (Pattern::Constructor { fields, .. }, ConstantValue::Record(_, values)) =
        (pattern, value)
    {
        for field in fields {
            if field.binding == "_" {
                continue;
            }
            let value = values
                .iter()
                .find(|(name, _)| name == &field.name)
                .map(|(_, value)| value.clone())?;
            inner.insert(field.binding.clone(), Some(value));
        }
    }
    Some(inner)
}

pub(super) fn constant_block(
    block: &Block,
    evaluator: &ConstantEvaluator<'_>,
    outer: &ConstantEnv,
    active: &mut BTreeSet<String>,
) -> std::result::Result<ConstantValue, ConstantError> {
    if block.bindings.is_empty() {
        return constant_value(&block.value, evaluator, outer, active);
    }
    let mut environment = outer.clone();
    for (name, expression) in &block.bindings {
        let value = constant_value(expression, evaluator, &environment, active)?;
        environment.insert(name.clone(), Some(value));
    }
    constant_value(&block.value, evaluator, &environment, active)
}
