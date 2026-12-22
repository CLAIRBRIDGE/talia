use crate::backend::core;

pub(super) const POWER_REFUSAL: &str =
    "power with a non-constant exponent is not supported on the symbolic engine (Z3) yet";

pub(super) fn non_constant_power(model: &core::Model) -> Option<&core::Expression> {
    let reachable = model.reachable_expressions();
    model
        .expressions
        .iter()
        .enumerate()
        .find_map(|(index, expression)| {
            let exponent = match &expression.kind {
                core::ExprKind::Binary(core::Binary::Pow, _, exponent) => Some(*exponent),
                core::ExprKind::Builtin(core::Builtin::Pow, arguments) => arguments.get(1).copied(),
                _ => None,
            }?;
            (reachable.contains(&core::ExprId(index))
                && model.expression(exponent).effect.base != core::Level::Constant)
                .then_some(expression)
        })
}

pub(crate) fn inductive_model_refusal(model: &core::Model) -> Option<String> {
    if non_constant_power(model).is_some() {
        return Some(POWER_REFUSAL.into());
    }
    let specialized = super::specialize::generics(model);
    if let Err(error) = crate::backend::list_bounds::analyze(&specialized, None) {
        return Some(error.reason);
    }
    super::encode::validate_model_types(&specialized).err()
}
