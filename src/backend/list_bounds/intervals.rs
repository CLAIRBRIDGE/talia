use super::*;

pub(crate) fn interval_products(
    left_low: i128,
    left_high: i128,
    right_low: i128,
    right_high: i128,
) -> Option<(i128, i128)> {
    let values = [
        left_low.checked_mul(right_low)?,
        left_low.checked_mul(right_high)?,
        left_high.checked_mul(right_low)?,
        left_high.checked_mul(right_high)?,
    ];
    Some((*values.iter().min()?, *values.iter().max()?))
}

pub(crate) fn interval_quotients(
    left_low: i128,
    left_high: i128,
    right_low: i128,
    right_high: i128,
) -> Option<(i128, i128)> {
    if right_low <= 0 || right_high <= 0 {
        return None;
    }
    let values = [
        left_low.div_euclid(right_low),
        left_low.div_euclid(right_high),
        left_high.div_euclid(right_low),
        left_high.div_euclid(right_high),
    ];
    Some((*values.iter().min()?, *values.iter().max()?))
}

pub(crate) fn interval_power(low: i128, high: i128, exponent: i128) -> Option<(i128, i128)> {
    let exponent = u32::try_from(exponent).ok()?;
    let mut values = vec![low.checked_pow(exponent)?, high.checked_pow(exponent)?];
    if low <= 0 && high >= 0 {
        values.push(if exponent == 0 { 1 } else { 0 });
    }
    Some((*values.iter().min()?, *values.iter().max()?))
}

pub(super) fn refinement_high(model: &Model, symbol: SymbolId) -> Option<ExprId> {
    match model.refinements.get(&symbol)? {
        Refinement::Range { high, .. } => Some(*high),
        _ => None,
    }
}

pub(super) fn refinement_low(model: &Model, symbol: SymbolId) -> Option<ExprId> {
    match model.refinements.get(&symbol)? {
        Refinement::Range { low, .. } => Some(*low),
        _ => None,
    }
}

pub(super) fn literal_int(model: &Model, id: ExprId) -> Option<i128> {
    match &model.expression(id).kind {
        ExprKind::Literal(Literal::Int(value)) => value.parse().ok(),
        ExprKind::Unary(Unary::Neg, value) => literal_int(model, *value)?.checked_neg(),
        _ => None,
    }
}
