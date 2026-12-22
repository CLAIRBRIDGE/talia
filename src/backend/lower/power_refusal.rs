use super::*;
use source::{ActionId, ActionKind, DefinitionKind, ExprId, ExprKind, Level};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn non_constant_power<'m>(
    model: &'m source::Model,
    expressions: &BTreeSet<ExprId>,
    actions: &BTreeSet<ActionId>,
) -> Option<&'m source::Expression> {
    let powers = expressions
        .iter()
        .filter_map(|id| {
            let expression = model.expression(*id);
            let exponent = match &expression.kind {
                ExprKind::Binary(source::Binary::Pow, _, exponent) => *exponent,
                ExprKind::Builtin(source::Builtin::Pow, arguments) => *arguments.get(1)?,
                _ => return None,
            };
            let effect = &model.expression(exponent).effect;
            (effect.base != Level::Constant || !effect.parameters.is_empty())
                .then_some((expression, effect))
        })
        .collect::<Vec<_>>();
    if powers.is_empty() {
        return None;
    }
    let dynamic = powers
        .iter()
        .any(|(_, effect)| !effect.parameters.is_empty())
        .then(|| dynamic_parameters(model, expressions, actions));
    powers.into_iter().find_map(|(power, effect)| {
        (effect.base != Level::Constant
            || dynamic
                .as_ref()
                .is_some_and(|dynamic| !effect.parameters.is_disjoint(dynamic)))
        .then_some(power)
    })
}

fn dynamic_parameters(
    model: &source::Model,
    expressions: &BTreeSet<ExprId>,
    actions: &BTreeSet<ActionId>,
) -> BTreeSet<SymbolId> {
    let mut dynamic = BTreeSet::new();
    let mut dependents = BTreeMap::<SymbolId, Vec<SymbolId>>::new();
    let mut bind = |parameters: &[SymbolId], arguments: &[ExprId]| {
        for (formal, actual) in parameters.iter().copied().zip(arguments) {
            let effect = &model.expression(*actual).effect;
            if effect.base != Level::Constant {
                dynamic.insert(formal);
            }
            for parameter in &effect.parameters {
                dependents.entry(*parameter).or_default().push(formal);
            }
        }
    };
    let formals = |symbol| {
        model
            .symbol(symbol)
            .signature
            .as_ref()
            .map_or(&[][..], |signature| signature.parameters.as_slice())
    };
    for id in expressions {
        match &model.expression(*id).kind {
            ExprKind::Call(symbol, arguments) => bind(formals(*symbol), arguments),
            ExprKind::Apply(function, arguments) => match &model.expression(*function).kind {
                ExprKind::Operator(symbol) => bind(formals(*symbol), arguments),
                ExprKind::Lambda { parameters, .. } => bind(parameters, arguments),
                _ => {}
            },
            _ => {}
        }
    }
    for id in actions {
        if let ActionKind::Invoke(symbol, arguments) = &model.actions[id.0].kind {
            bind(formals(*symbol), arguments);
        }
    }
    for definition in &model.definitions {
        if let DefinitionKind::Spec { fairness, .. } = &definition.kind {
            for clause in fairness {
                bind(formals(clause.target), &clause.arguments);
            }
        }
    }
    let mut pending = dynamic.iter().copied().collect::<Vec<_>>();
    while let Some(parameter) = pending.pop() {
        for dependent in dependents.remove(&parameter).into_iter().flatten() {
            if dynamic.insert(dependent) {
                pending.push(dependent);
            }
        }
    }
    dynamic
}
