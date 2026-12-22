use super::core::{
    Binary, DefinitionKind, ExprId, ExprKind, Level, Literal, Model, Pattern, SymbolKind, Unary,
    ValueType,
};
use crate::{ast::DeclKind, check::Checked};
use std::collections::BTreeSet;

pub(crate) fn prune_invariant_arms(model: &mut Model, checked: &Checked) {
    let mut profile = crate::observe::span("bounded-invariant-arms");
    let candidates = model
        .definitions
        .iter()
        .enumerate()
        .filter_map(|(index, definition)| {
            let DefinitionKind::Value(root) = definition.kind else {
                return None;
            };
            let DeclKind::Property(kind, body) =
                &checked.declarations.get(definition.symbol.0)?.kind
            else {
                return None;
            };
            if kind != "invariant" || model.expression(root).effect.base != Level::State {
                return None;
            }
            let arm = selected_arm(model, root)?;
            (!crate::check::block_is_step_invariant(checked, body)).then_some((
                index,
                definition.symbol,
                arm,
            ))
        })
        .collect::<Vec<_>>();
    if candidates.is_empty() {
        return;
    }
    let used = model
        .expressions
        .iter()
        .filter_map(|expression| match expression.kind {
            ExprKind::Name(symbol)
            | ExprKind::Prime(symbol)
            | ExprKind::Operator(symbol)
            | ExprKind::Call(symbol, _) => Some(symbol),
            _ => None,
        })
        .chain(model.definitions.iter().flat_map(|definition| {
            let (constraints, view) = match &definition.kind {
                DefinitionKind::Spec {
                    constraints, view, ..
                } => (constraints.as_slice(), *view),
                _ => (&[][..], None),
            };
            constraints.iter().copied().chain(view)
        }))
        .collect::<BTreeSet<_>>();
    let refinement_helpers = checked
        .declarations
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::Spec { refinements, .. } => Some(refinements),
            _ => None,
        })
        .flatten()
        .flat_map(|refinement| refinement.init.iter().chain(&refinement.step))
        .map(String::as_str)
        .collect::<BTreeSet<_>>();
    let mut pruned = 0;
    for (index, symbol, arm) in candidates {
        if !used.contains(&symbol)
            && !refinement_helpers.contains(model.symbol(symbol).source_name.as_str())
        {
            model.definitions[index].kind = DefinitionKind::Value(arm);
            pruned += 1;
        }
    }
    if let Some(profile) = &mut profile {
        profile.count("pruned", pruned);
    }
}

fn selected_arm(model: &Model, root: ExprId) -> Option<ExprId> {
    let ExprKind::Case { value, arms } = &model.expression(root).kind else {
        return None;
    };
    let [(Pattern::Bool(true), _), (Pattern::Otherwise, otherwise)] = arms.as_slice() else {
        return None;
    };
    let ExprKind::Binary(Binary::Greater, left, right) = model.expression(*value).kind else {
        return None;
    };
    if [root, *value, left, right].iter().any(|id| {
        model.value_calls.contains_key(id)
            || model
                .inlined_requires
                .get(id)
                .is_some_and(|r| !r.is_empty())
    }) {
        return None;
    }
    let ExprKind::Name(symbol) = model.expression(left).kind else {
        return None;
    };
    let state = model.symbol(symbol);
    if state.kind != SymbolKind::State
        || state.ty != Some(ValueType::Int)
        || !model.states.contains(&symbol)
    {
        return None;
    }
    let range = model.ranges.iter().find(|range| range.symbol == symbol)?;
    let lower = integer_literal(model, range.low)?;
    let upper = integer_literal(model, range.high)?;
    let threshold = integer_literal(model, right)?;
    (lower <= upper && upper <= threshold).then_some(*otherwise)
}

fn integer_literal(model: &Model, id: ExprId) -> Option<i32> {
    match &model.expression(id).kind {
        ExprKind::Literal(Literal::Int(value)) => value.parse().ok(),
        ExprKind::Unary(Unary::Neg, inner) => {
            let ExprKind::Literal(Literal::Int(value)) = &model.expression(*inner).kind else {
                return None;
            };
            value.parse::<i32>().ok()?.checked_neg()
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ast::RefinementClause, backend::resolve, check, parser};

    #[test]
    fn named_refinement_helpers_are_not_pruned() {
        let source = include_str!("../../tests/fixtures/bounded_unreached/unreached.tal");
        let mut checked =
            check::check(parser::parse("bounded-unreached.tal", source).unwrap()).unwrap();
        let mut model = resolve::resolve(&checked).unwrap();
        let invariant = model
            .definitions
            .iter()
            .position(|definition| model.symbol(definition.symbol).source_name == "ok")
            .unwrap();
        let DefinitionKind::Value(root) = model.definitions[invariant].kind else {
            panic!("expected an invariant value");
        };
        let selected = selected_arm(&model, root).unwrap();
        let mut without_helpers = model.clone();
        prune_invariant_arms(&mut without_helpers, &checked);
        assert!(
            matches!(without_helpers.definitions[invariant].kind, DefinitionKind::Value(arm) if arm == selected)
        );

        let spec = checked
            .declarations
            .iter_mut()
            .find(|declaration| declaration.name == "main")
            .unwrap();
        let DeclKind::Spec { refinements, .. } = &mut spec.kind else {
            panic!("expected a spec");
        };
        refinements.push(RefinementClause {
            target: crate::ast::SpannedName {
                name: "abstract".into(),
                span: spec.name_span.clone(),
            },
            span: spec.span.clone(),
            instance: None,
            init: Some("ok".into()),
            step: None,
            abstract_spec: None,
            index_domain: None,
            fairness: vec![],
            fairness_note: None,
        });
        prune_invariant_arms(&mut model, &checked);
        assert!(
            matches!(model.definitions[invariant].kind, DefinitionKind::Value(arm) if arm == root)
        );
    }
}
