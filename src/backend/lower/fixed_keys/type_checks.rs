use super::*;

pub(super) fn lower(lowering: &mut Lowering<'_>, id: CoreExprId) -> Option<TlaId> {
    if lowering.apalache || !lowering.proofs_on() {
        return None;
    }
    let (map, range) = quantified(lowering, id, 64)?;
    let map = lowering.expression(map);
    lowering.record("type-membership", tla::FactClass::State, None);
    lowering.keep_constant_sets(range);
    Some(lowering.contains(map, range))
}

fn quantified(
    lowering: &mut Lowering<'_>,
    id: CoreExprId,
    fuel: usize,
) -> Option<(CoreExprId, TlaId)> {
    use source::{Builtin as B, ExprKind as E};
    if fuel == 0 {
        return None;
    }
    let E::Quant {
        universal: true,
        binder,
        domain,
        value,
    } = lowering.source.expression(id).kind.clone()
    else {
        return None;
    };
    if !lowering.key_proofs.after_expressions.contains(&id)
        && let Some(membership) = sequence_membership(lowering, binder, domain, value, fuel)
    {
        return Some(membership);
    }
    if !total_constant(&lowering.key_proofs, lowering.source, domain, fuel) {
        return None;
    }
    let (item, range) = match lowering.source.expression(value).kind.clone() {
        E::Builtin(B::SetContains, args)
            if total_constant(&lowering.key_proofs, lowering.source, args[0], fuel) =>
        {
            (args[1], lowering.expression(args[0]))
        }
        E::Builtin(B::SetIsSubset, args)
            if total_constant(&lowering.key_proofs, lowering.source, args[1], fuel) =>
        {
            let set = lowering.expression(args[1]);
            (args[0], lowering.power_set(set))
        }
        E::Quant {
            universal: true, ..
        } => quantified(lowering, value, fuel - 1)?,
        _ => return None,
    };
    let E::Index(map, key) = lowering.source.expression(item).kind else {
        return None;
    };
    if !matches!(lowering.source.expression(key).kind, E::Name(symbol) if symbol == binder) {
        return None;
    }
    let actual = lowering.key_proofs.map_domain(lowering.source, map)?;
    if !lowering
        .key_proofs
        .same(lowering.source, actual, domain, fuel)
    {
        return None;
    }
    let domain = lowering.expression(domain);
    let range = lowering.node(tla::Kind::FunctionSet { domain, range });
    Some((map, range))
}

fn sequence_membership(
    lowering: &mut Lowering<'_>,
    binder: SymbolId,
    domain: CoreExprId,
    value: CoreExprId,
    fuel: usize,
) -> Option<(CoreExprId, TlaId)> {
    use source::{Binary as B, Builtin as F, ExprKind as E, Literal as L};
    let E::Builtin(F::SetContains, membership) = &lowering.source.expression(value).kind else {
        return None;
    };
    let (range, item) = (membership[0], membership[1]);
    let E::Builtin(F::ListIndex, index) = &lowering.source.expression(item).kind else {
        return None;
    };
    let (sequence, key) = (index[0], index[1]);
    if !matches!(lowering.source.expression(key).kind, E::Name(symbol) if symbol == binder)
        || !total_constant(&lowering.key_proofs, lowering.source, range, fuel)
    {
        return None;
    }
    let (low, high) = match &lowering.source.expression(domain).kind {
        E::Binary(B::Range, low, high) => (*low, *high),
        E::Builtin(F::Range, args) => (args[0], args[1]),
        _ => return None,
    };
    if !matches!(&lowering.source.expression(low).kind, E::Literal(L::Int(v)) if v == "0") {
        return None;
    }
    let E::Binary(B::Sub, length, one) = lowering.source.expression(high).kind else {
        return None;
    };
    if !matches!(&lowering.source.expression(one).kind, E::Literal(L::Int(v)) if v == "1")
        || !matches!(&lowering.source.expression(length).kind, E::Builtin(F::ListLength, args)
            if lowering.key_proofs.same(lowering.source, args[0], sequence, fuel))
    {
        return None;
    }
    lowering.module.uses_sequences = true;
    let seq = lowering.node(tla::Kind::Builtin(tla::Builtin::Seq));
    let range = lowering.expression(range);
    let range = lowering.node(tla::Kind::Call(seq, vec![range]));
    Some((sequence, range))
}

pub(super) fn total_constant(
    proofs: &KeyProofs,
    model: &source::Model,
    id: CoreExprId,
    fuel: usize,
) -> bool {
    total_constant_bound(proofs, model, id, fuel, &[])
}

fn total_constant_bound(
    proofs: &KeyProofs,
    model: &source::Model,
    id: CoreExprId,
    fuel: usize,
    bound: &[SymbolId],
) -> bool {
    use source::{Binary as B, Builtin as F, ExprKind as E, SymbolKind as S};
    if fuel == 0 {
        return false;
    }
    match &model.expression(id).kind {
        E::Literal(_) => true,
        E::Unary(source::Unary::Neg, value) => {
            matches!(model.expression(*value).kind, E::Literal(_))
        }
        E::Name(symbol) => {
            bound.contains(symbol)
                || model.symbol(*symbol).kind == S::Parameter
                || proofs.value(model, *symbol).is_some_and(|value| {
                    total_constant_bound(proofs, model, value, fuel - 1, bound)
                })
        }
        E::Binary(B::Range, low, high) => {
            total_constant_bound(proofs, model, *low, fuel - 1, bound)
                && total_constant_bound(proofs, model, *high, fuel - 1, bound)
        }
        E::Builtin(
            F::SetEmpty | F::SetOf | F::Range | F::SetSize | F::SetIntersect | F::SetDifference,
            args,
        ) => args
            .iter()
            .all(|arg| total_constant_bound(proofs, model, *arg, fuel - 1, bound)),
        E::Builtin(F::SetUnion, args) => args
            .iter()
            .all(|arg| total_constant_bound(proofs, model, *arg, fuel - 1, bound)),
        E::Tuple(args) => args
            .iter()
            .all(|arg| total_constant_bound(proofs, model, *arg, fuel - 1, bound)),
        E::Record(fields) | E::Message { fields, .. } => {
            let source::ValueType::Record(owner) = &model.expression(id).ty else {
                return false;
            };
            let record = &model.records[owner];
            let refinements = match &model.expression(id).kind {
                E::Message { constructor, .. } => &record.constructor_refinements[constructor],
                _ => &record.field_refinements,
            };
            fields.len() == refinements.len()
                && refinements.iter().all(|refinement| refinement.is_none())
                && fields
                    .iter()
                    .all(|(_, value)| total_constant_bound(proofs, model, *value, fuel - 1, bound))
        }
        E::SetMap {
            binders,
            value,
            predicate: None,
        } => {
            let mut scope = bound.to_vec();
            for (binder, domain) in binders {
                if !total_constant_bound(proofs, model, *domain, fuel - 1, &scope) {
                    return false;
                }
                scope.push(*binder);
            }
            total_constant_bound(proofs, model, *value, fuel - 1, &scope)
        }
        _ => false,
    }
}
