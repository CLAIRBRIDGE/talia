use super::*;

pub(super) fn bool_literal(lowering: &Lowering<'_>, value: TlaId) -> Option<bool> {
    match lowering.module.expressions[value.0].kind {
        tla::Kind::Literal(tla::Literal::Bool(value)) => Some(value),
        _ => None,
    }
}

pub(super) fn path_present(lowering: &mut Lowering<'_>, source: TlaId, keys: &[TlaId]) -> TlaId {
    let domain = lowering.node(tla::Kind::Unary(tla::Unary::Domain, source));
    let present = lowering.node(tla::Kind::Binary(tla::Binary::In, keys[0], domain));
    if keys.len() == 1 {
        return present;
    }
    let inner = lowering.node(tla::Kind::Index(source, keys[0]));
    let rest = path_present(lowering, inner, &keys[1..]);
    let absent = lowering.node(tla::Kind::Literal(tla::Literal::Bool(false)));
    lowering.node(tla::Kind::If {
        condition: present,
        yes: rest,
        no: absent,
    })
}

pub(super) fn insert_path(
    lowering: &mut Lowering<'_>,
    source: TlaId,
    source_type: &ValueType,
    keys: &[TlaId],
    value: TlaId,
) -> TlaId {
    let ValueType::Map(key_type, value_type) = source_type else {
        unreachable!("checked nested update source")
    };
    let written = if keys.len() == 1 {
        value
    } else {
        let inner = lowering.node(tla::Kind::Index(source, keys[0]));
        insert_path(lowering, inner, value_type, &keys[1..], value)
    };
    let binder = lowering.fresh(key_type.as_ref().clone());
    generated::constructor_insert(lowering, binder, source, keys[0], written)
}

pub(super) fn distinct_literals(lowering: &Lowering<'_>, a: TlaId, b: TlaId) -> bool {
    use tla::{Kind, Literal};
    match (
        &lowering.module.expressions[a.0].kind,
        &lowering.module.expressions[b.0].kind,
    ) {
        (Kind::Literal(Literal::Int(a)), Kind::Literal(Literal::Int(b))) => {
            match (a.parse::<i32>(), b.parse::<i32>()) {
                (Ok(a), Ok(b)) => a != b,
                _ => false,
            }
        }
        (Kind::Literal(Literal::Bool(a)), Kind::Literal(Literal::Bool(b))) => a != b,
        (Kind::Literal(Literal::String(a)), Kind::Literal(Literal::String(b))) => a != b,
        _ => false,
    }
}

pub(super) fn disjoint_literal_prefix(c: &Lowering<'_>, left: &[TlaId], right: &[TlaId]) -> bool {
    for (a, b) in left.iter().zip(right) {
        if distinct_literals(c, *a, *b) {
            return true;
        }
        let total = |id: TlaId| match &c.module.expressions[id.0].kind {
            tla::Kind::Literal(tla::Literal::Int(value)) => value.parse::<i32>().is_ok(),
            tla::Kind::Literal(tla::Literal::Bool(_) | tla::Literal::String(_)) => true,
            _ => false,
        };
        if !total(*a) || !total(*b) {
            return false;
        }
    }
    false
}
