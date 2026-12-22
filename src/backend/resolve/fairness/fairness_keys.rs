use super::*;

pub(super) fn instance_key(
    model: &Model,
    bounds: &[(SymbolId, ExprId)],
    args: &[ExprId],
) -> Option<Vec<String>> {
    let mut locals = BTreeMap::new();
    let mut key = vec![];
    for (index, (binder, domain)) in bounds.iter().enumerate() {
        key.push(expression_key(model, *domain, &locals)?);
        locals.insert(*binder, index);
    }
    key.push("arguments".into());
    for arg in args {
        key.push(expression_key(model, *arg, &locals)?);
    }
    Some(key)
}

fn expression_key(model: &Model, id: ExprId, locals: &BTreeMap<SymbolId, usize>) -> Option<String> {
    let child = |id| expression_key(model, id, locals);
    Some(match &model.expression(id).kind {
        ExprKind::Name(s) => match locals.get(s) {
            Some(index) => format!("bound:{index}"),
            None => format!("global:{}", s.0),
        },
        ExprKind::Literal(value) => format!("literal:{value:?}"),
        ExprKind::Unary(op, a) => format!("unary:{op:?}:{:?}", child(*a)?),
        ExprKind::Binary(op, a, b) => format!("binary:{op:?}:{:?}", (child(*a)?, child(*b)?)),
        ExprKind::Call(f, args) => format!(
            "call:{}:{:?}",
            f.0,
            args.iter().map(|a| child(*a)).collect::<Option<Vec<_>>>()?
        ),
        ExprKind::Builtin(f, args) => format!(
            "builtin:{f:?}:{:?}",
            args.iter().map(|a| child(*a)).collect::<Option<Vec<_>>>()?
        ),
        ExprKind::Tuple(args) => format!(
            "tuple:{:?}",
            args.iter().map(|a| child(*a)).collect::<Option<Vec<_>>>()?
        ),
        _ => return None,
    })
}
