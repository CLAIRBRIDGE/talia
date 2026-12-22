use super::*;

mod builtins;
use builtins::builtin_node;

type Binder<'a> = (SymbolId, Thunk<'a, ValueSet<'a>>);

fn binders<'a>(builder: &mut Builder<'_, 'a>, items: &[(SymbolId, ExprId)]) -> Vec<Binder<'a>> {
    items
        .iter()
        .map(|(symbol, domain)| {
            let source = builder.explorer.model.expression(*domain).origin.clone();
            let domain = builder.node(*domain).value();
            let domain = guarded(
                move |e, s, b, c| {
                    let value = domain(e, s, b, c)?;
                    Ok(*e.set_value(&value, &source)?)
                },
                false,
            );
            (*symbol, domain)
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn filter_items<'a>(
    binders: &[Binder<'a>],
    predicate: &Thunk<'a, bool>,
    e: &Explorer<'a>,
    s: Option<&State<'a>>,
    b: &mut Environment<'a>,
    c: &mut EvalCache<'a>,
    selected: &mut Vec<Value<'a>>,
    output: &mut Vec<Value<'a>>,
) -> Result<(), RuntimeError> {
    let Some(((binder, domain), rest)) = binders.split_first() else {
        if predicate(e, s, b, c)? {
            output.push(e.comprehension_key(selected));
        }
        return Ok(());
    };
    let domain = domain(e, s, b, c)?;
    let saved = b[binder.0];
    for item in domain.iter().copied() {
        e.poll_work()?;
        b[binder.0] = Some(item);
        selected.push(item);
        crate::stack::maybe_grow(|| filter_items(rest, predicate, e, s, b, c, selected, output))?;
        selected.pop();
    }
    b[binder.0] = saved;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn map_items<'a>(
    binders: &[Binder<'a>],
    value: &Thunk<'a, Value<'a>>,
    predicate: &Option<Thunk<'a, bool>>,
    e: &Explorer<'a>,
    s: Option<&State<'a>>,
    b: &mut Environment<'a>,
    c: &mut EvalCache<'a>,
    output: &mut Vec<Value<'a>>,
) -> Result<(), RuntimeError> {
    let Some(((binder, domain), rest)) = binders.split_first() else {
        if let Some(predicate) = predicate
            && !predicate(e, s, b, c)?
        {
            return Ok(());
        }
        output.push(value(e, s, b, c)?);
        return Ok(());
    };
    let domain = domain(e, s, b, c)?;
    let saved = b[binder.0];
    for item in domain.iter().copied() {
        e.poll_work()?;
        b[binder.0] = Some(item);
        crate::stack::maybe_grow(|| map_items(rest, value, predicate, e, s, b, c, output))?;
    }
    b[binder.0] = saved;
    Ok(())
}

fn typed<'a>(ty: &ValueType, value: Thunk<'a, Value<'a>>) -> Node<'a> {
    match ty {
        ValueType::Int => Node::Int(Arc::new(move |e, s, b, c| {
            value(e, s, b, c).map(i64::extract)
        })),
        ValueType::Bool => Node::Bool(Arc::new(move |e, s, b, c| {
            value(e, s, b, c).map(bool::extract)
        })),
        _ => Node::Value(value),
    }
}

pub(super) fn build<'a>(builder: &mut Builder<'_, 'a>, id: ExprId) -> Option<Node<'a>> {
    let expression = builder.explorer.model.expression(id);
    let source = expression.origin.clone();
    match &expression.kind {
        ExprKind::SetFilter {
            binders: items,
            predicate,
        } => {
            let binders = binders(builder, items);
            let predicate = builder.node(*predicate).boolean();
            Some(Node::Value(guarded(
                move |e, s, b, c| {
                    crate::explore::scratch::with_values(|output| {
                        filter_items(&binders, &predicate, e, s, b, c, &mut Vec::new(), output)?;
                        Ok(Value::Set(ValueSet::from_unsorted_vec(e.arena, output)))
                    })
                },
                false,
            )))
        }
        ExprKind::SetMap {
            binders: items,
            value,
            predicate,
        } => {
            let binders = binders(builder, items);
            let value = builder.node(*value).value();
            let predicate = predicate.map(|id| builder.node(id).boolean());
            Some(Node::Value(guarded(
                move |e, s, b, c| {
                    crate::explore::scratch::with_values(|output| {
                        map_items(&binders, &value, &predicate, e, s, b, c, output)?;
                        Ok(Value::Set(ValueSet::from_unsorted_vec(e.arena, output)))
                    })
                },
                false,
            )))
        }
        ExprKind::Binary(Binary::Range, start, end) => {
            let start = builder.node(*start).int();
            let end = builder.node(*end).int();
            Some(Node::Value(guarded(
                move |e, s, b, c| {
                    let start = start(e, s, b, c)?;
                    let end = end(e, s, b, c)?;
                    Ok(Value::Set(if start <= end {
                        e.integer_set(start, end)?
                    } else {
                        ValueSet::empty(e.arena)
                    }))
                },
                false,
            )))
        }
        ExprKind::Builtin(builtin, arguments)
            if matches!(
                builtin,
                Builtin::SetEmpty
                    | Builtin::SetOf
                    | Builtin::SetInsert
                    | Builtin::SetContains
                    | Builtin::SetIsEmpty
                    | Builtin::SetUnion
                    | Builtin::SetIntersect
                    | Builtin::SetDifference
                    | Builtin::SetRemove
                    | Builtin::SetIsSubset
                    | Builtin::SetSize
                    | Builtin::SetSubsets
                    | Builtin::SetPick
                    | Builtin::SetToList
                    | Builtin::SetMax
                    | Builtin::SetMin
            ) =>
        {
            if builder.explorer.literal_values[id.0].is_some() {
                return Some(Node::Value(Arc::new(move |e, _, _, _| {
                    Ok(e.literal_values[id.0].unwrap())
                })));
            }
            Some(builtin_node(builder, id, *builtin, arguments, source))
        }
        _ => None,
    }
}
