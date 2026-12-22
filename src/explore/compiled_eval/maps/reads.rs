use super::*;

pub(in crate::explore::compiled_eval) fn read<'a>(
    builder: &mut Builder<'_, 'a>,
    id: ExprId,
) -> Thunk<'a, read_value::ReadValue<'a>> {
    use read_value::{ReadValue, Root};
    if builder.explorer.model.inlined_requires.contains_key(&id) {
        let node = builder.node(id);
        return guarded(
            move |e, s, b, c| {
                node.eval(e, s, b, c)
                    .map(|value| ReadValue::new(Root::Owned(value)))
            },
            false,
        );
    }
    let expression = builder.explorer.model.expression(id);
    if builder.explorer.literal_values[id.0].is_some() {
        return Arc::new(move |_, _, _, _| Ok(ReadValue::new(Root::Literal(id.0))));
    }
    let source = expression.origin.clone();
    match expression.kind.clone() {
        ExprKind::Name(symbol) => {
            let slot = builder.explorer.state_indices[symbol.0];
            let derived = builder.explorer.model.symbol(symbol).kind == SymbolKind::Derived;
            let node = builder.node(id);
            guarded(
                move |e, s, b, c| {
                    if let Some(slot) = slot {
                        return Ok(ReadValue::new(Root::State(slot)));
                    }
                    if !derived && b[symbol.0].is_some() {
                        return Ok(ReadValue::new(Root::Binding(symbol.0)));
                    }
                    node.eval(e, s, b, c)
                        .map(|v| ReadValue::new(Root::Owned(v)))
                },
                false,
            )
        }
        ExprKind::Prime(symbol) => {
            let node = builder.node(id);
            guarded(
                move |e, s, b, c| {
                    if b[symbol.0].is_some() {
                        return Ok(ReadValue::new(Root::Binding(symbol.0)));
                    }
                    node.eval(e, s, b, c)
                        .map(|v| ReadValue::new(Root::Owned(v)))
                },
                false,
            )
        }
        ExprKind::Index(base, key) => {
            let integer_key = matches!(
                &builder.explorer.model.expression(base).ty,
                ValueType::Map(key, _) if matches!(key.as_ref(), ValueType::Int)
            );
            let base = builder.read_operand(base);
            if integer_key {
                let key = builder.operand::<i64>(key);
                return guarded(
                    move |e, s, b, c| {
                        let mut base = base.get(e, s, b, c)?;
                        let key = key.get(e, s, b, c)?;
                        let parent = *base.get(e, s, b);
                        let map = e.map_value(&parent, &source)?;
                        let index = map.integer_position(key).ok_or_else(|| RuntimeError {
                            stop: None,
                            message: "map lookup key is absent".into(),
                            source: source.clone(),
                        })?;
                        base.project(parent, index, !e.no_read_owned);
                        Ok(base)
                    },
                    false,
                );
            }
            let key = builder.read_operand(key);
            guarded(
                move |e, s, b, c| {
                    let mut base = base.get(e, s, b, c)?;
                    let key = key.get(e, s, b, c)?;
                    let parent = *base.get(e, s, b);
                    let map = e.map_value(&parent, &source)?;
                    let key = key.get(e, s, b);
                    let index = match key {
                        Value::Int(key) => map.integer_position(*key),
                        _ => map.position(key),
                    };
                    let index = index.ok_or_else(|| RuntimeError {
                        stop: None,
                        message: "map lookup key is absent".into(),
                        source: source.clone(),
                    })?;
                    base.project(parent, index, !e.no_read_owned);
                    Ok(base)
                },
                false,
            )
        }
        ExprKind::Position(base, position) => {
            let base = builder.read_operand(base);
            guarded(
                move |e, s, b, c| {
                    let mut base = base.get(e, s, b, c)?;
                    let parent = *base.get(e, s, b);
                    base.project(parent, position, !e.no_read_owned);
                    Ok(base)
                },
                false,
            )
        }
        ExprKind::Field(base, field) => {
            let base = builder.read_operand(base);
            let record_index = builder.explorer.record_field_indices[id.0]
                .as_ref()
                .map(|v| v[0]);
            let positions: Vec<(SymbolId, String, usize)> = builder
                .explorer
                .constructor_positions
                .iter()
                .filter_map(|((owner, constructor), fields)| {
                    let index = *fields.get(&field)?;
                    Some((*owner, constructor.clone(), index))
                })
                .collect();
            guarded(
                move |e, s, b, c| {
                    let mut base = base.get(e, s, b, c)?;
                    let index = match base.get(e, s, b) {
                        Value::Record(..) => record_index.expect("record field index"),
                        Value::Message(owner, constructor, _) => {
                            positions
                                .iter()
                                .find(|(candidate, name, _)| {
                                    candidate == owner && name == constructor.as_str()
                                })
                                .expect("typed message field")
                                .2
                        }
                        _ => unreachable!("typed record field access"),
                    };
                    let parent = *base.get(e, s, b);
                    base.project(parent, index, !e.no_read_owned);
                    Ok(base)
                },
                false,
            )
        }
        _ => {
            let node = builder.node(id);
            guarded(
                move |e, s, b, c| {
                    node.eval(e, s, b, c)
                        .map(|v| ReadValue::new(Root::Owned(v)))
                },
                false,
            )
        }
    }
}
