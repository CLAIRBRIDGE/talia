use super::*;

pub(super) trait Scalar: Copy + Send + Sync + 'static {
    fn extract(value: Value<'_>) -> Self;
    fn thunk<'a>(node: Node<'a>) -> Thunk<'a, Self>;
    fn from_literal(literal: &Literal) -> Option<Option<Self>>;
    fn literal(self, _explorer: &Explorer<'_>, _source: &Span) {}
}
impl Scalar for i64 {
    fn extract(value: Value<'_>) -> Self {
        let Value::Int(v) = value else {
            unreachable!("typed integer expression")
        };
        v
    }
    fn thunk<'a>(node: Node<'a>) -> Thunk<'a, Self> {
        node.int()
    }
    fn from_literal(literal: &Literal) -> Option<Option<Self>> {
        match literal {
            Literal::Int(text) => Some(text.parse::<i64>().ok()),
            _ => None,
        }
    }
    fn literal(self, explorer: &Explorer<'_>, source: &Span) {
        explorer.integer_range.record(self, source);
    }
}
impl Scalar for bool {
    fn extract(value: Value<'_>) -> Self {
        let Value::Bool(v) = value else {
            unreachable!("typed Boolean expression")
        };
        v
    }
    fn thunk<'a>(node: Node<'a>) -> Thunk<'a, Self> {
        node.boolean()
    }
    fn from_literal(literal: &Literal) -> Option<Option<Self>> {
        match literal {
            Literal::Bool(v) => Some(Some(*v)),
            _ => None,
        }
    }
}

impl<'a> Builder<'_, 'a> {
    pub(super) fn scalar<T: Scalar>(
        &self,
        symbol: SymbolId,
        prime: bool,
        source: Span,
    ) -> Thunk<'a, T> {
        let slot = (!prime)
            .then(|| self.explorer.state_indices[symbol.0])
            .flatten();
        Arc::new(move |_, s, b, _| {
            if let Some(slot) = slot {
                return Ok(T::extract(s.expect("current state").0[slot]));
            }
            b[symbol.0].map(T::extract).ok_or_else(|| RuntimeError {
                stop: None,
                message: if prime {
                    "internal error: primed state value has no successor binding"
                } else {
                    "value has no runtime binding"
                }
                .into(),
                source: source.clone(),
            })
        })
    }
    pub(super) fn lookup<T: Scalar>(
        &mut self,
        base: ExprId,
        key: ExprId,
        source: Span,
    ) -> Thunk<'a, T> {
        let integer_key = matches!(
            &self.explorer.model.expression(base).ty,
            ValueType::Map(key, _) if matches!(key.as_ref(), ValueType::Int)
        );
        let base = self.value_operand(base);
        if integer_key {
            let key = self.operand::<i64>(key);
            return guarded(
                move |e, s, b, c| {
                    let base = base.get(e, s, b, c)?;
                    let key = key.get(e, s, b, c)?;
                    let map = e.map_value(&base, &source)?;
                    let index = map.integer_position(key).ok_or_else(|| RuntimeError {
                        stop: None,
                        message: "map lookup key is absent".into(),
                        source: source.clone(),
                    })?;
                    Ok(T::extract(*map.value_at(index)))
                },
                false,
            );
        }
        let key = self.value_operand(key);
        guarded(
            move |e, s, b, c| {
                let base = base.get(e, s, b, c)?;
                let key = key.get(e, s, b, c)?;
                let map = e.map_value(&base, &source)?;
                let index = match key {
                    Value::Int(key) => map.integer_position(key),
                    _ => map.position(&key),
                };
                let index = index.ok_or_else(|| RuntimeError {
                    stop: None,
                    message: "map lookup key is absent".into(),
                    source: source.clone(),
                })?;
                Ok(T::extract(*map.value_at(index)))
            },
            false,
        )
    }

    pub(super) fn primitive<T: Scalar>(
        &mut self,
        kind: &ExprKind,
        source: &Span,
    ) -> Option<Thunk<'a, T>> {
        match kind {
            ExprKind::Name(symbol) => Some(self.scalar(*symbol, false, source.clone())),
            ExprKind::Prime(symbol) => Some(self.scalar(*symbol, true, source.clone())),
            ExprKind::Index(base, key) => Some(self.lookup(*base, *key, source.clone())),
            _ => None,
        }
    }
}
