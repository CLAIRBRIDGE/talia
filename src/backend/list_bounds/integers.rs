use super::*;

impl Analyzer<'_> {
    pub(super) fn integer_upper(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Option<i128> {
        self.integer_interval(id, env, states).1
    }

    pub(super) fn integer_lower(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Option<i128> {
        self.integer_interval(id, env, states).0
    }

    fn integer_interval(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> (Option<i128>, Option<i128>) {
        let key = self.analysis_key(id, env, states);
        if let Some(interval) = self.integer_cache.get(&key) {
            return *interval;
        }
        let interval = match &self.model.expression(id).kind {
            ExprKind::Literal(Literal::Int(value)) => {
                let value = value.parse().ok();
                (value, value)
            }
            ExprKind::Name(symbol) => {
                let definition = match self.definitions[symbol.0] {
                    Some(DefinitionKind::Value(value)) => {
                        Some(self.integer_interval(*value, env, states))
                    }
                    _ => None,
                };
                let low = match definition {
                    Some((low, _)) => low,
                    None => env
                        .integers
                        .get(symbol)
                        .map(|v| v.0)
                        .or_else(|| self.model.scenario_integer_min.get(symbol).copied())
                        .or_else(|| {
                            refinement_low(self.model, *symbol)
                                .and_then(|id| self.integer_lower(id, env, states))
                        }),
                };
                let high = env
                    .integers
                    .get(symbol)
                    .map(|v| v.1)
                    .or_else(|| self.model.scenario_integer_max.get(symbol).copied())
                    .or_else(|| match definition {
                        Some((_, high)) => high,
                        None => refinement_high(self.model, *symbol)
                            .and_then(|id| self.integer_upper(id, env, states)),
                    });
                (low, high)
            }
            ExprKind::Unary(Unary::Neg, value) => {
                let (low, high) = self.integer_interval(*value, env, states);
                (
                    high.and_then(i128::checked_neg),
                    low.and_then(i128::checked_neg),
                )
            }
            ExprKind::Binary(operator, left, right) => {
                let (ll, lh) = self.integer_interval(*left, env, states);
                let (rl, rh) = self.integer_interval(*right, env, states);
                let paired = match operator {
                    Binary::Mul => (|| interval_products(ll?, lh?, rl?, rh?))(),
                    Binary::Div => (|| interval_quotients(ll?, lh?, rl?, rh?))(),
                    Binary::Pow if rl == rh && rl.is_some_and(|v| v >= 0) => {
                        (|| interval_power(ll?, lh?, rl?))()
                    }
                    _ => None,
                };
                let low = (|| {
                    let (left, right) = (ll?, rl?);
                    match operator {
                        Binary::Add => left.checked_add(right),
                        Binary::Sub => left.checked_sub(rh?),
                        Binary::Mod if right > 0 => Some(0),
                        _ => paired.map(|v| v.0),
                    }
                })();
                let high = (|| {
                    let (left, right) = (lh?, rh?);
                    match operator {
                        Binary::Add => left.checked_add(right),
                        Binary::Sub => left.checked_sub(rl?),
                        Binary::Mod if right > 0 => Some(right - 1),
                        _ => paired.map(|v| v.1),
                    }
                })();
                (low, high)
            }
            ExprKind::Builtin(Builtin::Abs, values) => {
                let (low, high) = self.integer_interval(values[0], env, states);
                (
                    Some(0),
                    (|| Some(low?.checked_abs()?.max(high?.checked_abs()?)))(),
                )
            }
            ExprKind::Builtin(Builtin::ListLength, values) => (
                Some(0),
                self.list_bound(values[0], env, states)
                    .ok()
                    .and_then(|size| i128::try_from(size).ok()),
            ),
            ExprKind::Builtin(Builtin::SetSize, values) => (
                Some(0),
                self.set_size(values[0], env, states)
                    .ok()
                    .and_then(|size| i128::try_from(size).ok()),
            ),
            _ => (None, None),
        };
        if self.call_stack == key.3 {
            self.integer_cache.insert(key, interval);
        }
        interval
    }
}
