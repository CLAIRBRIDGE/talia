use super::*;

impl Encoder<'_> {
    pub(super) fn quantifier_fits_budget(&self, members: usize, body: ExprId) -> bool {
        members == 0
            || self
                .quantifier_body_cost(body)
                .is_some_and(|cost| members.saturating_mul(cost.max(1)) <= MAX_EXPANDED_BODY_COPIES)
    }

    fn quantifier_body_cost(&self, id: ExprId) -> Option<usize> {
        if let Some(cost) = self.quantifier_body_costs.borrow().get(&id) {
            return *cost;
        }
        self.quantifier_body_costs.borrow_mut().insert(id, None);
        let cost = crate::stack::maybe_grow(|| self.uncached_quantifier_body_cost(id));
        self.quantifier_body_costs.borrow_mut().insert(id, cost);
        cost
    }

    fn uncached_quantifier_body_cost(&self, id: ExprId) -> Option<usize> {
        use ExprKind::*;
        let sum = |ids: &[ExprId]| self.sum_quantifier_costs(ids.iter().copied());
        match &self.model.expression(id).kind {
            Literal(_) | Prime(_) | Unreachable(_) => Some(0),
            Name(symbol) => match self.definitions[symbol.0] {
                Some(DefinitionKind::Value(value) | DefinitionKind::Reach(value)) => {
                    self.quantifier_body_cost(*value)
                }
                _ => Some(0),
            },
            Operator(symbol) => self.call_quantifier_cost(*symbol),
            Call(symbol, args) => {
                Some(sum(args)?.saturating_add(self.call_quantifier_cost(*symbol)?))
            }
            Apply(function, args)
                if matches!(self.model.expression(*function).kind, Lambda { .. }) =>
            {
                Some(sum(args)?.saturating_add(self.quantifier_body_cost(*function)?))
            }
            Apply(..) => None,
            Lambda { body, .. }
            | Unary(_, body)
            | After(body)
            | Position(body, _)
            | Field(body, _) => self.quantifier_body_cost(*body),
            Binary(_, a, b) | Index(a, b) => sum(&[*a, *b]),
            Builtin(
                core::Builtin::FoldSet
                | core::Builtin::FoldFunctionOn
                | core::Builtin::FoldFunction
                | core::Builtin::SumBy
                | core::Builtin::FoldList
                | core::Builtin::ListFilter
                | core::Builtin::ListMap,
                args,
            ) => (sum(args)? == 0).then_some(0),
            Builtin(_, args) | Tuple(args) => sum(args),
            Record(fields) | Message { fields, .. } => {
                self.sum_quantifier_costs(fields.iter().map(|(_, value)| *value))
            }
            RecordUpdate { source, fields } => self.sum_quantifier_costs(
                std::iter::once(*source).chain(fields.iter().map(|(_, value)| *value)),
            ),
            MapLiteral(entries) => {
                self.sum_quantifier_costs(entries.iter().flat_map(|(key, value)| [*key, *value]))
            }
            MapUpdate {
                source, entries, ..
            } => self.sum_quantifier_costs(
                std::iter::once(*source)
                    .chain(entries.iter().flat_map(|(key, value)| [*key, *value])),
            ),
            Map { binders, value }
            | SetFilter {
                binders,
                predicate: value,
            } => {
                let cost = self.sum_quantifier_costs(
                    std::iter::once(*value).chain(binders.iter().map(|(_, domain)| *domain)),
                )?;
                (cost == 0).then_some(0)
            }
            SetMap {
                binders,
                value,
                predicate,
            } => {
                let cost = self.sum_quantifier_costs(
                    std::iter::once(*value)
                        .chain(*predicate)
                        .chain(binders.iter().map(|(_, domain)| *domain)),
                )?;
                (cost == 0).then_some(0)
            }
            Case { value, arms } => self.sum_quantifier_costs(
                std::iter::once(*value).chain(arms.iter().map(|(_, value)| *value)),
            ),
            Quant { domain, value, .. } => {
                let members = self.closed_quantifier_domain_bound(*domain)?;
                let domain_copies = self.quantifier_body_cost(*domain)?;
                let copies = members.saturating_mul(self.quantifier_body_cost(*value)?.max(1));
                Some(domain_copies.saturating_add(copies))
            }
        }
    }

    fn sum_quantifier_costs(&self, values: impl IntoIterator<Item = ExprId>) -> Option<usize> {
        values.into_iter().try_fold(0usize, |copies, value| {
            Some(copies.saturating_add(self.quantifier_body_cost(value)?))
        })
    }

    fn call_quantifier_cost(&self, symbol: SymbolId) -> Option<usize> {
        let Some(DefinitionKind::Function { body, .. }) = self.definitions[symbol.0] else {
            return None;
        };
        let requires = self
            .model
            .function_contracts
            .get(&symbol)
            .and_then(|contract| contract.requires);
        self.sum_quantifier_costs(std::iter::once(*body).chain(requires))
    }

    fn closed_quantifier_domain_bound(&self, id: ExprId) -> Option<usize> {
        match &self.model.expression(id).kind {
            ExprKind::Builtin(Builtin::SetOf, values) => Some(values.len()),
            ExprKind::Builtin(Builtin::SetEmpty, _) => Some(0),
            ExprKind::Name(symbol) => match self.definitions[symbol.0] {
                Some(DefinitionKind::Value(source)) => self.closed_quantifier_domain_bound(*source),
                Some(DefinitionKind::Enum(variants)) => Some(variants.len()),
                _ => match &self.scenario[symbol.0] {
                    Some(Constant::Set(_, values)) => Some(values.len()),
                    _ => None,
                },
            },
            ExprKind::Binary(Binary::Range, low, high) => self.closed_range_size(*low, *high),
            ExprKind::Builtin(Builtin::Range, args) => self.closed_range_size(args[0], args[1]),
            ExprKind::Builtin(
                Builtin::SetUnion
                | Builtin::SetDifference
                | Builtin::SetIntersect
                | Builtin::SetInsert
                | Builtin::SetRemove,
                _,
            ) => match self.constant(id, &mut HashMap::new()).ok()? {
                Constant::Set(_, values) => Some(values.len()),
                _ => None,
            },
            _ => None,
        }
    }

    fn closed_range_size(&self, low: ExprId, high: ExprId) -> Option<usize> {
        let low = self.constant_int(low, &[]).ok()?;
        let high = self.constant_int(high, &[]).ok()?;
        if high < low {
            return Some(0);
        }
        usize::try_from(high.saturating_sub(low).saturating_add(1)).ok()
    }
}
