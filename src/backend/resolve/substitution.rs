use super::*;

impl Resolver<'_> {
    pub(super) fn substitute_expression(
        &mut self,
        id: ExprId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
    ) -> ExprId {
        self.substitute_expression_memo(id, substitutions, &mut BTreeMap::new())
    }

    fn substitute_expression_memo(
        &mut self,
        id: ExprId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
        memo: &mut BTreeMap<ExprId, ExprId>,
    ) -> ExprId {
        if let Some(result) = memo.get(&id) {
            return *result;
        }
        let expression = self.output.expression(id).clone();
        let mut substitute = |resolver: &mut Self, child| {
            resolver.substitute_expression_memo(child, substitutions, memo)
        };
        let kind = match expression.kind {
            ExprKind::Name(symbol) => return substitutions.get(&symbol).copied().unwrap_or(id),
            ExprKind::Prime(_) | ExprKind::Operator(_) | ExprKind::Unreachable(_) => return id,
            ExprKind::Lambda { parameters, body } => ExprKind::Lambda {
                parameters,
                body: substitute(self, body),
            },
            ExprKind::After(value) => ExprKind::After(substitute(self, value)),
            ExprKind::Unary(operator, value) => ExprKind::Unary(operator, substitute(self, value)),
            ExprKind::Binary(operator, left, right) => {
                ExprKind::Binary(operator, substitute(self, left), substitute(self, right))
            }
            ExprKind::Call(symbol, arguments) => ExprKind::Call(
                symbol,
                arguments
                    .into_iter()
                    .map(|argument| substitute(self, argument))
                    .collect(),
            ),
            ExprKind::Apply(function, arguments) => ExprKind::Apply(
                substitute(self, function),
                arguments
                    .into_iter()
                    .map(|argument| substitute(self, argument))
                    .collect(),
            ),
            ExprKind::Builtin(builtin, arguments) => ExprKind::Builtin(
                builtin,
                arguments
                    .into_iter()
                    .map(|argument| substitute(self, argument))
                    .collect(),
            ),
            ExprKind::Tuple(values) => ExprKind::Tuple(
                values
                    .into_iter()
                    .map(|value| substitute(self, value))
                    .collect(),
            ),
            ExprKind::Index(map, key) => {
                ExprKind::Index(substitute(self, map), substitute(self, key))
            }
            ExprKind::Position(tuple, position) => {
                ExprKind::Position(substitute(self, tuple), position)
            }
            ExprKind::Field(record, field) => ExprKind::Field(substitute(self, record), field),
            ExprKind::Record(fields) => ExprKind::Record(
                fields
                    .into_iter()
                    .map(|(name, value)| (name, substitute(self, value)))
                    .collect(),
            ),
            ExprKind::Message {
                constructor,
                fields,
            } => ExprKind::Message {
                constructor,
                fields: fields
                    .into_iter()
                    .map(|(name, value)| (name, substitute(self, value)))
                    .collect(),
            },
            ExprKind::RecordUpdate { source, fields } => ExprKind::RecordUpdate {
                source: substitute(self, source),
                fields: fields
                    .into_iter()
                    .map(|(name, value)| (name, substitute(self, value)))
                    .collect(),
            },
            ExprKind::MapLiteral(entries) => ExprKind::MapLiteral(
                entries
                    .into_iter()
                    .map(|(key, value)| (substitute(self, key), substitute(self, value)))
                    .collect(),
            ),
            ExprKind::MapUpdate {
                source,
                entries,
                fixed,
            } => ExprKind::MapUpdate {
                source: substitute(self, source),
                entries: entries
                    .into_iter()
                    .map(|(key, value)| (substitute(self, key), substitute(self, value)))
                    .collect(),
                fixed,
            },
            ExprKind::Map { binders, value } => ExprKind::Map {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, substitute(self, domain)))
                    .collect(),
                value: substitute(self, value),
            },
            ExprKind::SetFilter { binders, predicate } => ExprKind::SetFilter {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, substitute(self, domain)))
                    .collect(),
                predicate: substitute(self, predicate),
            },
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => ExprKind::SetMap {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, substitute(self, domain)))
                    .collect(),
                value: substitute(self, value),
                predicate: predicate.map(|predicate| substitute(self, predicate)),
            },
            ExprKind::Quant {
                universal,
                binder,
                domain,
                value,
            } => ExprKind::Quant {
                universal,
                binder,
                domain: substitute(self, domain),
                value: substitute(self, value),
            },
            ExprKind::Case { value, arms } => ExprKind::Case {
                value: substitute(self, value),
                arms: arms
                    .into_iter()
                    .map(|(pattern, value)| (pattern, substitute(self, value)))
                    .collect(),
            },
            ExprKind::Literal(_) => return id,
        };
        let mut effect = expression.effect.clone();
        effect.base = effect
            .base
            .max(self.expression_effect(&kind, &expression.effect).base);
        let replaced = ExprId(self.output.expressions.len());
        self.output.expressions.push(Expression {
            kind,
            effect,
            ..expression
        });
        memo.insert(id, replaced);
        replaced
    }

    pub(super) fn substitute_write(
        &mut self,
        write: Write,
        substitutions: &BTreeMap<SymbolId, ExprId>,
    ) -> Write {
        match write {
            Write::Keep(state) => Write::Keep(state),
            Write::Set {
                state,
                value,
                origin,
            } => Write::Set {
                state,
                value: self.substitute_expression(value, substitutions),
                origin,
            },
            Write::Uniform {
                state,
                binder,
                domain,
                value,
            } => Write::Uniform {
                state,
                binder,
                domain: self.substitute_expression(domain, substitutions),
                value: self.substitute_expression(value, substitutions),
            },
            Write::Entries {
                state,
                fixed,
                entries,
            } => Write::Entries {
                state,
                fixed,
                entries: entries
                    .into_iter()
                    .map(|entry| Entry {
                        keys: entry
                            .keys
                            .into_iter()
                            .map(|key| self.substitute_expression(key, substitutions))
                            .collect(),
                        value: self.substitute_expression(entry.value, substitutions),
                        guard: entry
                            .guard
                            .map(|guard| self.substitute_expression(guard, substitutions)),
                        origin: entry.origin,
                    })
                    .collect(),
            },
        }
    }
}
