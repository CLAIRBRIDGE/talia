use super::*;

impl Lowering<'_> {
    pub(super) fn substituted_expression(
        &mut self,
        id: CoreExprId,
        substitutions: &std::collections::BTreeMap<SymbolId, TlaId>,
    ) -> TlaId {
        let root = self.expression(id);
        let mut memo = std::collections::HashMap::new();
        self.substitute_tla(root, substitutions, &mut memo)
    }

    pub(super) fn substitute_tla(
        &mut self,
        id: TlaId,
        substitutions: &std::collections::BTreeMap<SymbolId, TlaId>,
        memo: &mut std::collections::HashMap<usize, TlaId>,
    ) -> TlaId {
        if let Some(result) = memo.get(&id.0).copied() {
            return result;
        }
        if crate::backend::text_stop::stopped() {
            return id;
        }
        let node = self.module.expressions[id.0].clone();
        let mut child =
            |lowering: &mut Self, child| lowering.substitute_tla(child, substitutions, memo);
        let kind = match node.kind {
            tla::Kind::Name(symbol) => {
                return substitutions.get(&symbol).copied().unwrap_or(id);
            }
            tla::Kind::Literal(_) | tla::Kind::Builtin(_) | tla::Kind::Prime(_) => return id,
            tla::Kind::After(value) => tla::Kind::After(child(self, value)),
            tla::Kind::Unary(operator, value) => tla::Kind::Unary(operator, child(self, value)),
            tla::Kind::Binary(operator, left, right) => {
                tla::Kind::Binary(operator, child(self, left), child(self, right))
            }
            tla::Kind::And(values) => {
                tla::Kind::And(values.into_iter().map(|value| child(self, value)).collect())
            }
            tla::Kind::Or(values) => {
                tla::Kind::Or(values.into_iter().map(|value| child(self, value)).collect())
            }
            tla::Kind::Tuple(values) => {
                tla::Kind::Tuple(values.into_iter().map(|value| child(self, value)).collect())
            }
            tla::Kind::Record(fields) => tla::Kind::Record(
                fields
                    .into_iter()
                    .map(|(name, value)| (name, child(self, value)))
                    .collect(),
            ),
            tla::Kind::RecordSet(fields) => tla::Kind::RecordSet(
                fields
                    .into_iter()
                    .map(|(name, value)| (name, child(self, value)))
                    .collect(),
            ),
            tla::Kind::FunctionLiteral(entries) => tla::Kind::FunctionLiteral(
                entries
                    .into_iter()
                    .map(|(key, value)| (child(self, key), child(self, value)))
                    .collect(),
            ),
            tla::Kind::FunctionSet { domain, range } => tla::Kind::FunctionSet {
                domain: child(self, domain),
                range: child(self, range),
            },
            tla::Kind::Lambda { parameters, body } => tla::Kind::Lambda {
                parameters,
                body: child(self, body),
            },
            tla::Kind::Except { source, fields } => tla::Kind::Except {
                source: child(self, source),
                fields: fields
                    .into_iter()
                    .map(|(name, value)| (name, child(self, value)))
                    .collect(),
            },
            tla::Kind::FunctionExcept { source, entries } => tla::Kind::FunctionExcept {
                source: child(self, source),
                entries: entries
                    .into_iter()
                    .map(|(keys, value)| {
                        (
                            keys.into_iter().map(|key| child(self, key)).collect(),
                            child(self, value),
                        )
                    })
                    .collect(),
            },
            tla::Kind::Set(values) => {
                tla::Kind::Set(values.into_iter().map(|value| child(self, value)).collect())
            }
            tla::Kind::Call(function, arguments) => tla::Kind::Call(
                child(self, function),
                arguments
                    .into_iter()
                    .map(|argument| child(self, argument))
                    .collect(),
            ),
            tla::Kind::Enabled(action) => tla::Kind::Enabled(child(self, action)),
            tla::Kind::If { condition, yes, no } => tla::Kind::If {
                condition: child(self, condition),
                yes: child(self, yes),
                no: child(self, no),
            },
            tla::Kind::Index(map, key) => tla::Kind::Index(child(self, map), child(self, key)),
            tla::Kind::Field(record, field) => tla::Kind::Field(child(self, record), field),
            tla::Kind::SetMapCartesian { binders, value } => tla::Kind::SetMapCartesian {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, child(self, domain)))
                    .collect(),
                value: child(self, value),
            },
            tla::Kind::Map { binders, value } => tla::Kind::Map {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, child(self, domain)))
                    .collect(),
                value: child(self, value),
            },
            tla::Kind::SetFilter {
                binder,
                domain,
                predicate,
            } => tla::Kind::SetFilter {
                binder,
                domain: child(self, domain),
                predicate: child(self, predicate),
            },
            tla::Kind::SetMap {
                binders,
                value,
                predicate,
            } => tla::Kind::SetMap {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, child(self, domain)))
                    .collect(),
                value: child(self, value),
                predicate: predicate.map(|predicate| child(self, predicate)),
            },
            tla::Kind::Quant {
                universal,
                binder,
                domain,
                value,
            } => tla::Kind::Quant {
                universal,
                binder,
                domain: child(self, domain),
                value: child(self, value),
            },
            tla::Kind::Choose {
                binder,
                domain,
                predicate,
            } => tla::Kind::Choose {
                binder,
                domain: child(self, domain),
                predicate: child(self, predicate),
            },
            tla::Kind::Case(arms) => tla::Kind::Case(
                arms.into_iter()
                    .map(|(condition, value)| {
                        (
                            condition.map(|condition| child(self, condition)),
                            child(self, value),
                        )
                    })
                    .collect(),
            ),
            tla::Kind::Let { bindings, value } => tla::Kind::Let {
                bindings: bindings
                    .into_iter()
                    .map(|(symbol, value)| (symbol, child(self, value)))
                    .collect(),
                value: child(self, value),
            },
            tla::Kind::LetOperator {
                name,
                parameters,
                body,
                value,
            } => tla::Kind::LetOperator {
                name,
                parameters,
                body: child(self, body),
                value: child(self, value),
            },
            tla::Kind::LetFunction {
                name,
                binder,
                domain,
                body,
                value,
            } => tla::Kind::LetFunction {
                name,
                binder,
                domain: child(self, domain),
                body: child(self, body),
                value: child(self, value),
            },
            tla::Kind::Stutter { action, frame } => tla::Kind::Stutter {
                action: child(self, action),
                frame: child(self, frame),
            },
            tla::Kind::TemporalStep {
                persistent,
                action,
                frame,
            } => tla::Kind::TemporalStep {
                persistent,
                action: child(self, action),
                frame: child(self, frame),
            },
            tla::Kind::Fairness {
                strong,
                frame,
                action,
            } => tla::Kind::Fairness {
                strong,
                frame: child(self, frame),
                action: child(self, action),
            },
        };
        let result = self.module.push(kind, &node.origin);
        memo.insert(id.0, result);
        if let Some((condition, body)) = self.runtime_guards.get(&id.0).copied() {
            let condition = self.substitute_tla(condition, substitutions, memo);
            let body = self.substitute_tla(body, substitutions, memo);
            self.runtime_guards.insert(result.0, (condition, body));
        }
        result
    }
}
