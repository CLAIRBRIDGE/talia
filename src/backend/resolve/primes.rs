use super::*;

impl Resolver<'_> {
    pub(super) fn replace_primes(
        &mut self,
        id: ExprId,
        replacements: &BTreeMap<SymbolId, ExprId>,
    ) -> ast::Result<ExprId> {
        let expression = self.output.expression(id).clone();
        let recurse = |this: &mut Self, child| this.replace_primes(child, replacements);
        let kind = match expression.kind {
            ExprKind::Prime(symbol) => return Ok(replacements[&symbol]),
            ExprKind::Literal(_)
            | ExprKind::Name(_)
            | ExprKind::Operator(_)
            | ExprKind::Unreachable(_) => return Ok(id),
            ExprKind::Lambda { parameters, body } => ExprKind::Lambda {
                parameters,
                body: recurse(self, body)?,
            },
            ExprKind::After(value) => ExprKind::After(recurse(self, value)?),
            ExprKind::Unary(operator, value) => ExprKind::Unary(operator, recurse(self, value)?),
            ExprKind::Binary(operator, left, right) => {
                ExprKind::Binary(operator, recurse(self, left)?, recurse(self, right)?)
            }
            ExprKind::Call(symbol, values) => ExprKind::Call(
                symbol,
                values
                    .into_iter()
                    .map(|value| recurse(self, value))
                    .collect::<ast::Result<_>>()?,
            ),
            ExprKind::Apply(function, values) => ExprKind::Apply(
                recurse(self, function)?,
                values
                    .into_iter()
                    .map(|value| recurse(self, value))
                    .collect::<ast::Result<_>>()?,
            ),
            ExprKind::Builtin(builtin, values) => ExprKind::Builtin(
                builtin,
                values
                    .into_iter()
                    .map(|value| recurse(self, value))
                    .collect::<ast::Result<_>>()?,
            ),
            ExprKind::Tuple(values) => ExprKind::Tuple(
                values
                    .into_iter()
                    .map(|value| recurse(self, value))
                    .collect::<ast::Result<_>>()?,
            ),
            ExprKind::Index(map, key) => ExprKind::Index(recurse(self, map)?, recurse(self, key)?),
            ExprKind::Position(tuple, position) => {
                ExprKind::Position(recurse(self, tuple)?, position)
            }
            ExprKind::Field(record, field) => ExprKind::Field(recurse(self, record)?, field),
            ExprKind::Record(fields) => ExprKind::Record(
                fields
                    .into_iter()
                    .map(|(name, value)| Ok((name, recurse(self, value)?)))
                    .collect::<ast::Result<_>>()?,
            ),
            ExprKind::Message {
                constructor,
                fields,
            } => ExprKind::Message {
                constructor,
                fields: fields
                    .into_iter()
                    .map(|(name, value)| Ok((name, recurse(self, value)?)))
                    .collect::<ast::Result<_>>()?,
            },
            ExprKind::RecordUpdate { source, fields } => ExprKind::RecordUpdate {
                source: recurse(self, source)?,
                fields: fields
                    .into_iter()
                    .map(|(name, value)| Ok((name, recurse(self, value)?)))
                    .collect::<ast::Result<_>>()?,
            },
            ExprKind::MapLiteral(entries) => ExprKind::MapLiteral(
                entries
                    .into_iter()
                    .map(|(key, value)| Ok((recurse(self, key)?, recurse(self, value)?)))
                    .collect::<ast::Result<_>>()?,
            ),
            ExprKind::MapUpdate {
                source,
                entries,
                fixed,
            } => ExprKind::MapUpdate {
                source: recurse(self, source)?,
                entries: entries
                    .into_iter()
                    .map(|(key, value)| Ok((recurse(self, key)?, recurse(self, value)?)))
                    .collect::<ast::Result<_>>()?,
                fixed,
            },
            ExprKind::Map { binders, value } => ExprKind::Map {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| Ok((binder, recurse(self, domain)?)))
                    .collect::<ast::Result<_>>()?,
                value: recurse(self, value)?,
            },
            ExprKind::SetFilter { binders, predicate } => ExprKind::SetFilter {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| Ok((binder, recurse(self, domain)?)))
                    .collect::<ast::Result<_>>()?,
                predicate: recurse(self, predicate)?,
            },
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => ExprKind::SetMap {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| Ok((binder, recurse(self, domain)?)))
                    .collect::<ast::Result<_>>()?,
                value: recurse(self, value)?,
                predicate: predicate
                    .map(|predicate| recurse(self, predicate))
                    .transpose()?,
            },
            ExprKind::Quant {
                universal,
                binder,
                domain,
                value,
            } => ExprKind::Quant {
                universal,
                binder,
                domain: recurse(self, domain)?,
                value: recurse(self, value)?,
            },
            ExprKind::Case { value, arms } => ExprKind::Case {
                value: recurse(self, value)?,
                arms: arms
                    .into_iter()
                    .map(|(pattern, value)| Ok((pattern, recurse(self, value)?)))
                    .collect::<ast::Result<_>>()?,
            },
        };
        let replaced = ExprId(self.output.expressions.len());
        let effect = self.resolved_expression_effect(&kind, &expression.effect);
        self.output.expressions.push(Expression {
            kind,
            effect,
            ..expression
        });
        Ok(replaced)
    }

    pub(super) fn resolved_expression_effect(&self, kind: &ExprKind, original: &Effect) -> Effect {
        if original.base != Level::Action {
            return original.clone();
        }
        self.expression_effect(kind, original)
    }

    pub(super) fn expression_effect(&self, kind: &ExprKind, original: &Effect) -> Effect {
        let constant = || Effect::at(Level::Constant);
        let child = |id: ExprId| self.output.expression(id).effect.clone();
        match kind {
            ExprKind::Literal(_) | ExprKind::Operator(_) | ExprKind::Unreachable(_) => constant(),
            ExprKind::Name(symbol) => self.output.symbol(*symbol).effect.clone(),
            ExprKind::Lambda { body, .. } => child(*body),
            ExprKind::Prime(_) => original.clone(),
            ExprKind::After(_) => original.clone(),
            ExprKind::Unary(_, value)
            | ExprKind::Field(value, _)
            | ExprKind::Position(value, _) => child(*value),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                child(*left).join(&child(*right))
            }
            ExprKind::Call(symbol, arguments) => {
                let signature = self.output.symbol(*symbol).signature.as_ref().unwrap();
                let mut effect = Effect::at(signature.effect.base);
                for dependency in &signature.effect.parameters {
                    if let Some(index) = signature
                        .parameters
                        .iter()
                        .position(|parameter| parameter == dependency)
                    {
                        effect = effect.join(&child(arguments[index]));
                    } else {
                        effect = effect.join(&Effect::parameter(*dependency));
                    }
                }
                effect
            }
            ExprKind::Apply(function, arguments) => {
                arguments.iter().fold(child(*function), |effect, argument| {
                    effect.join(&child(*argument))
                })
            }
            ExprKind::Builtin(_, arguments) => {
                arguments.iter().fold(constant(), |effect, argument| {
                    effect.join(&child(*argument))
                })
            }
            ExprKind::Tuple(values) => values
                .iter()
                .fold(constant(), |effect, value| effect.join(&child(*value))),
            ExprKind::Record(fields) | ExprKind::Message { fields, .. } => fields
                .iter()
                .fold(constant(), |effect, (_, value)| effect.join(&child(*value))),
            ExprKind::RecordUpdate { source, fields } => {
                fields.iter().fold(child(*source), |effect, (_, value)| {
                    effect.join(&child(*value))
                })
            }
            ExprKind::MapLiteral(entries) => {
                entries.iter().fold(constant(), |effect, (key, value)| {
                    effect.join(&child(*key)).join(&child(*value))
                })
            }
            ExprKind::MapUpdate {
                source, entries, ..
            } => entries.iter().fold(child(*source), |effect, (key, value)| {
                effect.join(&child(*key)).join(&child(*value))
            }),
            ExprKind::Map { binders, value }
            | ExprKind::SetFilter {
                binders,
                predicate: value,
            } => binders
                .iter()
                .fold(constant(), |effect, (_, domain)| {
                    effect.join(&child(*domain))
                })
                .join(&child(*value)),
            ExprKind::Quant { domain, value, .. } => child(*domain).join(&child(*value)),
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => binders
                .iter()
                .fold(constant(), |effect, (_, domain)| {
                    effect.join(&child(*domain))
                })
                .join(&child(*value))
                .join(&predicate.map_or_else(constant, child)),
            ExprKind::Case { value, arms } => arms
                .iter()
                .fold(child(*value), |effect, (_, arm)| effect.join(&child(*arm))),
        }
    }

    pub(super) fn prime_dependencies(&self, id: ExprId, output: &mut BTreeSet<SymbolId>) {
        match &self.output.expression(id).kind {
            ExprKind::Prime(symbol) => {
                output.insert(*symbol);
            }
            ExprKind::After(value) => self.prime_dependencies(*value, output),
            ExprKind::Literal(_)
            | ExprKind::Name(_)
            | ExprKind::Operator(_)
            | ExprKind::Unreachable(_) => {}
            ExprKind::Lambda { body, .. } => self.prime_dependencies(*body, output),
            ExprKind::Unary(_, value)
            | ExprKind::Field(value, _)
            | ExprKind::Position(value, _) => self.prime_dependencies(*value, output),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                self.prime_dependencies(*left, output);
                self.prime_dependencies(*right, output);
            }
            ExprKind::Call(_, values) | ExprKind::Builtin(_, values) | ExprKind::Tuple(values) => {
                for value in values {
                    self.prime_dependencies(*value, output);
                }
            }
            ExprKind::Apply(function, values) => {
                self.prime_dependencies(*function, output);
                for value in values {
                    self.prime_dependencies(*value, output);
                }
            }
            ExprKind::Record(fields) | ExprKind::Message { fields, .. } => {
                for (_, value) in fields {
                    self.prime_dependencies(*value, output);
                }
            }
            ExprKind::RecordUpdate { source, fields } => {
                self.prime_dependencies(*source, output);
                for (_, value) in fields {
                    self.prime_dependencies(*value, output);
                }
            }
            ExprKind::MapLiteral(entries) => {
                for (key, value) in entries {
                    self.prime_dependencies(*key, output);
                    self.prime_dependencies(*value, output);
                }
            }
            ExprKind::MapUpdate {
                source, entries, ..
            } => {
                self.prime_dependencies(*source, output);
                for (key, value) in entries {
                    self.prime_dependencies(*key, output);
                    self.prime_dependencies(*value, output);
                }
            }
            ExprKind::Map { binders, value } => {
                for (_, domain) in binders {
                    self.prime_dependencies(*domain, output);
                }
                self.prime_dependencies(*value, output);
            }
            ExprKind::Quant { domain, value, .. } => {
                self.prime_dependencies(*domain, output);
                self.prime_dependencies(*value, output);
            }
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => {
                for (_, domain) in binders {
                    self.prime_dependencies(*domain, output);
                }
                if let Some(predicate) = predicate {
                    self.prime_dependencies(*predicate, output);
                }
                self.prime_dependencies(*value, output);
            }
            ExprKind::SetFilter { binders, predicate } => {
                for (_, domain) in binders {
                    self.prime_dependencies(*domain, output);
                }
                self.prime_dependencies(*predicate, output);
            }
            ExprKind::Case { value, arms } => {
                self.prime_dependencies(*value, output);
                for (_, arm) in arms {
                    self.prime_dependencies(*arm, output);
                }
            }
        }
    }

    pub(super) fn expression_has_prime(&self, id: ExprId) -> bool {
        let mut dependencies = BTreeSet::new();
        self.prime_dependencies(id, &mut dependencies);
        !dependencies.is_empty()
    }
}
