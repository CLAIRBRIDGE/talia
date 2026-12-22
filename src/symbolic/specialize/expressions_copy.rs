use super::*;

impl Specializer<'_> {
    pub(super) fn expression(
        &mut self,
        id: ExprId,
        substitution: &BTreeMap<usize, ValueType>,
        bindings: &BTreeMap<SymbolId, ExprId>,
    ) -> ExprId {
        let source_id = id;
        let expression = self.source.expression(id).clone();
        let child = |specializer: &mut Self, id| specializer.expression(id, substitution, bindings);
        let mut named = None;
        let kind = match expression.kind {
            ExprKind::Literal(value) => ExprKind::Literal(value),
            ExprKind::Unreachable(text) => ExprKind::Unreachable(text),
            ExprKind::Name(symbol) => {
                if let Some(value) = bindings.get(&symbol) {
                    return *value;
                }
                ExprKind::Name(symbol)
            }
            ExprKind::Operator(symbol) => ExprKind::Operator(symbol),
            ExprKind::Prime(symbol) => ExprKind::Prime(symbol),
            ExprKind::After(value) => ExprKind::After(child(self, value)),
            ExprKind::Unary(operator, value) => ExprKind::Unary(operator, child(self, value)),
            ExprKind::Binary(operator, left, right) => {
                ExprKind::Binary(operator, child(self, left), child(self, right))
            }
            ExprKind::Call(function, arguments) => {
                let arguments = arguments
                    .into_iter()
                    .map(|argument| child(self, argument))
                    .collect::<Vec<_>>();
                let result = specialize_type(&expression.ty, substitution);
                let (function, arguments) = if let Some(copy) = self.active.get(&function) {
                    (
                        *copy,
                        self.recursive_arguments(function, arguments, bindings),
                    )
                } else if self.specialized_functions.contains(&function) {
                    let nested_substitution = call_substitution(
                        self.source,
                        function,
                        arguments
                            .iter()
                            .map(|argument| self.output.expression(*argument).ty.clone()),
                        &result,
                    )
                    .unwrap_or_default();
                    self.function(function, nested_substitution, arguments, id)
                } else {
                    (function, arguments)
                };
                ExprKind::Call(function, arguments)
            }
            ExprKind::Lambda { parameters, body } => ExprKind::Lambda {
                parameters,
                body: child(self, body),
            },
            ExprKind::Apply(function, arguments) => {
                let function = child(self, function);
                let arguments = arguments
                    .into_iter()
                    .map(|argument| child(self, argument))
                    .collect::<Vec<_>>();
                match self.output.expression(function).kind.clone() {
                    ExprKind::Operator(target) => {
                        named = Some(function);
                        let result = specialize_type(&expression.ty, substitution);
                        let (target, arguments) = if self.specialized_functions.contains(&target) {
                            let nested_substitution = call_substitution(
                                self.source,
                                target,
                                arguments
                                    .iter()
                                    .map(|argument| self.output.expression(*argument).ty.clone()),
                                &result,
                            )
                            .unwrap_or_default();
                            self.function(target, nested_substitution, arguments, id)
                        } else {
                            (target, arguments)
                        };
                        ExprKind::Call(target, arguments)
                    }
                    ExprKind::Lambda { parameters, body }
                        if !self.ranged(function, &parameters) =>
                    {
                        let replacements = parameters.into_iter().zip(arguments).collect();
                        return self.output_expression(body, &replacements);
                    }
                    _ => ExprKind::Apply(function, arguments),
                }
            }
            ExprKind::Builtin(builtin, arguments) => ExprKind::Builtin(
                builtin,
                arguments
                    .into_iter()
                    .map(|argument| child(self, argument))
                    .collect(),
            ),
            ExprKind::Tuple(values) => {
                ExprKind::Tuple(values.into_iter().map(|value| child(self, value)).collect())
            }
            ExprKind::Index(map, key) => ExprKind::Index(child(self, map), child(self, key)),
            ExprKind::Position(tuple, position) => ExprKind::Position(child(self, tuple), position),
            ExprKind::Field(record, field) => ExprKind::Field(child(self, record), field),
            ExprKind::Record(fields) => ExprKind::Record(
                fields
                    .into_iter()
                    .map(|(name, value)| (name, child(self, value)))
                    .collect(),
            ),
            ExprKind::Message {
                constructor,
                fields,
            } => ExprKind::Message {
                constructor,
                fields: fields
                    .into_iter()
                    .map(|(name, value)| (name, child(self, value)))
                    .collect(),
            },
            ExprKind::RecordUpdate { source, fields } => ExprKind::RecordUpdate {
                source: child(self, source),
                fields: fields
                    .into_iter()
                    .map(|(name, value)| (name, child(self, value)))
                    .collect(),
            },
            ExprKind::MapLiteral(entries) => ExprKind::MapLiteral(
                entries
                    .into_iter()
                    .map(|(key, value)| (child(self, key), child(self, value)))
                    .collect(),
            ),
            ExprKind::MapUpdate {
                source,
                entries,
                fixed,
            } => ExprKind::MapUpdate {
                source: child(self, source),
                entries: entries
                    .into_iter()
                    .map(|(key, value)| (child(self, key), child(self, value)))
                    .collect(),
                fixed,
            },
            ExprKind::Map { binders, value } => ExprKind::Map {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, child(self, domain)))
                    .collect(),
                value: child(self, value),
            },
            ExprKind::SetFilter { binders, predicate } => ExprKind::SetFilter {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, child(self, domain)))
                    .collect(),
                predicate: child(self, predicate),
            },
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => ExprKind::SetMap {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, child(self, domain)))
                    .collect(),
                value: child(self, value),
                predicate: predicate.map(|predicate| child(self, predicate)),
            },
            ExprKind::Quant {
                universal,
                binder,
                domain,
                value,
            } => ExprKind::Quant {
                universal,
                binder,
                domain: child(self, domain),
                value: child(self, value),
            },
            ExprKind::Case { value, arms } => ExprKind::Case {
                value: child(self, value),
                arms: arms
                    .into_iter()
                    .map(|(pattern, value)| (pattern, child(self, value)))
                    .collect(),
            },
        };
        let id = ExprId(self.output.expressions.len());
        self.output.expressions.push(Expression {
            kind,
            ty: specialize_type(&expression.ty, substitution),
            effect: expression.effect,
            origin: expression.origin,
        });
        if let Some(site) = named {
            self.output.value_calls.insert(id, site);
        }
        self.copy_lambda_result(source_id, id);
        if let Some(mut recursive) = self.source.recursive_calls.get(&source_id).cloned() {
            if let Some(copy) = self.active.get(&recursive.function) {
                recursive.function = *copy;
            }
            self.output.recursive_calls.insert(id, recursive);
        }
        id
    }

    pub(super) fn output_expression(
        &mut self,
        id: ExprId,
        replacements: &BTreeMap<SymbolId, ExprId>,
    ) -> ExprId {
        let expression = self.output.expression(id).clone();
        if let ExprKind::Name(symbol) = &expression.kind
            && let Some(value) = replacements.get(symbol)
        {
            return *value;
        }
        let child = |this: &mut Self, id| this.output_expression(id, replacements);
        let mut named = None;
        let kind = match expression.kind {
            ExprKind::Literal(value) => ExprKind::Literal(value),
            ExprKind::Unreachable(text) => ExprKind::Unreachable(text),
            ExprKind::Name(symbol) => ExprKind::Name(symbol),
            ExprKind::Operator(symbol) => ExprKind::Operator(symbol),
            ExprKind::Prime(symbol) => ExprKind::Prime(symbol),
            ExprKind::After(value) => ExprKind::After(child(self, value)),
            ExprKind::Unary(operator, value) => ExprKind::Unary(operator, child(self, value)),
            ExprKind::Binary(operator, left, right) => {
                ExprKind::Binary(operator, child(self, left), child(self, right))
            }
            ExprKind::Call(function, arguments) => ExprKind::Call(
                function,
                arguments
                    .into_iter()
                    .map(|argument| child(self, argument))
                    .collect(),
            ),
            ExprKind::Apply(function, arguments) => {
                let function = child(self, function);
                let arguments = arguments
                    .into_iter()
                    .map(|argument| child(self, argument))
                    .collect::<Vec<_>>();
                match self.output.expression(function).kind.clone() {
                    ExprKind::Operator(target) => {
                        named = Some(function);
                        ExprKind::Call(target, arguments)
                    }
                    ExprKind::Lambda { parameters, body }
                        if !self.ranged(function, &parameters) =>
                    {
                        let inner = parameters.into_iter().zip(arguments).collect();
                        return self.output_expression(body, &inner);
                    }
                    _ => ExprKind::Apply(function, arguments),
                }
            }
            ExprKind::Lambda { parameters, body } => ExprKind::Lambda {
                parameters,
                body: child(self, body),
            },
            ExprKind::Builtin(builtin, values) => ExprKind::Builtin(
                builtin,
                values.into_iter().map(|value| child(self, value)).collect(),
            ),
            ExprKind::Tuple(values) => {
                ExprKind::Tuple(values.into_iter().map(|value| child(self, value)).collect())
            }
            ExprKind::Index(left, right) => ExprKind::Index(child(self, left), child(self, right)),
            ExprKind::Position(value, position) => ExprKind::Position(child(self, value), position),
            ExprKind::Field(value, field) => ExprKind::Field(child(self, value), field),
            ExprKind::Record(fields) => ExprKind::Record(
                fields
                    .into_iter()
                    .map(|(name, value)| (name, child(self, value)))
                    .collect(),
            ),
            ExprKind::Message {
                constructor,
                fields,
            } => ExprKind::Message {
                constructor,
                fields: fields
                    .into_iter()
                    .map(|(name, value)| (name, child(self, value)))
                    .collect(),
            },
            ExprKind::RecordUpdate { source, fields } => ExprKind::RecordUpdate {
                source: child(self, source),
                fields: fields
                    .into_iter()
                    .map(|(name, value)| (name, child(self, value)))
                    .collect(),
            },
            ExprKind::MapLiteral(entries) => ExprKind::MapLiteral(
                entries
                    .into_iter()
                    .map(|(key, value)| (child(self, key), child(self, value)))
                    .collect(),
            ),
            ExprKind::MapUpdate {
                source,
                entries,
                fixed,
            } => ExprKind::MapUpdate {
                source: child(self, source),
                entries: entries
                    .into_iter()
                    .map(|(key, value)| (child(self, key), child(self, value)))
                    .collect(),
                fixed,
            },
            ExprKind::Map { binders, value } => ExprKind::Map {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, child(self, domain)))
                    .collect(),
                value: child(self, value),
            },
            ExprKind::SetFilter { binders, predicate } => ExprKind::SetFilter {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, child(self, domain)))
                    .collect(),
                predicate: child(self, predicate),
            },
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => ExprKind::SetMap {
                binders: binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, child(self, domain)))
                    .collect(),
                value: child(self, value),
                predicate: predicate.map(|predicate| child(self, predicate)),
            },
            ExprKind::Quant {
                universal,
                binder,
                domain,
                value,
            } => ExprKind::Quant {
                universal,
                binder,
                domain: child(self, domain),
                value: child(self, value),
            },
            ExprKind::Case { value, arms } => ExprKind::Case {
                value: child(self, value),
                arms: arms
                    .into_iter()
                    .map(|(pattern, value)| (pattern, child(self, value)))
                    .collect(),
            },
        };
        let next = ExprId(self.output.expressions.len());
        self.output
            .expressions
            .push(Expression { kind, ..expression });
        if let Some(site) = named {
            self.output.value_calls.insert(next, site);
        }
        self.copy_lambda_result(id, next);
        if let Some(recursive) = self.output.recursive_calls.get(&id).cloned() {
            self.output.recursive_calls.insert(next, recursive);
        }
        next
    }

    fn recursive_arguments(
        &self,
        function: SymbolId,
        arguments: Vec<ExprId>,
        bindings: &BTreeMap<SymbolId, ExprId>,
    ) -> Vec<ExprId> {
        let signature = self.source.symbol(function).signature.as_ref().unwrap();
        let mut data = Vec::with_capacity(arguments.len());
        for (parameter, argument) in signature.parameters.iter().zip(&arguments) {
            if !matches!(
                self.source.symbol(*parameter).ty,
                Some(ValueType::Function(..))
            ) {
                data.push(*argument);
            } else if bindings.get(parameter) != Some(argument) {
                return arguments;
            }
        }
        data
    }

    fn ranged(&self, lambda: ExprId, parameters: &[SymbolId]) -> bool {
        self.output.lambda_results.contains_key(&lambda)
            || parameters
                .iter()
                .any(|parameter| self.output.refinements.contains_key(parameter))
    }

    fn copy_lambda_result(&mut self, lambda: ExprId, copy: ExprId) {
        if let Some(refinement) = self.output.lambda_results.get(&lambda).cloned() {
            self.output.lambda_results.insert(copy, refinement);
        }
    }
}
