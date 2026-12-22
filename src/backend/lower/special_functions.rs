use super::*;

impl Lowering<'_> {
    pub(super) fn capture_recursive_operator(
        &mut self,
        function: SymbolId,
    ) -> Option<(SymbolId, Vec<(SymbolId, SymbolId)>)> {
        if self.apalache || !self.source.function_contracts.get(&function)?.recursive {
            return None;
        }
        let signature = self.source.symbol(function).signature.as_ref()?.clone();
        let (callbacks, data): (Vec<_>, Vec<_>) = signature
            .parameters
            .iter()
            .enumerate()
            .partition(|(_, parameter)| {
                matches!(
                    self.source.symbol(**parameter).ty,
                    Some(ValueType::Function(..))
                )
            });
        if callbacks.is_empty() || data.is_empty() {
            return None;
        }
        if recursion::changed_function_argument(self.source, function).is_some() {
            return None;
        }
        let positions = data.iter().map(|(position, _)| *position).collect();
        let data_parameters = data
            .iter()
            .map(|(_, parameter)| {
                let ty = self.source.symbol(**parameter).ty.clone().unwrap();
                (**parameter, self.fresh(ty))
            })
            .collect::<Vec<_>>();
        let helper = self.special(
            &format!("TaliaRecursive_{}", self.module.symbols.len()),
            None,
        );
        let parameters = data_parameters
            .iter()
            .map(|(_, local)| *local)
            .collect::<Vec<_>>();
        self.annotate_local_operator(helper, &parameters, signature.result);
        self.module.recursive.remove(&function);
        self.module.recursive.insert(helper);
        self.recursive_operator_context = Some((function, helper, positions));
        self.expressions.fill(None);
        Some((helper, data_parameters))
    }

    pub(super) fn finish_recursive_operator(
        &mut self,
        helper: SymbolId,
        data_parameters: &[(SymbolId, SymbolId)],
        body: TlaId,
    ) -> TlaId {
        let substitutions = data_parameters
            .iter()
            .map(|(parameter, local)| (*parameter, self.name(*local)))
            .collect();
        let body = self.substitute_tla(body, &substitutions, &mut Default::default());
        let arguments = data_parameters
            .iter()
            .map(|(parameter, _)| self.name(*parameter))
            .collect();
        let function = self.name(helper);
        let value = self.call_node(function, arguments);
        let parameters = data_parameters.iter().map(|(_, local)| *local).collect();
        self.recursive_operator_context = None;
        self.expressions.fill(None);
        self.node(tla::Kind::LetOperator {
            name: helper,
            parameters,
            body,
            value,
        })
    }

    fn ordinary_function_call(&mut self, symbol: SymbolId, values: Vec<TlaId>) -> TlaId {
        let function = self.name(symbol);
        let call = self.node(tla::Kind::Call(function, values.clone()));
        if let Some(contract) = self.source.function_contracts.get(&symbol)
            && !contract.recursive
            && let Some(requires) = contract.requires
        {
            let signature = self.source.symbol(symbol).signature.clone().unwrap();
            let substitutions = signature.parameters.iter().copied().zip(values).collect();
            let condition = self.substituted_expression(requires, &substitutions);
            let message = self.message(&format!(
                "call to '{}' violates requires",
                self.source
                    .names
                    .written(&self.source.symbol(symbol).source_name)
            ));
            let checked = self.assertion(condition, message);
            let fallback = if signature.result.complete() {
                self.default_value(&signature.result)
            } else {
                call
            };
            return self.if_then_else(checked, call, fallback);
        }
        call
    }

    pub(super) fn special_functions(
        &mut self,
        id: CoreExprId,
        kind: source::ExprKind,
    ) -> Option<TlaId> {
        use source::{Binary, Builtin as B, ExprKind as E, Literal};
        let result = match kind {
            E::Operator(symbol) => {
                let requires = self
                    .source
                    .function_contracts
                    .get(&symbol)
                    .is_some_and(|contract| !contract.recursive && contract.requires.is_some());
                let parameters = (self.source.symbol(symbol).signature.as_ref())
                    .map(|signature| signature.parameters.clone())
                    .unwrap_or_default();
                let ranged = parameters.iter().any(|parameter| {
                    let ty = self.source.symbol(*parameter).ty.clone().unwrap();
                    let refinement = self.source.refinements.get(parameter);
                    let refinement = refinement.cloned().unwrap_or_default();
                    self.has_ranges(&ty, &refinement, &mut Default::default())
                });
                if requires || ranged {
                    let origin = self.source.expression(id).origin.clone();
                    let mut values = Vec::with_capacity(parameters.len());
                    for parameter in &parameters {
                        let value = self.name(*parameter);
                        let ty = self.source.symbol(*parameter).ty.clone().unwrap();
                        let refinement = self.source.refinements.get(parameter);
                        let refinement = refinement.cloned().unwrap_or_default();
                        let label = self.source.symbol(*parameter).source_name.clone();
                        values.push(self.checked_value(&ty, &refinement, value, &label, &origin));
                    }
                    let body = self.ordinary_function_call(symbol, values.clone());
                    let body = self.strict_operator(symbol, &values, body, id);
                    self.node(tla::Kind::Lambda { parameters, body })
                } else {
                    self.name(symbol)
                }
            }
            E::Lambda { parameters, body } => {
                let body = self.lambda_body(id, &parameters, body);
                self.node(tla::Kind::Lambda { parameters, body })
            }
            E::Apply(function, arguments) => {
                let types = arguments
                    .iter()
                    .map(|argument| self.source.expression(*argument).ty.clone())
                    .collect();
                let mut values = arguments
                    .iter()
                    .map(|argument| self.expression(*argument))
                    .collect::<Vec<_>>();
                let named = self.name_nested_call_lambdas(&arguments, &mut values);
                let arguments = values;
                let value = if let E::Lambda { parameters, body } =
                    self.source.expression(function).kind.clone()
                {
                    let binders = parameters
                        .iter()
                        .copied()
                        .zip(
                            arguments
                                .iter()
                                .map(|argument| self.node(tla::Kind::Set(vec![*argument]))),
                        )
                        .collect();
                    let body = self.lambda_body(function, &parameters, body);
                    let function = self.node(tla::Kind::Map {
                        binders,
                        value: body,
                    });
                    let key = if let [argument] = arguments.as_slice() {
                        *argument
                    } else {
                        self.typed_tuple(arguments, &ValueType::tuple(types))
                    };
                    self.node(tla::Kind::Index(function, key))
                } else {
                    let function = self.expression(function);
                    let result = self.source.expression(id).ty.clone();
                    self.lambda_free_operator(function, result, |lowering, function| {
                        lowering.call_node(function, arguments)
                    })
                };
                self.bind_call_lambdas(named, value)
            }
            E::Quant {
                universal,
                binder,
                domain,
                value,
            } if self.apalache => {
                let E::Binary(Binary::Range, low, high) =
                    self.source.expression(domain).kind.clone()
                else {
                    return None;
                };
                if !matches!(
                    &self.source.expression(low).kind,
                    E::Literal(Literal::Int(value)) if value == "1"
                ) {
                    return None;
                }
                let E::Builtin(B::ListLength, arguments) =
                    self.source.expression(high).kind.clone()
                else {
                    return None;
                };
                let [sequence] = arguments.as_slice() else {
                    return None;
                };
                let sequence = self.expression(*sequence);
                let domain = self.domain(sequence);
                let value = self.expression(value);
                self.node(tla::Kind::Quant {
                    universal,
                    binder,
                    domain,
                    value,
                })
            }
            E::Call(symbol, arguments) => {
                let signature = self.source.symbol(symbol).signature.clone().unwrap();
                let mut values = Vec::with_capacity(arguments.len());
                for (argument, parameter) in arguments.iter().zip(&signature.parameters) {
                    let value = self.expression(*argument);
                    let ty = self.source.symbol(*parameter).ty.clone().unwrap();
                    let refinement = self
                        .source
                        .refinements
                        .get(parameter)
                        .cloned()
                        .unwrap_or_default();
                    let label = self.source.symbol(*parameter).source_name.clone();
                    values.push(self.checked_expression(
                        *argument,
                        &ty,
                        &refinement,
                        value,
                        &label,
                    ));
                }
                let named = self.name_nested_call_lambdas(&arguments, &mut values);
                let Some(recursive) = self.source.recursive_calls.get(&id).cloned() else {
                    if let Some(inlined) = self.inline_state_args(symbol, &arguments, &values, id) {
                        return Some(inlined);
                    }
                    let call = self.ordinary_function_call(symbol, values.clone());
                    let call = self.bind_call_lambdas(named, call);
                    if self.source.expression(id).effect.base == source::Level::Temporal {
                        return Some(call);
                    }
                    return Some(self.strict_call(
                        &signature.parameters,
                        &arguments,
                        &values,
                        call,
                        |model, parameter| Self::function_reads(model, symbol, parameter),
                    ));
                };
                let mut bindings = Vec::new();
                for (value, parameter) in values.iter_mut().zip(&signature.parameters) {
                    let ty = self.source.symbol(*parameter).ty.clone().unwrap();
                    if !matches!(ty, ValueType::Function(..))
                        && (!self.apalache
                            || self.unrolled_copies(*value, &ty, &signature.parameters))
                    {
                        let name = self.fresh(ty);
                        bindings.push((name, *value));
                        *value = self.name(name);
                    }
                }
                let function = if self.apalache
                    && let Some((current, level)) = self.recursive_context
                    && current == symbol
                {
                    let target = match level {
                        1 => self.unroll_exhausted_operator(symbol),
                        _ => self.recursive_versions[&symbol][level - 1],
                    };
                    self.name(target)
                } else {
                    let target = self
                        .recursive_operator_context
                        .as_ref()
                        .filter(|(owner, _, _)| *owner == symbol)
                        .map_or(symbol, |(_, helper, _)| *helper);
                    self.name(target)
                };
                let call_values = self
                    .recursive_operator_context
                    .as_ref()
                    .filter(|(owner, _, _)| *owner == symbol)
                    .map_or_else(
                        || values.clone(),
                        |(_, _, positions)| {
                            positions.iter().map(|position| values[*position]).collect()
                        },
                    );
                let call = self.node(tla::Kind::Call(function, call_values));
                let contract = self.source.function_contracts[&symbol].clone();
                let substitutions = signature
                    .parameters
                    .iter()
                    .copied()
                    .zip(values.iter().copied())
                    .collect::<std::collections::BTreeMap<_, _>>();
                let checked = |lowering: &mut Self, condition, message: &str| {
                    let message = lowering.message(message);
                    lowering.assertion(condition, message)
                };
                let source_name = self.source.symbol(symbol).source_name.clone();
                let mut checks = Vec::new();
                if let Some(requires) = contract.requires {
                    let condition = self.substituted_expression(requires, &substitutions);
                    checks.push(checked(
                        self,
                        condition,
                        &format!("recursive call to '{source_name}' violates requires"),
                    ));
                }
                if let Some(decreases) = contract.decreases {
                    let caller = self.expression(decreases);
                    let mut callee = self.substituted_expression(decreases, &substitutions);
                    if !self.apalache {
                        let name = self.fresh(ValueType::Int);
                        bindings.push((name, callee));
                        callee = self.name(name);
                    }
                    let zero = self.zero();
                    let nonnegative = self.greater_equal(callee, zero);
                    checks.push(checked(
                        self,
                        nonnegative,
                        &format!(
                            "recursive call to '{source_name}' has a negative decreases measure"
                        ),
                    ));
                    let smaller = self.less(callee, caller);
                    checks.push(checked(
                        self,
                        smaller,
                        &format!("recursive call to '{source_name}' does not decrease"),
                    ));
                } else if !self.apalache
                    || matches!(recursive.kind, Some(source::StructuralKind::Natural))
                {
                    let parameter_symbol = recursive.parameter.unwrap();
                    let position = signature
                        .parameters
                        .iter()
                        .position(|parameter| *parameter == parameter_symbol)
                        .expect("recursive parameter belongs to the function");
                    let argument = values[position];
                    let parameter = self.name(parameter_symbol);
                    let smaller = match recursive.kind.unwrap() {
                        source::StructuralKind::List => {
                            let len = self.node(tla::Kind::Builtin(tla::Builtin::Len));
                            let argument = self.node(tla::Kind::Call(len, vec![argument]));
                            let len = self.node(tla::Kind::Builtin(tla::Builtin::Len));
                            let parameter = self.node(tla::Kind::Call(len, vec![parameter]));
                            self.less(argument, parameter)
                        }
                        source::StructuralKind::Set => {
                            let cardinality =
                                self.node(tla::Kind::Builtin(tla::Builtin::Cardinality));
                            let argument = self.node(tla::Kind::Call(cardinality, vec![argument]));
                            let cardinality =
                                self.node(tla::Kind::Builtin(tla::Builtin::Cardinality));
                            let parameter =
                                self.node(tla::Kind::Call(cardinality, vec![parameter]));
                            self.less(argument, parameter)
                        }
                        source::StructuralKind::Natural => {
                            let zero = self.zero();
                            let nonnegative = self.greater_equal(argument, zero);
                            let decreasing = self.less(argument, parameter);
                            self.node(tla::Kind::And(vec![nonnegative, decreasing]))
                        }
                    };
                    let parameter_name = self.source.symbol(parameter_symbol).source_name.clone();
                    checks.push(checked(
                        self,
                        smaller,
                        &format!(
                            "recursive call to '{source_name}' does not structurally shrink parameter '{parameter_name}'"
                        ),
                    ));
                }
                let value = if checks.is_empty() {
                    call
                } else {
                    let condition = self.node(tla::Kind::And(checks));
                    let fallback = if signature.result.complete() {
                        self.default_value(&signature.result)
                    } else {
                        call
                    };
                    self.node(tla::Kind::If {
                        condition,
                        yes: call,
                        no: fallback,
                    })
                };
                let value = self.strict_call(
                    &signature.parameters,
                    &arguments,
                    &values,
                    value,
                    |model, parameter| Self::function_reads(model, symbol, parameter),
                );
                let value = if bindings.is_empty() {
                    value
                } else {
                    self.node(tla::Kind::Let { bindings, value })
                };
                self.bind_call_lambdas(named, value)
            }
            _ => return None,
        };
        Some(result)
    }
}

impl Lowering<'_> {
    fn lambda_body(
        &mut self,
        lambda: CoreExprId,
        parameters: &[SymbolId],
        body: CoreExprId,
    ) -> TlaId {
        let mut value = self.expression(body);
        let ValueType::Function(_, result) = self.source.expression(lambda).ty.clone() else {
            unreachable!("a lambda has a function type")
        };
        if let Some(refinement) = self.source.lambda_results.get(&lambda).cloned() {
            let origin = self.source.expression(body).origin.clone();
            value = self.checked_value(&result, &refinement, value, "lambda return value", &origin);
        }
        let saved = self.origin.clone();
        self.origin = self.source.expression(lambda).origin.clone();
        let mut checks = Vec::new();
        for parameter in parameters {
            let Some(refinement) = self.source.refinements.get(parameter).cloned() else {
                continue;
            };
            let ty = self.source.symbol(*parameter).ty.clone().unwrap();
            if !self.has_ranges(&ty, &refinement, &mut Default::default()) {
                continue;
            }
            let read = self.name(*parameter);
            let predicate = self.checked_range(&ty, &refinement, read);
            let label = &self.source.symbol(*parameter).source_name;
            let message = self.message(&format!("{label} is outside its declared range"));
            checks.push(self.assertion(predicate, message));
        }
        self.origin = saved;
        if checks.is_empty() {
            return value;
        }
        let condition = match checks.as_slice() {
            [one] => *one,
            _ => self.node(tla::Kind::And(checks)),
        };
        let fallback = if result.complete() {
            self.default_value(&result)
        } else {
            value
        };
        self.if_then_else(condition, value, fallback)
    }
}
