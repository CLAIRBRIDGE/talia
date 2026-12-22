use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn ordinary_function_requires(
        &mut self,
        symbol: SymbolId,
        call: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(), String> {
        if let Some(contract) = self.model.function_contracts.get(&symbol)
            && let Some(requires) = contract.requires
        {
            let condition = self.expr_scoped(requires, depth, environment, active)?;
            self.errors.push(ErrorSite {
                condition: and(&[active.into(), format!("(not {})", condition.text)]),
                span: self.model.expression(call).origin.clone(),
                message: format!(
                    "call to '{}' violates requires",
                    self.model
                        .names
                        .written(&self.model.symbol(symbol).source_name)
                ),
            });
        }
        Ok(())
    }

    pub(super) fn function_argument_ranges(
        &mut self,
        parameters: &[SymbolId],
        arguments: &[ExprId],
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(), String> {
        for (parameter, argument) in parameters.iter().zip(arguments) {
            let Some(refinement) = self.model.refinements.get(parameter) else {
                continue;
            };
            let Some(value) = environment[parameter.0].clone() else {
                continue;
            };
            let valid = self.refinement_predicate(
                &value.ty,
                refinement,
                &value.text,
                depth,
                environment,
                active,
            )?;
            if valid != "true" {
                self.errors.push(ErrorSite {
                    condition: and(&[active.into(), format!("(not {valid})")]),
                    span: self.model.expression(*argument).origin.clone(),
                    message: format!(
                        "{} is outside its declared range",
                        self.model.symbol(*parameter).source_name
                    ),
                });
            }
        }
        Ok(())
    }

    pub(super) fn function_result_range(
        &mut self,
        symbol: SymbolId,
        body: ExprId,
        result: &Term,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(), String> {
        let Some(refinement) = self.model.result_refinements.get(&symbol) else {
            return Ok(());
        };
        let label = format!("{} return value", self.model.symbol(symbol).source_name);
        self.result_range(refinement, &label, body, result, depth, environment, active)
    }

    pub(super) fn lambda_ranges(
        &mut self,
        lambda: ExprId,
        result: Option<&Term>,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(), String> {
        let ExprKind::Lambda { parameters, body } = &self.model.expression(lambda).kind else {
            return Ok(());
        };
        let Some(result) = result else {
            let sites = vec![lambda; parameters.len()];
            return self.function_argument_ranges(parameters, &sites, depth, environment, active);
        };
        let Some(refinement) = self.model.lambda_results.get(&lambda) else {
            return Ok(());
        };
        let body = *body;
        self.result_range(
            refinement,
            "lambda return value",
            body,
            result,
            depth,
            environment,
            active,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn result_range(
        &mut self,
        refinement: &core::Refinement,
        label: &str,
        body: ExprId,
        result: &Term,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(), String> {
        let valid = self.refinement_predicate(
            &result.ty,
            refinement,
            &result.text,
            depth,
            environment,
            active,
        )?;
        if valid != "true" {
            self.errors.push(ErrorSite {
                condition: and(&[active.into(), format!("(not {valid})")]),
                span: self.model.expression(body).origin.clone(),
                message: format!("{label} is outside its declared range"),
            });
        }
        Ok(())
    }

    pub(super) fn expr_functions(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Apply(function, arguments) => {
                let ExprKind::Lambda { parameters, body } = &self.model.expression(*function).kind
                else {
                    return self.unsupported(id, "unspecialized function application");
                };
                let values = arguments
                    .iter()
                    .map(|argument| self.expr(*argument, depth, environment, active))
                    .collect::<Result<Vec<_>, _>>()?;
                let saved = parameters
                    .iter()
                    .map(|parameter| environment[parameter.0].clone())
                    .collect::<Vec<_>>();
                for (parameter, value) in parameters.iter().zip(values) {
                    environment[parameter.0] = Some(value);
                }
                let result = (|| {
                    self.lambda_ranges(*function, None, depth, environment, active)?;
                    let result = self.expr(*body, depth, environment, active)?;
                    self.lambda_ranges(*function, Some(&result), depth, environment, active)?;
                    Ok::<_, String>(result)
                })();
                for (parameter, value) in parameters.iter().zip(saved) {
                    environment[parameter.0] = value;
                }
                result?
            }
            ExprKind::Operator(_) | ExprKind::Lambda { .. } => {
                return self.unsupported(id, "unspecialized function value");
            }
            ExprKind::Call(symbol, arguments) => {
                if let Some(DefinitionKind::Function { parameters, .. }) =
                    self.definitions[symbol.0]
                    && parameters.len() != arguments.len()
                {
                    return Err(located(
                        &expression.origin,
                        &format!(
                            "not supported on the symbolic engine (Z3) yet: this recursive call of '{}' passes a function argument that is not the function parameter it received",
                            self.model.symbol(*symbol).source_name
                        ),
                    ));
                }
                let values = arguments
                    .iter()
                    .map(|argument| self.expr(*argument, depth, environment, active))
                    .collect::<Result<Vec<_>, _>>()?;
                if let Some(DefinitionKind::Action { parameters, body }) =
                    self.definitions[symbol.0]
                {
                    let saved = parameters
                        .iter()
                        .map(|parameter| environment[parameter.0].clone())
                        .collect::<Vec<_>>();
                    let saved_sources = parameters
                        .iter()
                        .map(|parameter| self.domain_sources[parameter.0])
                        .collect::<Vec<_>>();
                    for ((parameter, value), argument) in
                        parameters.iter().zip(&values).zip(arguments)
                    {
                        environment[parameter.0] = Some(value.clone());
                        self.domain_sources[parameter.0] = Some(*argument);
                    }
                    let paths = self.action_paths(
                        *body,
                        depth,
                        environment,
                        active,
                        Leaf {
                            symbol: *symbol,
                            arguments: values,
                        },
                    );
                    for (parameter, value) in parameters.iter().zip(saved) {
                        environment[parameter.0] = value;
                    }
                    for (parameter, source) in parameters.iter().zip(saved_sources) {
                        self.domain_sources[parameter.0] = source;
                    }
                    let clauses = paths?
                        .into_iter()
                        .filter(|path| path.assertion.is_none())
                        .map(|path| {
                            let mut terms = vec![path.condition];
                            terms.extend(path.writes.into_iter().zip(&self.model.states).map(
                                |(write, state)| {
                                    format!("(= {} {})", write.text, state_name(*state, depth + 1))
                                },
                            ));
                            and(&terms)
                        })
                        .collect::<Vec<_>>();
                    return Ok(Term {
                        text: or(&clauses),
                        ty: ValueType::Bool,
                    });
                }
                let DefinitionKind::Function { parameters, body } = self.definitions[symbol.0]
                    .ok_or_else(|| located(&expression.origin, "function has no definition"))?
                else {
                    return self.unsupported(id, "non-function call");
                };
                let recursive = self
                    .model
                    .function_contracts
                    .get(symbol)
                    .is_some_and(|contract| contract.recursive);
                let caller = self.recursive_caller(id, depth, environment, active)?;
                let mut exhausted = false;
                if recursive {
                    let used = self.recursion_depths[symbol.0].unwrap_or(0);
                    if used > self.recursion_bounds[symbol] {
                        exhausted = true;
                    } else {
                        self.recursion_depths[symbol.0] = Some(used + 1);
                    }
                }
                let saved = parameters
                    .iter()
                    .map(|parameter| environment[parameter.0].clone())
                    .collect::<Vec<_>>();
                let saved_sources = parameters
                    .iter()
                    .map(|parameter| self.domain_sources[parameter.0])
                    .collect::<Vec<_>>();
                let mut bindings = Vec::new();
                for ((parameter, value), argument) in parameters.iter().zip(values).zip(arguments) {
                    let value = if !is_atom(&value.text) {
                        let name = format!("call_arg_{}", self.next_fresh);
                        self.next_fresh += 1;
                        bindings.push(format!("({name} {})", value.text));
                        Term {
                            text: name,
                            ty: value.ty,
                        }
                    } else {
                        value
                    };
                    environment[parameter.0] = Some(value);
                    self.domain_sources[parameter.0] = Some(*argument);
                }
                let error_start = self.errors.len();
                let observation_start = self.observations.len();
                let assertion_start = self.pending_assertions.len();
                let site = self.model.value_calls.get(&id).copied();
                let sites =
                    site.map_or_else(|| arguments.clone(), |site| vec![site; arguments.len()]);
                let caller_unroll = self.unroll;
                if recursive {
                    self.unroll = Some(self.next_unroll);
                    self.next_unroll += 1;
                }
                let result = (|| {
                    self.function_argument_ranges(parameters, &sites, depth, environment, active)?;
                    if self.model.recursive_calls.contains_key(&id) {
                        self.recursive_call_checks(
                            *symbol,
                            id,
                            caller,
                            depth,
                            environment,
                            active,
                        )?;
                    } else {
                        let site = site.unwrap_or(id);
                        self.ordinary_function_requires(*symbol, site, depth, environment, active)?;
                    }
                    if exhausted {
                        self.errors.push(ErrorSite {
                            condition: active.into(),
                            span: expression.origin.clone(),
                            message: format!(
                                "recursive unroll bound was exhausted for '{}'",
                                self.model.symbol(*symbol).source_name
                            ),
                        });
                        return Ok(Term {
                            text: self.cached_default(&ty)?,
                            ty: ty.clone(),
                        });
                    }
                    let result = if bindings.is_empty() {
                        self.expr(*body, depth, environment, active)
                    } else {
                        self.expr_scoped(*body, depth, environment, active)
                    }?;
                    self.function_result_range(
                        *symbol,
                        *body,
                        &result,
                        depth,
                        environment,
                        active,
                    )?;
                    Ok::<_, String>(result)
                })();
                self.unroll = caller_unroll;
                for (parameter, value) in parameters.iter().zip(saved) {
                    environment[parameter.0] = value;
                }
                for (parameter, source) in parameters.iter().zip(saved_sources) {
                    self.domain_sources[parameter.0] = source;
                }
                if recursive && !exhausted {
                    let used = self.recursion_depths[symbol.0].unwrap();
                    self.recursion_depths[symbol.0] = Some(used - 1);
                }
                let mut result = result?;
                if !bindings.is_empty() {
                    let bindings = bindings.join(" ");
                    let scoped = |text: &str| format!("(let ({bindings}) {text})");
                    for error in &mut self.errors[error_start..] {
                        error.condition = scoped(&error.condition);
                    }
                    for observation in &mut self.observations[observation_start..] {
                        observation.condition = scoped(&observation.condition);
                        observation.term = scoped(&observation.term);
                    }
                    for assertion in &mut self.pending_assertions[assertion_start..] {
                        *assertion = scoped(assertion);
                    }
                    result.text = scoped(&result.text);
                }
                result
            }
            ExprKind::Builtin(
                builtin @ (Builtin::FoldSet
                | Builtin::FoldFunctionOn
                | Builtin::FoldFunction
                | Builtin::SumBy
                | Builtin::FoldList),
                arguments,
            ) => self.fold_builtin(id, *builtin, arguments, depth, environment, active)?,
            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }
}
