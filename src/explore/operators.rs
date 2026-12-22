use super::*;

impl<'a> Explorer<'a> {
    pub(super) fn check_requires(
        &self,
        symbol: SymbolId,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        cache: &mut EvalCache<'a>,
        source: &Span,
    ) -> Result<(), RuntimeError> {
        if let Some(requires) = self
            .model
            .function_contracts
            .get(&symbol)
            .and_then(|c| c.requires)
            && self.eval_cached(requires, state, environment, cache)? == Value::Bool(false)
        {
            return Err(self.requires_error(symbol, source));
        }
        Ok(())
    }

    pub(super) fn requires_error(&self, symbol: SymbolId, source: &Span) -> RuntimeError {
        let name = self
            .checked
            .names
            .written(&self.model.symbol(symbol).source_name);
        RuntimeError {
            stop: None,
            message: format!("call to '{name}' violates requires"),
            source: source.clone(),
        }
    }

    pub(super) fn apply_function_value(
        &self,
        function: &Value<'a>,
        values: impl Into<Arguments<'a>>,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        cache: &mut EvalCache<'a>,
        source: &Span,
    ) -> Result<Value<'a>, RuntimeError> {
        let values = values.into();
        let source = match function {
            Value::Function(FunctionValue::Named(_, site)) => &self.model.expression(*site).origin,
            _ => source,
        };
        if let Value::Function(FunctionValue::Named(symbol, _)) = function
            && let Some(function) = &self.library_functions[symbol.0]
        {
            return function.run(self, &values, cache, source);
        }
        let error = |message: &str| RuntimeError {
            stop: None,
            message: message.into(),
            source: source.clone(),
        };
        let mut captured: (&[SymbolId], &[Value<'a>]) = (&[], &[]);
        let (parameters, body, result_symbol, ranged) = match function {
            Value::Function(FunctionValue::Named(symbol, _)) => {
                let DefinitionKind::Function { parameters, body } =
                    self.definitions[symbol.0].expect("named function value")
                else {
                    unreachable!()
                };
                (parameters.as_slice(), *body, Some(*symbol), (false, false))
            }
            Value::Function(FunctionValue::Lambda(captures, lambda)) => {
                let (parameters, compiled, body) = self.compiled.lambda(self.model, *lambda);
                captured = (&compiled.names, captures.as_slice());
                let ranged = (compiled.ranged_parameters, compiled.ranged_result);
                (parameters, body, None, ranged)
            }
            _ => return Err(error("application target is not a function")),
        };
        if result_symbol.is_some() || ranged.0 {
            let source = match function {
                Value::Function(FunctionValue::Lambda(_, lambda)) => {
                    &self.model.expression(*lambda).origin
                }
                _ => source,
            };
            for (parameter, value) in parameters.iter().zip(&values) {
                if result_symbol.is_none() && !self.model.refinements.contains_key(parameter) {
                    continue;
                }
                let ty = self.model.symbol(*parameter).ty.as_ref().unwrap();
                let refinement = self
                    .model
                    .refinements
                    .get(parameter)
                    .cloned()
                    .unwrap_or_default();
                self.check_refinement(
                    ty,
                    &refinement,
                    value,
                    state,
                    environment,
                    source,
                    &self.model.symbol(*parameter).source_name,
                )?;
            }
        }
        let mark = environment.mark();
        for (name, value) in captured.0.iter().zip(captured.1) {
            environment.bind(name.0, Some(*value));
        }
        for (parameter, value) in parameters.iter().zip(values) {
            environment.bind(parameter.0, Some(value));
        }
        let result = crate::stack::maybe_grow(|| {
            if let Some(symbol) = result_symbol {
                self.check_requires(symbol, state, environment, cache, source)?;
            }
            self.eval_cached(body, state, environment, cache)
        });
        environment.truncate(mark);
        let result = result?;
        if let Value::Function(FunctionValue::Lambda(_, lambda)) = function
            && ranged.1
        {
            let origin = &self.model.expression(body).origin;
            self.check_lambda_result(*lambda, &result, state, environment, origin)?;
        }
        if let Some(symbol) = result_symbol
            && let Some(refinement) = self.model.result_refinements.get(&symbol)
        {
            let ty = &self.model.symbol(symbol).signature.as_ref().unwrap().result;
            self.check_refinement(
                ty,
                refinement,
                &result,
                state,
                environment,
                &self.model.expression(body).origin,
                &format!("{} return value", self.model.symbol(symbol).source_name),
            )?;
        }
        Ok(result)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn check_lambda_result(
        &self,
        lambda: ExprId,
        result: &Value<'a>,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        origin: &Span,
    ) -> Result<(), RuntimeError> {
        let Some(refinement) = self.model.lambda_results.get(&lambda) else {
            return Ok(());
        };
        let ValueType::Function(_, ty) = &self.model.expression(lambda).ty else {
            unreachable!("a lambda has a function type")
        };
        self.check_refinement(
            ty,
            refinement,
            result,
            state,
            environment,
            origin,
            "lambda return value",
        )
    }
}
