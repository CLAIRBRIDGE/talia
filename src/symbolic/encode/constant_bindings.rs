use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn with_constant_bindings<T>(
        &self,
        locals: &mut HashMap<SymbolId, Constant>,
        bindings: Vec<(SymbolId, Constant)>,
        evaluate: impl FnOnce(&mut HashMap<SymbolId, Constant>) -> Result<T, String>,
    ) -> Result<T, String> {
        let saved = bindings
            .into_iter()
            .map(|(symbol, value)| (symbol, locals.insert(symbol, value)))
            .collect::<Vec<_>>();
        let result = evaluate(locals);
        for (symbol, value) in saved.into_iter().rev() {
            if let Some(value) = value {
                locals.insert(symbol, value);
            } else {
                locals.remove(&symbol);
            }
        }
        result
    }

    pub(super) fn constant_int(
        &self,
        id: ExprId,
        environment: &[Option<Term>],
    ) -> Result<i64, String> {
        let value = self.constant(id, &mut environment_locals(environment))?;
        self.integer_bound(id, value)
    }

    pub(super) fn bound(
        &mut self,
        id: ExprId,
        environment: &[Option<Term>],
        active: &str,
    ) -> Result<Option<i64>, String> {
        match self.constant(id, &mut environment_locals(environment)) {
            Ok(value) => self.integer_bound(id, value).map(Some),
            Err(error) if self.whole_run => Err(error),
            Err(error) => self.constant_error_site(error, active).map(|()| None),
        }
    }

    pub(super) fn constant_error_site(
        &mut self,
        error: String,
        active: &str,
    ) -> Result<(), String> {
        let Some((span, message)) = model_error(&error) else {
            return Err(error);
        };
        self.errors.push(ErrorSite {
            condition: active.into(),
            span,
            message,
        });
        Ok(())
    }

    fn integer_bound(&self, id: ExprId, value: Constant) -> Result<i64, String> {
        let Constant::Int(value) = value else {
            return Err(located(
                &self.model.expression(id).origin,
                "finite range bound is not a constant integer",
            ));
        };
        value.parse::<i64>().map_err(|_| {
            located(
                &self.model.expression(id).origin,
                "finite range bound does not fit the prototype enumeration limit",
            )
        })
    }

    pub(super) fn apply_constant_function(
        &self,
        function: ExprId,
        arguments: Vec<Constant>,
        locals: &mut HashMap<SymbolId, Constant>,
    ) -> Result<Constant, String> {
        let (parameters, body) = match &self.model.expression(function).kind {
            ExprKind::Operator(symbol) => {
                let Some(DefinitionKind::Function { parameters, body }) =
                    self.definitions[symbol.0]
                else {
                    return Err("constant fold callback has no definition".into());
                };
                (parameters.as_slice(), *body)
            }
            ExprKind::Lambda { parameters, body } => (parameters.as_slice(), *body),
            _ => return Err("constant fold callback is not a function".into()),
        };
        let operator = match self.model.expression(function).kind {
            ExprKind::Operator(symbol) => Some(symbol),
            _ => None,
        };
        let origin = &self.model.expression(function).origin;
        let lambda_result = self.model.lambda_results.get(&function);
        if operator.is_some()
            || matches!(
                self.model.expression(function).kind,
                ExprKind::Lambda { .. }
            )
        {
            for (parameter, value) in parameters.iter().zip(&arguments) {
                if let Some(refinement) = self.model.refinements.get(parameter)
                    && !self.constant_in_range(refinement, value, locals)?
                {
                    let name = &self.model.symbol(*parameter).source_name;
                    return Err(located(
                        origin,
                        &format!("{name} is outside its declared range"),
                    ));
                }
            }
        }
        let bindings = parameters.iter().copied().zip(arguments).collect();
        self.with_constant_bindings(locals, bindings, |locals| {
            if let Some(symbol) = operator
                && let Some(contract) = self.model.function_contracts.get(&symbol)
                && let Some(requires) = contract.requires
                && self.constant(requires, locals)? == Constant::Bool(false)
            {
                return Err(located(
                    origin,
                    &format!(
                        "call to '{}' violates requires",
                        self.model
                            .names
                            .written(&self.model.symbol(symbol).source_name)
                    ),
                ));
            }
            let result = self.constant(body, locals)?;
            if let Some(refinement) = lambda_result
                && !self.constant_in_range(refinement, &result, locals)?
            {
                return Err(located(
                    &self.model.expression(body).origin,
                    "lambda return value is outside its declared range",
                ));
            }
            if let Some(symbol) = operator
                && let Some(refinement) = self.model.result_refinements.get(&symbol)
                && !self.constant_in_range(refinement, &result, locals)?
            {
                let name = &self.model.symbol(symbol).source_name;
                return Err(located(
                    &self.model.expression(body).origin,
                    &format!("{name} return value is outside its declared range"),
                ));
            }
            Ok(result)
        })
    }

    pub(super) fn constant_pattern_bindings(
        &self,
        pattern: &Pattern,
        value: &Constant,
    ) -> Option<Vec<(SymbolId, Constant)>> {
        match (pattern, value) {
            (Pattern::Bool(expected), Constant::Bool(actual)) if expected == actual => Some(vec![]),
            (
                Pattern::Enum {
                    owner: expected_owner,
                    variant: expected_variant,
                },
                Constant::Enum(actual_owner, actual_variant),
            ) if expected_owner == actual_owner && expected_variant == actual_variant => {
                Some(vec![])
            }
            (
                Pattern::Record {
                    owner: expected_owner,
                    constructor: expected_constructor,
                    bindings,
                    ..
                },
                Constant::Record(actual_owner, actual_constructor, fields),
            ) if expected_owner == actual_owner && expected_constructor == actual_constructor => {
                bindings
                    .iter()
                    .map(|(field, symbol)| {
                        fields.iter().find_map(|(name, value)| {
                            (name == field).then(|| (*symbol, value.clone()))
                        })
                    })
                    .collect()
            }
            (Pattern::Tuple { bindings }, Constant::Tuple(_)) => bindings
                .iter()
                .map(|(path, symbol)| {
                    let mut value = value;
                    for position in path {
                        let Constant::Tuple(values) = value else {
                            return None;
                        };
                        value = values.get(*position)?;
                    }
                    Some((*symbol, value.clone()))
                })
                .collect(),
            (Pattern::Otherwise, _) => Some(vec![]),
            _ => None,
        }
    }

    pub(super) fn constant_set_map(
        &self,
        binders: &[(SymbolId, ExprId)],
        index: usize,
        value: ExprId,
        predicate: Option<ExprId>,
        locals: &mut HashMap<SymbolId, Constant>,
        output: &mut Vec<Constant>,
    ) -> Result<(), String> {
        let Some((binder, domain)) = binders.get(index) else {
            if let Some(predicate) = predicate {
                let Constant::Bool(include) = self.constant(predicate, locals)? else {
                    return Err(located(
                        &self.model.expression(predicate).origin,
                        "constant set image predicate is not Boolean",
                    ));
                };
                if !include {
                    return Ok(());
                }
            }
            output.push(self.constant(value, locals)?);
            return Ok(());
        };
        let Constant::Set(_, values) = self.constant(*domain, locals)? else {
            return Err(located(
                &self.model.expression(*domain).origin,
                "not supported on --engine symbolic yet: set image binder domain is not a constant finite set",
            ));
        };
        self.with_constant_bindings(
            locals,
            values
                .first()
                .cloned()
                .map(|item| (*binder, item))
                .into_iter()
                .collect(),
            |locals| {
                for item in values {
                    locals.insert(*binder, item);
                    self.constant_set_map(binders, index + 1, value, predicate, locals, output)?;
                }
                Ok(())
            },
        )
    }
}

fn environment_locals(environment: &[Option<Term>]) -> HashMap<SymbolId, Constant> {
    let mut locals = HashMap::new();
    for (index, value) in environment.iter().enumerate() {
        if let Some(value) = value
            && let Ok(integer) = smt_decimal(&value.text)
        {
            locals.insert(SymbolId(index), Constant::Int(integer));
        }
    }
    locals
}

impl<'a> Encoder<'a> {
    pub(super) fn constant_in_range(
        &self,
        refinement: &core::Refinement,
        value: &Constant,
        locals: &mut HashMap<SymbolId, Constant>,
    ) -> Result<bool, String> {
        use self::core::Refinement as R;
        Ok(match (refinement, value) {
            (R::None, _) => true,
            (R::Range { low, high, .. }, Constant::Int(value)) => {
                let (Constant::Int(low), Constant::Int(high)) =
                    (self.constant(*low, locals)?, self.constant(*high, locals)?)
                else {
                    return Ok(false);
                };
                constants::decimal_order(&low, value).is_le()
                    && constants::decimal_order(value, &high).is_le()
            }
            (R::Set(item), Constant::Set(_, values))
            | (R::List(item), Constant::List(_, values)) => {
                for value in values {
                    if !self.constant_in_range(item, value, locals)? {
                        return Ok(false);
                    }
                }
                true
            }
            (R::Map(key, item), Constant::Map(_, _, entries)) => {
                for (entry_key, entry) in entries {
                    if !self.constant_in_range(key, entry_key, locals)?
                        || !self.constant_in_range(item, entry, locals)?
                    {
                        return Ok(false);
                    }
                }
                true
            }
            (R::Tuple(items), Constant::Tuple(values)) => {
                for (item, value) in items.iter().zip(values) {
                    if !self.constant_in_range(item, value, locals)? {
                        return Ok(false);
                    }
                }
                true
            }
            _ => false,
        })
    }
}
