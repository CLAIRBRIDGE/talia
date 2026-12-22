use super::*;

impl<'a> Explorer<'a> {
    pub(super) fn definition_by_kind(
        &self,
        predicate: impl Fn(&DefinitionKind) -> bool,
    ) -> Option<SymbolId> {
        self.definitions
            .iter()
            .enumerate()
            .find_map(|(index, kind)| kind.filter(|kind| predicate(kind)).map(|_| SymbolId(index)))
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn spec_clauses(&self, spec: &str) -> (&[SymbolId], &[ExprId], Option<SymbolId>) {
        let symbol = self.specs[spec];
        let Some(DefinitionKind::Spec {
            constraints,
            action_constraints,
            view,
            ..
        }) = self.definitions[symbol.0]
        else {
            unreachable!("planned spec definition")
        };
        (constraints, action_constraints, *view)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn named_value(
        &self,
        symbol: SymbolId,
        state: &State<'a>,
        environment: &mut Environment<'a>,
    ) -> Result<Value<'a>, RuntimeError> {
        let Some(DefinitionKind::Value(expression)) = self.definitions[symbol.0] else {
            unreachable!("checked named spec value")
        };
        self.eval(*expression, Some(state), environment)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn failed_constraints(
        &self,
        spec: &str,
        state: &State<'a>,
        environment: &mut Environment<'a>,
    ) -> Result<Vec<String>, RuntimeError> {
        let (constraints, _, _) = self.spec_clauses(spec);
        let mut failed = Vec::new();
        for constraint in constraints {
            let Value::Bool(value) = self.named_value(*constraint, state, environment)? else {
                unreachable!("checked Boolean constraint")
            };
            if !value {
                failed.push(self.model.symbol(*constraint).source_name.clone());
            }
        }
        Ok(failed)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn view_key(
        &self,
        spec: &str,
        state: &State<'a>,
        environment: &mut Environment<'a>,
    ) -> Result<Option<EncodedState>, RuntimeError> {
        let (_, _, view) = self.spec_clauses(spec);
        view.map(|view| {
            self.named_value(view, state, environment)
                .map(|value| EncodedState::encode(&State(vec![value])))
        })
        .transpose()
    }
}

impl<'a> Explorer<'a> {
    pub fn same_view(
        &self,
        spec: &str,
        scenario: &str,
        left: &State<'a>,
        right: &State<'a>,
    ) -> Result<bool, RuntimeError> {
        let mut environment = self.scenario_environment(scenario)?;
        let left = self.view_key(spec, left, &mut environment)?;
        let right = self.view_key(spec, right, &mut environment)?;
        Ok(left.is_some() && left == right)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn action_constraint_allows(
        &self,
        spec: &str,
        before: &State<'a>,
        after: &State<'a>,
        environment: &mut Environment<'a>,
    ) -> Result<bool, RuntimeError> {
        let (_, constraints, _) = self.spec_clauses(spec);
        for constraint in constraints {
            if !self.eval_step_bool(*constraint, before, after, environment)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn scenario_environment(
        &self,
        scenario: &str,
    ) -> Result<Environment<'a>, RuntimeError> {
        self.poll_work()?;
        crate::count!(environment_creations);
        let mut environment = Environment::new(self.model.symbols.len());
        if let Some(bindings) = self.scenario_bindings.get(scenario) {
            bindings.populate(self, &mut environment)?;
        }
        Ok(environment)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn scenario_value(&self, expression: &ast::Expr) -> Result<Value<'a>, RuntimeError> {
        self.poll_work()?;
        let error = |message: &str| RuntimeError {
            stop: None,
            message: message.into(),
            source: expression.span.clone(),
        };
        match &expression.kind {
            AstExprKind::Int(value) => self.parse_integer(value, &expression.span),
            AstExprKind::Bool(value) => Ok(Value::Bool(*value)),
            AstExprKind::String(value) => Ok(Value::String(self.intern_string(value))),
            AstExprKind::Tuple(values) => Ok(Value::Tuple(
                self.arena.values(
                    values
                        .iter()
                        .map(|value| self.scenario_value(value))
                        .collect::<Result<_, _>>()?,
                ),
            )),
            AstExprKind::Name(name) => {
                let owner =
                    self.checked.constructors.get(name).ok_or_else(|| {
                        error("scenario value is not a recognized enum constructor")
                    })?;
                let owner = self
                    .model
                    .symbols
                    .iter()
                    .position(|symbol| symbol.source_name == *owner)
                    .map(SymbolId)
                    .unwrap();
                if self.model.records.contains_key(&owner) {
                    Ok(Value::Message(
                        owner,
                        self.intern_string(name),
                        self.arena.values(vec![]),
                    ))
                } else {
                    Ok(Value::Enum(owner, self.enum_index(owner, name)))
                }
            }
            AstExprKind::Unary(operator, value) if operator == "-" => {
                if let AstExprKind::Int(literal) = &value.kind {
                    let value = literal
                        .parse::<i128>()
                        .ok()
                        .and_then(|value| i64::try_from(-value).ok())
                        .ok_or_else(|| error(NATIVE_INTEGER_LIMIT))?;
                    return Ok(self.integer(value, &expression.span));
                }
                let Value::Int(value) = self.scenario_value(value)? else {
                    return Err(error("expected integer scenario value"));
                };
                let value = value
                    .checked_neg()
                    .ok_or_else(|| error(NATIVE_INTEGER_LIMIT))?;
                Ok(self.integer(value, &expression.span))
            }
            AstExprKind::Call(callee, values) => {
                let name = crate::check::call_name(callee)
                    .ok_or_else(|| error("unsupported scenario value"))?;
                match name.as_str() {
                    "set.empty" => Ok(Value::Set(ValueSet::empty(self.arena))),
                    "set.of" => Ok(Value::Set(
                        values
                            .iter()
                            .map(|value| self.scenario_value(value))
                            .collect::<Result<Vec<_>, _>>()
                            .map(|v| ValueSet::new(self.arena, v))?,
                    )),
                    "list.empty" | "list.of" => Ok(Value::List(
                        self.arena.values(
                            values
                                .iter()
                                .map(|value| self.scenario_value(value))
                                .collect::<Result<Vec<_>, _>>()?,
                        ),
                    )),
                    _ => Err(error("unsupported scenario value")),
                }
            }
            AstExprKind::Record {
                constructor,
                copy: None,
                fields,
            } => {
                let owner_name = &self.checked.constructors[constructor];
                let owner = self
                    .model
                    .symbols
                    .iter()
                    .position(|symbol| symbol.source_name == *owner_name)
                    .map(SymbolId)
                    .unwrap();
                let record = &self.model.records[&owner];
                let declared = record.constructor_fields(constructor).unwrap();
                let fields = declared
                    .iter()
                    .map(|(name, _)| {
                        let (_, value, _) = fields
                            .iter()
                            .find(|(field, _, _)| field == name)
                            .expect("checked scenario record field");
                        self.scenario_value(value)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                if record.is_message() {
                    Ok(Value::Message(
                        owner,
                        self.intern_string(constructor),
                        self.arena.values(fields),
                    ))
                } else {
                    let fields = self.record_orders[owner.0]
                        .as_ref()
                        .unwrap()
                        .iter()
                        .map(|source| fields[*source])
                        .collect();
                    Ok(Value::Record(owner, self.arena.values(fields)))
                }
            }
            AstExprKind::MapLiteral {
                spread: None,
                entries,
            } => {
                let entries = entries
                    .iter()
                    .map(|(key, value)| {
                        Ok((self.scenario_value(key)?, self.scenario_value(value)?))
                    })
                    .collect::<Result<BTreeMap<_, _>, RuntimeError>>()?;
                Ok(Value::Map(ValueMap::new(self.arena, entries)))
            }
            _ => Err(error("unsupported scenario value")),
        }
    }
}
