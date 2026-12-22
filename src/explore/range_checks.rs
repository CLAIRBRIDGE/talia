use super::core;
use super::*;

impl<'a> Explorer<'a> {
    pub fn false_assumption(&self, scenario: &str) -> Option<RuntimeError> {
        let mut environment = match self.scenario_environment(scenario) {
            Ok(environment) => environment,
            Err(error) => return Some(error),
        };
        self.check_assumptions(&mut environment).err()
    }

    pub(super) fn check_assumptions(
        &self,
        environment: &mut Environment<'a>,
    ) -> Result<(), RuntimeError> {
        for definition in &self.model.definitions {
            let DefinitionKind::Assume(expression) = definition.kind else {
                continue;
            };
            let value = self.eval(expression, None, environment)?;
            if value != Value::Bool(true) {
                let name = &self.model.symbol(definition.symbol).source_name;
                let mut values = Vec::new();
                let levels = self.checked.names.instance_assumption_indices(name);
                self.failing_indices(expression, levels, &mut values, environment)?;
                let note = self
                    .checked
                    .names
                    .instance_assumption_note(name, &values)
                    .unwrap_or_default();
                return Err(RuntimeError {
                    stop: None,
                    message: format!("assumption is false{note}"),
                    source: self.model.expression(expression).origin.clone(),
                });
            }
        }
        for parameter in &self.model.parameters {
            let ty = self.model.symbol(*parameter).ty.as_ref().unwrap();
            let refinement = self
                .model
                .refinements
                .get(parameter)
                .unwrap_or(&core::Refinement::None);
            if !self.has_ranges(ty, refinement, &mut BTreeSet::new()) {
                continue;
            }
            let value = environment[parameter.0].expect("bound parameter");
            let source = self
                .first_range_origin(ty, refinement, &mut BTreeSet::new())
                .unwrap_or_else(|| self.model.symbol(*parameter).origin.clone());
            self.check_refinement(
                ty,
                refinement,
                &value,
                None,
                environment,
                &source,
                &self.model.symbol(*parameter).source_name,
            )?;
        }
        for definition in &self.model.definitions {
            let DefinitionKind::Value(body) = definition.kind else {
                continue;
            };
            let symbol = self.model.symbol(definition.symbol);
            let Some(refinement) = self.model.refinements.get(&definition.symbol) else {
                continue;
            };
            if symbol.kind != SymbolKind::Constant {
                continue;
            }
            let ty = symbol.ty.as_ref().unwrap();
            let value = self.eval(body, None, environment)?;
            let source = self
                .first_range_origin(ty, refinement, &mut BTreeSet::new())
                .unwrap_or_else(|| symbol.origin.clone());
            self.check_refinement(
                ty,
                refinement,
                &value,
                None,
                environment,
                &source,
                &symbol.source_name,
            )?;
        }
        Ok(())
    }
}

impl<'a> Explorer<'a> {
    fn failing_indices(
        &self,
        expression: ExprId,
        levels: usize,
        values: &mut Vec<String>,
        environment: &mut Environment<'a>,
    ) -> Result<(), RuntimeError> {
        let ExprKind::Quant {
            universal: true,
            binder,
            domain,
            value,
        } = self.model.expression(expression).kind
        else {
            return Ok(());
        };
        if levels == 0 {
            return Ok(());
        }
        let saved = environment[binder.0];
        let domain = self.eval_set(domain, None, environment)?;
        for element in domain.iter().cloned() {
            environment[binder.0] = Some(element);
            let holds = self.eval(value, None, environment);
            if !matches!(holds, Ok(Value::Bool(true))) {
                let mut shown = trace_value(self, &element);
                trace::translate_value_names(&mut shown, &self.checked.names);
                values.push(shown.human());
                let inner = self.failing_indices(value, levels - 1, values, environment);
                environment[binder.0] = saved;
                return inner;
            }
        }
        environment[binder.0] = saved;
        Ok(())
    }
}

pub(super) fn metadata_key(ty: &ValueType, refinement: &core::Refinement) -> (usize, usize) {
    (
        ty as *const ValueType as usize,
        if refinement.is_none() {
            0
        } else {
            refinement as *const core::Refinement as usize
        },
    )
}

pub(super) type RangeMemo = HashMap<(usize, usize, Vec<SymbolId>), bool>;

impl<'a> Explorer<'a> {
    pub(super) fn has_ranges(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        visiting: &mut BTreeSet<SymbolId>,
    ) -> bool {
        if matches!(refinement, core::Refinement::Range { .. }) {
            return true;
        }
        if refinement.is_none()
            && matches!(
                ty,
                ValueType::Variable(_)
                    | ValueType::Int
                    | ValueType::Bool
                    | ValueType::String
                    | ValueType::Enum(_)
                    | ValueType::Function(..)
            )
        {
            return false;
        }
        if visiting.is_empty()
            && let Some(found) = self.range_metadata.get(&metadata_key(ty, refinement))
        {
            return *found;
        }
        super::scratch::with_memo(|memo| self.has_ranges_memo(ty, refinement, visiting, memo))
    }

    fn has_ranges_memo(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        visiting: &mut BTreeSet<SymbolId>,
        memo: &mut RangeMemo,
    ) -> bool {
        if matches!(refinement, core::Refinement::Range { .. }) {
            return true;
        }
        if matches!(refinement, core::Refinement::None)
            && matches!(
                ty,
                ValueType::Variable(_)
                    | ValueType::Int
                    | ValueType::Bool
                    | ValueType::String
                    | ValueType::Enum(_)
                    | ValueType::Function(..)
            )
        {
            return false;
        }
        let (ty_id, refinement_id) = metadata_key(ty, refinement);
        let key = (ty_id, refinement_id, visiting.iter().copied().collect());
        if let Some(found) = memo.get(&key) {
            return *found;
        }
        let found = self.has_ranges_inner(ty, refinement, visiting, memo);
        memo.insert(key, found);
        found
    }

    fn has_ranges_inner(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        visiting: &mut BTreeSet<SymbolId>,
        memo: &mut RangeMemo,
    ) -> bool {
        use core::Refinement as R;
        match refinement {
            R::Range { .. } | R::Constructors(_) => true,
            R::Set(value) => {
                matches!(ty, ValueType::Set(element) if self.has_ranges_memo(element, value, visiting, memo))
            }
            R::List(value) => {
                matches!(ty, ValueType::List(element) if self.has_ranges_memo(element, value, visiting, memo))
            }
            R::Map(key, value) => matches!(ty, ValueType::Map(key_ty, value_ty)
                if self.has_ranges_memo(key_ty, key, visiting, memo)
                    || self.has_ranges_memo(value_ty, value, visiting, memo)),
            R::Tuple(values) => matches!(ty, ValueType::Tuple(types)
                if types.iter().zip(values).any(|(ty, refinement)| self.has_ranges_memo(ty, refinement, visiting, memo))),
            R::None => match ty {
                ValueType::Set(value) | ValueType::List(value) => {
                    self.has_ranges_memo(value, &R::None, visiting, memo)
                }
                ValueType::Map(key, value) => {
                    self.has_ranges_memo(key, &R::None, visiting, memo)
                        || self.has_ranges_memo(value, &R::None, visiting, memo)
                }
                ValueType::Tuple(values) => values
                    .iter()
                    .any(|value| self.has_ranges_memo(value, &R::None, visiting, memo)),
                ValueType::Record(owner) if visiting.insert(*owner) => {
                    let record = &self.model.records[owner];
                    let found = record.constructors.iter().any(|(constructor, fields)| {
                        fields
                            .iter()
                            .zip(&record.constructor_refinements[constructor])
                            .any(|((_, ty), refinement)| {
                                self.has_ranges_memo(ty, refinement, visiting, memo)
                            })
                    });
                    visiting.remove(owner);
                    found
                }
                _ => false,
            },
        }
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn first_range_origin(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        visiting: &mut BTreeSet<SymbolId>,
    ) -> Option<Span> {
        self.first_range_origin_memo(
            ty,
            refinement,
            visiting,
            &mut std::collections::BTreeMap::new(),
        )
    }

    fn first_range_origin_memo(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        visiting: &mut BTreeSet<SymbolId>,
        memo: &mut std::collections::BTreeMap<
            (usize, usize, std::collections::BTreeSet<SymbolId>),
            Option<Span>,
        >,
    ) -> Option<Span> {
        let (ty_id, refinement_id) = metadata_key(ty, refinement);
        let key = (ty_id, refinement_id, visiting.clone());
        if let Some(value) = memo.get(&key) {
            return value.clone();
        }
        let result = {
            use core::Refinement as R;
            match refinement {
                R::Range { origin, .. } => Some(origin.clone()),
                R::Constructors(_) => refinement.first_origin().cloned(),
                R::Set(value) => match ty {
                    ValueType::Set(element) => {
                        self.first_range_origin_memo(element, value, visiting, memo)
                    }
                    _ => None,
                },
                R::List(value) => match ty {
                    ValueType::List(element) => {
                        self.first_range_origin_memo(element, value, visiting, memo)
                    }
                    _ => None,
                },
                R::Map(key, value) => match ty {
                    ValueType::Map(key_ty, value_ty) => self
                        .first_range_origin_memo(key_ty, key, visiting, memo)
                        .or_else(|| self.first_range_origin_memo(value_ty, value, visiting, memo)),
                    _ => None,
                },
                R::Tuple(values) => match ty {
                    ValueType::Tuple(types) => {
                        types.iter().zip(values).find_map(|(ty, refinement)| {
                            self.first_range_origin_memo(ty, refinement, visiting, memo)
                        })
                    }
                    _ => None,
                },
                R::None => match ty {
                    ValueType::Set(value) | ValueType::List(value) => {
                        self.first_range_origin_memo(value, &R::None, visiting, memo)
                    }
                    ValueType::Map(key, value) => self
                        .first_range_origin_memo(key, &R::None, visiting, memo)
                        .or_else(|| self.first_range_origin_memo(value, &R::None, visiting, memo)),
                    ValueType::Tuple(values) => values.iter().find_map(|value| {
                        self.first_range_origin_memo(value, &R::None, visiting, memo)
                    }),
                    ValueType::Record(owner) if visiting.insert(*owner) => {
                        let record = &self.model.records[owner];
                        let found = record
                            .constructors
                            .iter()
                            .find_map(|(constructor, fields)| {
                                fields
                                    .iter()
                                    .zip(&record.constructor_refinements[constructor])
                                    .find_map(|((_, ty), refinement)| {
                                        self.first_range_origin_memo(ty, refinement, visiting, memo)
                                    })
                            });
                        visiting.remove(owner);
                        found
                    }
                    _ => None,
                },
            }
        };
        memo.insert(key, result.clone());
        result
    }
}

impl<'a> Explorer<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_record_fields(
        &self,
        owner: SymbolId,
        constructors: &BTreeMap<String, Vec<core::Refinement>>,
        value: &Value<'a>,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        source: &Span,
        label: &str,
        bounds: &mut HashMap<(ExprId, ExprId), (i64, i64)>,
        validated: &mut HashSet<(usize, usize, Value<'a>)>,
    ) -> Result<(), RuntimeError> {
        let record = &self.model.records[&owner];
        match value {
            Value::Message(actual, constructor, fields) => {
                debug_assert_eq!(owner, *actual);
                let declared = &record.constructors[constructor.as_str()];
                let refinements = &constructors[constructor.as_str()];
                for (((_, field_ty), refinement), value) in
                    declared.iter().zip(refinements).zip(fields.iter())
                {
                    self.check_refinement_inner(
                        field_ty,
                        refinement,
                        value,
                        state,
                        environment,
                        source,
                        label,
                        bounds,
                        validated,
                    )?;
                }
            }
            Value::Record(actual, fields) => {
                debug_assert_eq!(owner, *actual);
                let refinements = &constructors[record.constructor.as_str()];
                for (source_index, ((_, field_ty), refinement)) in
                    record.fields.iter().zip(refinements).enumerate()
                {
                    let index = self.stored_field(owner, source_index);
                    self.check_refinement_inner(
                        field_ty,
                        refinement,
                        &fields[index],
                        state,
                        environment,
                        source,
                        label,
                        bounds,
                        validated,
                    )?;
                }
            }
            _ => unreachable!("typed record value"),
        }
        Ok(())
    }
}
