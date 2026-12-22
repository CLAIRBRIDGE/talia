use super::*;
use std::sync::Arc;

impl<'a> Encoder<'a> {
    pub(super) fn new(
        model: &'a core::Model,
        checked: &'a Checked,
        scenario: &str,
        list_bounds: &crate::backend::list_bounds::Bounds,
    ) -> Result<Self, String> {
        let recursion_bounds = crate::backend::recursion::bounds(model, list_bounds).map_err(
            |(function, reason)| {
                located(
                    &model.function_contracts[&function].declaration,
                    &format!(
                        "recursive function '{}' is not supported on the symbolic engine (Z3) yet: {reason}",
                        model.symbol(function).source_name
                    ),
                )
            },
        )?;
        let mut definitions = vec![None; model.symbols.len()];
        for definition in &model.definitions {
            definitions[definition.symbol.0] = Some(&definition.kind);
        }
        let mut state_indices = vec![None; model.symbols.len()];
        for (index, symbol) in model.states.iter().enumerate() {
            state_indices[symbol.0] = Some(index);
        }
        let mut values = vec![None; model.symbols.len()];
        if let Some(declaration) = checked.declarations.iter().find(|declaration| {
            declaration.name == scenario && matches!(declaration.kind, DeclKind::Scenario { .. })
        }) {
            let DeclKind::Scenario { values: inputs, .. } = &declaration.kind else {
                unreachable!()
            };
            for (name, expression) in inputs {
                let symbol = model
                    .parameters
                    .iter()
                    .copied()
                    .find(|symbol| model.symbol(*symbol).source_name == *name)
                    .expect("checked scenario parameter");
                let ty = model.symbol(symbol).ty.as_ref().expect("parameter type");
                values[symbol.0] = Some(Self::scenario_value(
                    model,
                    checked,
                    expression,
                    ty,
                    list_bounds.capacity,
                )?);
            }
        }
        let mut encoder = Self {
            model,
            checked,
            scenario_name: scenario.into(),
            definitions: definitions.into(),
            state_indices: state_indices.into(),
            scenario: values.into(),
            fixed_domains: vec![None; model.symbols.len()].into(),
            constructed_frames: BTreeSet::new(),
            checked_state_depth: None,
            finite_nested_keys: model.states.iter().any(|state| {
                model
                    .symbol(*state)
                    .ty
                    .as_ref()
                    .is_some_and(key_slots::nested_map)
            }),
            key_slots: BTreeMap::new(),
            domain_sources: sharing_context::Slots::new(vec![None; model.symbols.len()]),
            errors: Vec::new(),
            observations: Vec::new(),
            warning: first_model_warning(model, checked, scenario),
            actions: BTreeMap::new(),
            next_action: 1,
            next_fresh: 0,
            whole_run: false,
            old_domains: false,
            quantifier_domain: false,
            expand_quantifier_nest: None,
            quantifier_body_costs: Default::default(),
            scope_work: [0; 6],
            pending: Default::default(),
            pending_assertions: Vec::new(),
            pending_definitions: Vec::new(),
            written: Default::default(),
            equality_budget: Default::default(),
            symbolic_binder_depth: 0,
            assertion_actions: BTreeMap::new(),
            recursion_bounds: recursion_bounds.into(),
            recursion_depths: sharing_context::Slots::new(vec![None; model.symbols.len()]),
            unroll: None,
            next_unroll: 0,
            environment_nodes: Default::default(),
            list_bound: list_bounds.capacity,
            list_state_bounds: list_bounds.states.clone().into(),
            spec_name: None,
            constant_cache: Default::default(),
            expression_scope: None,
            enclosing_expression_scopes: Vec::new(),
            next_shared: 0,
            prelude: Default::default(),
            pick_ranks: Default::default(),
            simple_keys: Default::default(),
            record_path: Vec::new(),
            default_cache: Default::default(),
            sort_cache: Default::default(),
            finite_cache: Default::default(),
        };
        for (state, domain) in &model.fixed_domains {
            let value = encoder.constant(*domain, &mut HashMap::new())?;
            let Constant::Set(_, values) = value else {
                return Err(located(
                    &model.expression(*domain).origin,
                    "fixed map domain is not a finite set",
                ));
            };
            Arc::make_mut(&mut encoder.fixed_domains)[state.0] = Some(values);
        }
        encoder.validate_state_types()?;
        Ok(encoder)
    }

    pub(super) fn scenario_value(
        model: &core::Model,
        checked: &Checked,
        expression: &crate::ast::Expr,
        ty: &ValueType,
        list_bound: usize,
    ) -> Result<Constant, String> {
        match &expression.kind {
            AstExprKind::Int(value) => Ok(Constant::Int(
                decimal(value).map_err(|message| located(&expression.span, &message))?,
            )),
            AstExprKind::Unary(operator, value) if operator == "-" => {
                let Constant::Int(value) =
                    Self::scenario_value(model, checked, value, ty, list_bound)?
                else {
                    return Err(located(&expression.span, "expected integer scenario value"));
                };
                Ok(Constant::Int(negate_decimal(&value)))
            }
            AstExprKind::Bool(value) => Ok(Constant::Bool(*value)),
            AstExprKind::Name(name) => {
                let owner = checked
                    .constructors
                    .get(name)
                    .ok_or_else(|| located(&expression.span, "unsupported scenario value"))?;
                let symbol = model
                    .symbols
                    .iter()
                    .position(|symbol| symbol.source_name == *owner)
                    .map(SymbolId)
                    .expect("resolved enum owner");
                if model.records.contains_key(&symbol) {
                    Ok(Constant::Record(symbol, name.clone(), Vec::new()))
                } else {
                    Ok(Constant::Enum(symbol, name.clone()))
                }
            }
            AstExprKind::Tuple(values) => {
                let ValueType::Tuple(types) = ty else {
                    return Err(located(&expression.span, "expected tuple scenario value"));
                };
                Ok(Constant::Tuple(
                    values
                        .iter()
                        .zip(types.iter())
                        .map(|(value, ty)| {
                            Self::scenario_value(model, checked, value, ty, list_bound)
                        })
                        .collect::<Result<_, _>>()?,
                ))
            }
            AstExprKind::Record {
                constructor,
                copy: None,
                fields,
            } => {
                let ValueType::Record(owner) = ty else {
                    return Err(located(&expression.span, "expected record scenario value"));
                };
                let declared = model.records[owner]
                    .constructor_fields(constructor)
                    .expect("checked scenario constructor");
                let values = declared
                    .iter()
                    .map(|(name, ty)| {
                        let (_, value, _) = fields
                            .iter()
                            .find(|(field, _, _)| field == name)
                            .expect("checked scenario field");
                        Ok((
                            name.clone(),
                            Self::scenario_value(model, checked, value, ty, list_bound)?,
                        ))
                    })
                    .collect::<Result<_, String>>()?;
                Ok(Constant::Record(*owner, constructor.clone(), values))
            }
            AstExprKind::Call(callee, values)
                if crate::check::call_name(callee).as_deref() == Some("set.of") =>
            {
                let ValueType::Set(element) = ty else {
                    return Err(located(&expression.span, "expected set scenario value"));
                };
                Ok(canonical_constant_set(
                    element.clone(),
                    values
                        .iter()
                        .map(|value| {
                            Self::scenario_value(model, checked, value, element, list_bound)
                        })
                        .collect::<Result<_, _>>()?,
                ))
            }
            AstExprKind::Call(callee, values)
                if crate::check::call_name(callee).as_deref() == Some("set.empty")
                    && values.is_empty() =>
            {
                let ValueType::Set(element) = ty else {
                    return Err(located(&expression.span, "expected set scenario value"));
                };
                Ok(Constant::Set(element.clone(), Vec::new()))
            }
            AstExprKind::Call(callee, values)
                if crate::check::call_name(callee).as_deref() == Some("list.of") =>
            {
                let ValueType::List(element) = ty else {
                    return Err(located(&expression.span, "expected list scenario value"));
                };
                if values.len() > list_bound {
                    return Err(located(
                        &expression.span,
                        &format!("list exceeds the computed symbolic capacity of {list_bound}"),
                    ));
                }
                Ok(Constant::List(
                    element.clone(),
                    values
                        .iter()
                        .map(|value| {
                            Self::scenario_value(model, checked, value, element, list_bound)
                        })
                        .collect::<Result<_, _>>()?,
                ))
            }
            AstExprKind::Call(callee, values)
                if crate::check::call_name(callee).as_deref() == Some("list.empty")
                    && values.is_empty() =>
            {
                let ValueType::List(element) = ty else {
                    return Err(located(&expression.span, "expected list scenario value"));
                };
                Ok(Constant::List(element.clone(), Vec::new()))
            }
            AstExprKind::MapLiteral {
                spread: None,
                entries,
            } => {
                let ValueType::Map(key, value) = ty else {
                    return Err(located(&expression.span, "expected map scenario value"));
                };
                Ok(canonical_constant_map(
                    key.clone(),
                    value.clone(),
                    entries
                        .iter()
                        .map(|(entry_key, entry_value)| {
                            Ok((
                                Self::scenario_value(model, checked, entry_key, key, list_bound)?,
                                Self::scenario_value(
                                    model,
                                    checked,
                                    entry_value,
                                    value,
                                    list_bound,
                                )?,
                            ))
                        })
                        .collect::<Result<_, String>>()?,
                ))
            }
            _ => Err(located(
                &expression.span,
                if matches!(ty, ValueType::String) {
                    "not supported on --engine symbolic yet: string scenario value"
                } else {
                    "not supported on --engine symbolic yet: this scenario value"
                },
            )),
        }
    }

    pub(super) fn base_environment(&self) -> Environment {
        let mut environment = vec![None; self.model.symbols.len()];
        for parameter in &self.model.parameters {
            environment[parameter.0] = Some(Term {
                text: parameter_name(*parameter),
                ty: self.model.symbol(*parameter).ty.clone().unwrap(),
            });
        }
        Environment::with_nodes(environment, self.environment_nodes.clone())
    }
}

pub(crate) struct Preparation<'a> {
    model: &'a core::Model,
    checked: &'a Checked,
    bounds: &'a crate::backend::list_bounds::Bounds,
    scenarios: BTreeMap<String, Result<Encoder<'a>, String>>,
}
impl<'a> Preparation<'a> {
    pub(crate) fn new(
        model: &'a core::Model,
        checked: &'a Checked,
        bounds: &'a crate::backend::list_bounds::Bounds,
    ) -> Self {
        Self {
            model,
            checked,
            bounds,
            scenarios: BTreeMap::new(),
        }
    }
    pub(super) fn encoder(&mut self, scenario: &str) -> Result<Encoder<'a>, String> {
        self.scenarios
            .entry(scenario.into())
            .or_insert_with(|| Encoder::new(self.model, self.checked, scenario, self.bounds))
            .clone()
    }
}
