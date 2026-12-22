use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn decode_trace(
        &self,
        solver: &mut SmtSolver,
        depth: usize,
        induction: bool,
    ) -> Result<trace::Trace, String> {
        Ok(self.decode_trace_states(solver, depth, induction)?.0)
    }

    pub(super) fn decode_trace_states(
        &self,
        solver: &mut SmtSolver,
        depth: usize,
        induction: bool,
    ) -> Result<(trace::Trace, Vec<BTreeMap<String, trace::Value>>), String> {
        let mut terms = Vec::new();
        for index in 0..=depth {
            for state in &self.model.states {
                terms.push(state_name(*state, index));
            }
        }
        for index in 0..depth {
            terms.push(action_name(index));
        }
        let values: HashMap<_, _> = solver.get_values(&terms)?.into_iter().collect();
        let fixed_keys = self
            .model
            .states
            .iter()
            .map(|symbol| {
                self.fixed_domains[symbol.0]
                    .as_ref()
                    .map(|keys| {
                        keys.iter()
                            .map(|key| constant_term(key, self.model))
                            .collect::<Result<Vec<_>, _>>()
                    })
                    .transpose()
            })
            .collect::<Result<Vec<_>, String>>()?;
        let mut states = Vec::new();
        for index in 0..=depth {
            let mut state = BTreeMap::new();
            for (symbol, fixed_keys) in self.model.states.iter().zip(&fixed_keys) {
                let definition = self.model.symbol(*symbol);
                let ty = definition.ty.as_ref().unwrap();
                let term = state_name(*symbol, index);
                let value = self.decode_solver_term(
                    solver,
                    &format!("{} in state {index}", definition.source_name),
                    &term,
                    values.get(&term).map(String::as_str),
                    ty,
                    fixed_keys.as_deref(),
                )?;
                state.insert(definition.source_name.clone(), value);
            }
            states.push(state);
        }
        let mut steps = Vec::new();
        for index in 0..=depth {
            let initial = index == 0;
            let action = if initial {
                if induction {
                    trace::Action {
                        name: "induction pre-state".into(),
                        arguments: vec![],
                        source: None,
                    }
                } else {
                    let init = self
                        .model
                        .symbols
                        .iter()
                        .find(|symbol| symbol.kind == SymbolKind::Init)
                        .expect("init symbol");
                    trace::Action {
                        name: init.source_name.clone(),
                        arguments: vec![],
                        source: Some(init.origin.clone()),
                    }
                }
            } else {
                let selector = values
                    .get(&action_name(index - 1))
                    .ok_or("Z3 model omitted action selector")?;
                let selector = parse_integer(selector)?;
                if selector == 0 {
                    trace::Action {
                        name: "stutter".into(),
                        arguments: vec![],
                        source: None,
                    }
                } else {
                    let meta = self
                        .actions
                        .get(&selector)
                        .ok_or("Z3 model returned an unknown action selector")?;
                    let argument_terms = meta
                        .parameters
                        .iter()
                        .map(|(_, term)| term.text.clone())
                        .collect::<Vec<_>>();
                    let arguments: HashMap<_, _> =
                        solver.get_values(&argument_terms)?.into_iter().collect();
                    trace::Action {
                        name: meta.name.clone(),
                        arguments: meta
                            .parameters
                            .iter()
                            .map(|(name, term)| {
                                Ok(trace::Argument {
                                    name: name.clone(),
                                    value: self.decode_solver_term(
                                        solver,
                                        &format!("argument {name} of step {index}"),
                                        &term.text,
                                        arguments.get(&term.text).map(String::as_str),
                                        &term.ty,
                                        None,
                                    )?,
                                })
                            })
                            .collect::<Result<Vec<_>, String>>()?,
                        source: Some(meta.source.clone()),
                    }
                }
            };
            let previous = index.checked_sub(1).map(|previous| &states[previous]);
            let changes = trace_changes(previous, &states[index]);
            steps.push(trace::Step {
                index,
                initial,
                action,
                branch: None,
                changes,
                mapped: None,
                fits: None,
            });
        }
        let mut trace = trace::Trace {
            steps,
            end: None,
            stored: Default::default(),
        };
        crate::explore::annotate_reconstructed_trace(
            self.model,
            self.checked,
            &self.scenario_name,
            &mut trace,
            &states,
        );
        Ok((trace, states))
    }

    fn decode_solver_term(
        &self,
        solver: &mut SmtSolver,
        place: &str,
        term: &str,
        value: Option<&str>,
        ty: &ValueType,
        fixed_keys: Option<&[String]>,
    ) -> Result<trace::Value, String> {
        let mut evaluate = |terms: &[String]| {
            Ok(solver
                .get_values(terms)?
                .into_iter()
                .map(|(_, value)| value)
                .collect())
        };
        decode_trace_value(
            &mut evaluate as &mut Evaluate<'_>,
            place,
            term,
            value,
            ty,
            fixed_keys,
            self.model,
            self.list_bound,
        )
    }
}

pub(super) fn trace_changes(
    before: Option<&BTreeMap<String, trace::Value>>,
    after: &BTreeMap<String, trace::Value>,
) -> Vec<trace::Change> {
    after
        .iter()
        .filter_map(|(name, value)| {
            let old = before.and_then(|before| before.get(name));
            (old != Some(value)).then(|| trace::Change {
                path: name.clone(),
                before: old.cloned(),
                after: value.clone(),
                via: None,
            })
        })
        .collect()
}
