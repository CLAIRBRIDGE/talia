use super::*;
impl<'a> AtomValues<'a> {
    pub(super) fn evaluate(
        store: &FormulaStore<'_, 'a>,
        graph: &Graph<'a>,
        thread: Option<&PropertyThread<'a>>,
    ) -> Result<Self, RuntimeError> {
        let mut ids = HashMap::default();
        for formula in &store.formulas {
            if let Formula::Literal(expression, _) = formula {
                let next = ids.len();
                ids.entry(expression.clone()).or_insert(next);
            }
        }
        let indices = thread.map_or_else(
            || vec![None],
            |thread| {
                symmetry_domains(graph.symmetry.as_ref().unwrap())
                    .into_iter()
                    .find(|domain| domain.contains(&thread.initial))
                    .expect("indexed property domain is symmetric")
                    .into_iter()
                    .map(Some)
                    .collect()
            },
        );
        let prepared = prepared::prepared_values(store, graph, thread, &ids);
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        crate::observe::engine_event("liveness_atoms", || {
            serde_json::json!({
                "literals": ids.len(),
                "states": graph.states.len(),
                "from_search": prepared.is_ok(),
                "reason": prepared.as_ref().err(),
            })
        });
        if let Err(reason) = &prepared
            && reason.starts_with(prepared::FAULT)
        {
            return Err(engine_error(
                store.explorer,
                format!("liveness state literals: {reason}"),
            ));
        }
        if let Ok(values) = prepared {
            if prepared::cross_check()
                && let Ok(today) = Self::evaluate_states(store, graph, thread, &ids, &indices)
            {
                for state in 0..graph.states.len() as u32 {
                    for atom in ids.values() {
                        assert_eq!(
                            values.get(state, &None, *atom),
                            today.get(state, &None, *atom),
                            "a literal read at publication differs at state {state}"
                        );
                    }
                }
            }
            return Ok(Self {
                literals: vec![],
                ids,
                values,
            });
        }
        let values = Self::evaluate_states(store, graph, thread, &ids, &indices)?;
        Ok(Self {
            literals: vec![],
            ids,
            values,
        })
    }

    pub(super) fn bind(&mut self, store: &FormulaStore<'_, 'a>, automaton: &Automaton) -> bool {
        let mut literals = Vec::with_capacity(automaton.states.len());
        for state in &automaton.states {
            let mut row = vec![];
            for formula in &state.old {
                if let Formula::Literal(expression, positive) = store.formula(*formula) {
                    let Some(id) = self.ids.get(expression) else {
                        return false;
                    };
                    row.push((*id, *positive));
                }
            }
            literals.push(row);
        }
        self.literals = literals;
        true
    }

    pub(super) fn matches(
        &self,
        state: u32,
        index: &Option<Value<'a>>,
        automaton_state: u32,
    ) -> bool {
        self.literals[automaton_state as usize]
            .iter()
            .all(|(atom, positive)| self.values.get(state, index, *atom) == *positive)
    }

    pub(super) fn matches_values(&self, values: &[bool], automaton_state: u32) -> bool {
        self.literals[automaton_state as usize]
            .iter()
            .all(|(atom, positive)| values[*atom] == *positive)
    }
}

impl<'a> StepValues<'a> {
    pub(super) fn evaluate(
        store: &FormulaStore<'_, 'a>,
        graph: &Graph<'a>,
        thread: Option<&PropertyThread<'a>>,
        indices: &[Option<Value<'a>>],
    ) -> Result<Self, RuntimeError> {
        let mut ids = HashMap::default();
        for formula in &store.formulas {
            if let Formula::Step(expression, inner, _) = formula {
                let next = ids.len();
                ids.entry((expression.clone(), *inner)).or_insert(next);
            }
        }
        let literals = vec![];
        let values = TruthValues::new(system::edge_count(graph), indices, ids.len());
        if ids.is_empty() {
            return Ok(Self {
                literals,
                ids,
                values,
            });
        }
        let prepared = prepared::prepared_steps(store, graph, thread, &ids);
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        crate::observe::engine_event("liveness_steps", || {
            serde_json::json!({
                "step_atoms": ids.len(),
                "edges": system::edge_count(graph),
                "from_search": prepared.is_ok(),
                "reason": prepared.as_ref().err(),
            })
        });
        if let Err(reason) = &prepared
            && (reason.starts_with(prepared::FAULT) || graph.edge_rows_dropped)
        {
            if let Some(error) = prepared::step_error(store, graph, &ids) {
                return Err(error);
            }
            return Err(engine_error(
                store.explorer,
                format!("liveness step atoms: {reason}"),
            ));
        }
        if let Ok(prepared) = prepared {
            if prepared::cross_check() && !graph.edge_rows_dropped {
                let today = Self::evaluate_edges(store, graph, thread, indices, &ids, values)?;
                for edge in 0..system::edge_count(graph) as u32 {
                    for atom in ids.values() {
                        assert_eq!(
                            prepared.get(edge, &None, *atom),
                            today.get(edge, &None, *atom),
                            "a step atom read at publication differs on edge {edge}"
                        );
                    }
                }
            }
            return Ok(Self {
                literals,
                ids,
                values: prepared,
            });
        }
        let values = Self::evaluate_edges(store, graph, thread, indices, &ids, values)?;
        Ok(Self {
            literals,
            ids,
            values,
        })
    }

    fn evaluate_edges(
        store: &FormulaStore<'_, 'a>,
        graph: &Graph<'a>,
        thread: Option<&PropertyThread<'a>>,
        indices: &[Option<Value<'a>>],
        ids: &HashMap<(ExpressionRef<'a>, bool), usize>,
        mut values: TruthValues<'a>,
    ) -> Result<TruthValues<'a>, RuntimeError> {
        for source in 0..graph.states.len() {
            if timed_out(graph) {
                return Err(engine_error(
                    store.explorer,
                    "native liveness checking timed out".into(),
                ));
            }
            let before = graph_state(store.explorer, graph, source)?;
            for edge_id in &graph.out_edges(source as u32) {
                let edge = graph.edge(*edge_id);
                let after = if edge.changes_state {
                    Some(if let Some(successor) = &edge.concrete_successor {
                        successor.decode_in(store.explorer)
                    } else {
                        let target = graph_state(store.explorer, graph, edge.target as usize)?;
                        match &graph.symmetry {
                            Some(group) => SymmetryGroup::permute_state(
                                &target,
                                group.permutation(edge.permutation),
                            ),
                            None => target,
                        }
                    })
                } else {
                    None
                };
                for index in indices {
                    for ((expression, inner), atom) in ids {
                        let value = match &after {
                            None => false,
                            Some(after) => {
                                let mut expression = expression.clone();
                                if let (Some(thread), Some(index)) = (thread, index) {
                                    expression
                                        .bindings
                                        .retain(|(symbol, _)| *symbol != thread.binder);
                                    expression.bindings.push((thread.binder, *index));
                                    expression.bindings.sort_by_key(|(symbol, _)| *symbol);
                                }
                                store.eval_step(&expression, &before, after)? == *inner
                            }
                        };
                        values.set(*edge_id, index, *atom, value);
                    }
                }
            }
        }
        Ok(values)
    }

    pub(super) fn bind(&mut self, store: &FormulaStore<'_, 'a>, automaton: &Automaton) -> bool {
        let mut literals = Vec::with_capacity(automaton.states.len());
        for state in &automaton.states {
            let mut row = vec![];
            for formula in &state.old {
                if let Formula::Step(expression, inner, positive) = store.formula(*formula) {
                    let Some(id) = self.ids.get(&(expression.clone(), *inner)) else {
                        return false;
                    };
                    row.push((*id, *positive));
                }
            }
            literals.push(row);
        }
        self.literals = literals;
        true
    }

    pub(super) fn matches(
        &self,
        automaton_state: u32,
        index: &Option<Value<'a>>,
        edge: u32,
    ) -> bool {
        self.literals[automaton_state as usize]
            .iter()
            .all(|(atom, positive)| self.values.get(edge, index, *atom) == *positive)
    }
}

impl<'a> FormulaStore<'_, 'a> {
    pub(super) fn check_inlined_requires(
        &self,
        graph: &Graph<'a>,
        thread: Option<&PropertyThread<'a>>,
    ) -> Result<(), RuntimeError> {
        if self.inlined_requires.is_empty() {
            return Ok(());
        }
        let indices = thread.map_or_else(
            || vec![None],
            |thread| {
                symmetry_domains(graph.symmetry.as_ref().unwrap())
                    .into_iter()
                    .find(|domain| domain.contains(&thread.initial))
                    .expect("indexed property domain is symmetric")
                    .into_iter()
                    .map(Some)
                    .collect()
            },
        );
        for state_id in 0..graph.states.len() {
            if timed_out(graph) {
                return Err(engine_error(
                    self.explorer,
                    "native liveness checking timed out".into(),
                ));
            }
            let state = graph_state(self.explorer, graph, state_id)?;
            for index in &indices {
                for (expression, contract) in &self.inlined_requires {
                    let mut expression = expression.clone();
                    if let (Some(thread), Some(index)) = (thread, index) {
                        expression
                            .bindings
                            .retain(|(symbol, _)| *symbol != thread.binder);
                        expression.bindings.push((thread.binder, *index));
                        expression.bindings.sort_by_key(|(symbol, _)| *symbol);
                    }
                    if self.eval(&expression, Some(&state))? == Value::Bool(false) {
                        return Err(self
                            .explorer
                            .requires_error(contract.function, &contract.source));
                    }
                }
            }
        }
        Ok(())
    }
}
