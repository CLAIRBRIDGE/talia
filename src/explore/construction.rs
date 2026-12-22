use super::*;

impl<'a> Explorer<'a> {
    pub fn new(model: &'a core::Model, checked: &'a Checked, arena: &'a ValueArena) -> Self {
        Self::with_counters(model, checked, arena, crate::observe::engine_counters_on())
    }

    pub(super) fn unobserved(
        model: &'a core::Model,
        checked: &'a Checked,
        arena: &'a ValueArena,
    ) -> Self {
        Self::with_counters(model, checked, arena, false)
    }

    fn with_counters(
        model: &'a core::Model,
        checked: &'a Checked,
        arena: &'a ValueArena,
        counters: bool,
    ) -> Self {
        let mut definitions = vec![None; model.symbols.len()];
        for definition in &model.definitions {
            definitions[definition.symbol.0] = Some(&definition.kind);
        }
        let mut state_indices = vec![None; model.symbols.len()];
        for (index, symbol) in model.states.iter().enumerate() {
            state_indices[symbol.0] = Some(index);
        }
        let mut record_orders = vec![None; model.symbols.len()];
        for (owner, record) in &model.records {
            let mut order: Vec<_> = (0..record.fields.len()).collect();
            order.sort_by(|left, right| record.fields[*left].0.cmp(&record.fields[*right].0));
            record_orders[owner.0] = Some(order);
        }
        let mut record_positions = vec![None; model.symbols.len()];
        let mut constructor_positions: HashMap<(SymbolId, String), HashMap<String, usize>> =
            HashMap::default();
        for (owner, record) in &model.records {
            let order = record_orders[owner.0].as_ref().unwrap();
            let mut inverse = vec![0; order.len()];
            for (stored, source) in order.iter().copied().enumerate() {
                inverse[source] = stored;
            }
            for (constructor, fields) in &record.constructors {
                constructor_positions.insert(
                    (*owner, constructor.clone()),
                    fields
                        .iter()
                        .enumerate()
                        .map(|(index, (name, _))| (name.clone(), index))
                        .collect(),
                );
            }
            if !record.is_message() {
                constructor_positions.insert(
                    (*owner, record.constructor.clone()),
                    record
                        .fields
                        .iter()
                        .enumerate()
                        .map(|(source, (name, _))| (name.clone(), inverse[source]))
                        .collect(),
                );
            }
            record_positions[owner.0] = Some(inverse);
        }
        let mut generated_symbols = HashMap::default();
        for (index, symbol) in model.symbols.iter().enumerate() {
            generated_symbols
                .entry(symbol.source_name.as_str())
                .or_insert(SymbolId(index));
        }
        let record_field_indices = model
            .expressions
            .iter()
            .map(|expression| {
                let (owner, names): (SymbolId, Vec<&str>) = match &expression.kind {
                    ExprKind::Field(record, field) => {
                        let ValueType::Record(owner) = model.expression(*record).ty else {
                            unreachable!("typed record field access")
                        };
                        (owner, vec![field])
                    }
                    ExprKind::RecordUpdate { fields, .. } => {
                        let ValueType::Record(owner) = expression.ty else {
                            unreachable!("typed record update")
                        };
                        (
                            owner,
                            fields.iter().map(|(name, _)| name.as_str()).collect(),
                        )
                    }
                    _ => return None,
                };
                Some(
                    names
                        .into_iter()
                        .map(|name| {
                            record_orders[owner.0]
                                .as_ref()
                                .unwrap()
                                .iter()
                                .position(|source| model.records[&owner].fields[*source].0 == name)
                                .expect("checked record field")
                        })
                        .collect(),
                )
            })
            .collect();
        let reads_order = model.expressions.iter().any(|expression| {
            matches!(
                expression.kind,
                ExprKind::Builtin(
                    Builtin::SetPick
                        | Builtin::FoldSet
                        | Builtin::FoldFunction
                        | Builtin::FoldFunctionOn
                        | Builtin::MapInverse,
                    _
                )
            )
        });
        let ranks = if reads_order {
            order::pick_ranks(checked, model)
        } else {
            order::PickRanks::default()
        };
        let record_name_orders = constructor_positions
            .iter()
            .map(|(key, positions)| {
                let mut names: Vec<_> = positions.keys().cloned().collect();
                if model.records[&key.0].is_message() {
                    names.push("tag".into());
                }
                names.sort_by_key(|name| order::Name::new(name, &ranks.fields));
                (key.clone(), names)
            })
            .collect();
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        let diag_time_encode = counters;
        let mut explorer = Self {
            stop: None,
            arena,
            library_functions: library_functions::functions(model),
            value_collection: false,
            next_value_collection: std::sync::atomic::AtomicUsize::new(
                if cfg!(test) || value_gc::collect_every_level() {
                    0
                } else {
                    8 << 20
                },
            ),
            retained_value_roots: Mutex::new(HashSet::default()),
            diag_check_stats: counters,
            action_cache: actions::action_cache::Caches::new(model, counters),
            #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
            diag_time_encode,
            #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
            diag_encode_ns: diag_time_encode.then(|| Arc::new(AtomicU64::new(0))),
            state_validation: eval_cache::WorkerCaches::default(),
            range_metadata: HashMap::default(),
            symbol_ranges: vec![false; model.symbols.len()],
            share_state_ranges: model
                .symbols
                .iter()
                .map(|symbol| {
                    symbol.kind == SymbolKind::State
                        && symbol
                            .ty
                            .as_ref()
                            .is_some_and(refinements::shareable_state_type)
                })
                .collect(),
            action_relations: eval_cache::WorkerCaches::default(),
            compiled: compiled_eval::Program::default(),
            no_memo: false,
            no_check_skip: false,
            no_singleton_union: false,
            no_action_buffers: false,
            action_buffers: eval_cache::WorkerCaches::default(),
            update_buffers: eval_cache::WorkerCaches::default(),
            instance_lists: eval_cache::WorkerCaches::default(),
            type_memos: eval_cache::WorkerCaches::default(),
            invariant_memo: eval_cache::WorkerCaches::default(),
            no_decode_arrays: false,
            no_case_slots: false,
            no_operand_fusion: false,
            no_invariant_memo: false,
            cache_bounds: cache_bounds::CacheBounds::default(),
            no_guard_lease: false,
            no_classification_cache: false,
            no_tuple_membership: false,
            no_tableau_merge: false,
            no_tableau_memo: false,
            no_liveness_search: false,
            no_dynamic_expansion: false,
            no_read_owned: false,
            model,
            checked,
            specs: definitions
                .iter()
                .enumerate()
                .filter_map(|(index, kind)| {
                    matches!(kind, Some(DefinitionKind::Spec { .. }))
                        .then_some((model.symbols[index].source_name.as_str(), SymbolId(index)))
                })
                .collect(),
            step: model
                .symbols
                .iter()
                .position(|s| s.source_name == "step")
                .map(SymbolId),
            definitions,
            state_indices,
            record_orders,
            record_positions,
            constructor_positions,
            generated_symbols,
            record_name_orders,
            record_field_indices,
            symbol_names: model
                .symbols
                .iter()
                .map(|s| s.source_name.as_str())
                .collect(),
            symbol_spans: model
                .symbols
                .iter()
                .map(|s| Arc::new(s.origin.clone()))
                .collect(),
            action_spans: model
                .actions
                .iter()
                .map(|action| {
                    Arc::new(match &action.kind {
                        ActionKind::Updates(updates) => updates.origin.clone(),
                        _ => action.origin.clone(),
                    })
                })
                .collect(),
            classifications: successor::Classifications::default(),
            constants: constants::Constants::default(),
            literal_values: literal_values::collect(model, arena),
            cached_strings: if arena.constructor_cache_enabled {
                let constructors = model
                    .records
                    .values()
                    .flat_map(|record| record.constructors.keys().map(String::as_str));
                let literals = model
                    .expressions
                    .iter()
                    .filter_map(|expression| match &expression.kind {
                        ExprKind::Literal(Literal::String(value)) => Some(value.as_str()),
                        _ => None,
                    });
                let mut strings = HashMap::default();
                for name in constructors.chain(literals) {
                    strings.entry(name).or_insert_with(|| arena.string(name));
                }
                strings
            } else {
                HashMap::default()
            },
            scenario_bindings: scenario_bindings::Bindings::collect(model, checked),
            integer_range: IntegerRangeTracker::default(),
            ranks,
        };
        for (id, symbol) in model.symbols.iter().enumerate() {
            if let Some(ty) = &symbol.ty {
                let refinement = model
                    .refinements
                    .get(&SymbolId(id))
                    .unwrap_or(&core::Refinement::None);
                let found = explorer.has_ranges(ty, refinement, &mut BTreeSet::new());
                explorer
                    .range_metadata
                    .insert(range_checks::metadata_key(ty, refinement), found);
            }
            if let Some(signature) = &symbol.signature {
                let refinement = model
                    .result_refinements
                    .get(&SymbolId(id))
                    .unwrap_or(&core::Refinement::None);
                let found =
                    explorer.has_ranges(&signature.result, refinement, &mut BTreeSet::new());
                explorer.range_metadata.insert(
                    range_checks::metadata_key(&signature.result, refinement),
                    found,
                );
            }
        }
        for definition in &model.definitions {
            if let DefinitionKind::Action { parameters, .. } = &definition.kind {
                explorer.symbol_ranges[definition.symbol.0] =
                    parameters.iter().any(|parameter| {
                        let refinement = model
                            .refinements
                            .get(parameter)
                            .unwrap_or(&core::Refinement::None);
                        model.symbol(*parameter).ty.as_ref().is_none_or(|ty| {
                            explorer.has_ranges(ty, refinement, &mut BTreeSet::new())
                        })
                    });
            }
        }
        for state in &model.states {
            let refinement = model
                .refinements
                .get(state)
                .unwrap_or(&core::Refinement::None);
            explorer.symbol_ranges[state.0] = model
                .symbol(*state)
                .ty
                .as_ref()
                .is_none_or(|ty| explorer.has_ranges(ty, refinement, &mut BTreeSet::new()));
        }
        explorer.compiled = compiled_eval::compile(&explorer);
        explorer
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn integer(&self, value: i64, source: &Span) -> Value<'a> {
        self.integer_range.record(value, source);
        Value::Int(value)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn parse_integer(
        &self,
        value: &str,
        source: &Span,
    ) -> Result<Value<'a>, RuntimeError> {
        value
            .parse::<i64>()
            .map(|value| self.integer(value, source))
            .map_err(|_| RuntimeError {
                stop: None,
                message: NATIVE_INTEGER_LIMIT.into(),
                source: source.clone(),
            })
    }
}

impl<'a> Explorer<'a> {
    pub fn initial_states(&self, scenario: &str) -> Result<Vec<State<'a>>, RuntimeError> {
        self.poll_stop()?;
        let mut environment = self.scenario_environment(scenario)?;
        self.check_assumptions(&mut environment)?;
        let init = self
            .definition_by_kind(|kind| matches!(kind, DefinitionKind::Init(_)))
            .expect("checked model has init");
        let DefinitionKind::Init(body) = self.definitions[init.0].unwrap() else {
            unreachable!()
        };
        let states = self.initial_action(*body, &mut environment);
        eval_cache::release_thread_caches();
        states
    }
}

impl<'a> Explorer<'a> {
    pub fn successors(
        &self,
        scenario: &str,
        state: &State<'a>,
    ) -> Result<Vec<Transition<'a>>, RuntimeError> {
        self.successors_inner(scenario, state, None)
    }

    pub fn steps(
        &self,
        scenario: &str,
        state: &State<'a>,
    ) -> Result<Vec<Transition<'a>>, RuntimeError> {
        let mut transitions = self.successors(scenario, state)?;
        transitions.retain(Transition::is_step);
        Ok(transitions)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn counted_successors(
        &self,
        scenario: &str,
        state: &State<'a>,
        site_counts: &mut SiteCounts,
    ) -> Result<Vec<Transition<'a>>, RuntimeError> {
        self.successors_inner(scenario, state, Some(site_counts))
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn successors_inner(
        &self,
        scenario: &str,
        state: &State<'a>,
        site_counts: Option<&mut SiteCounts>,
    ) -> Result<Vec<Transition<'a>>, RuntimeError> {
        let mut transitions = Vec::new();
        self.successors_into(scenario, state, site_counts, &mut transitions)?;
        Ok(transitions)
    }

    pub(super) fn successors_into(
        &self,
        scenario: &str,
        state: &State<'a>,
        site_counts: Option<&mut SiteCounts>,
        transitions: &mut Vec<Transition<'a>>,
    ) -> Result<(), RuntimeError> {
        transitions.clear();
        self.poll_stop()?;
        let mut environment = self.scenario_environment(scenario)?;
        let step = self.step.expect("checked model has step");
        let DefinitionKind::Action { body, .. } = self.definitions[step.0].unwrap() else {
            unreachable!()
        };
        self.action_into(
            *body,
            state,
            &mut environment,
            Some(Leaf {
                symbol: step,
                site_symbol: step,
                arguments: vec![],
                bindings: vec![],
                instances: vec![],
            }),
            None,
            site_counts,
            transitions,
        )
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn intern_string(&self, value: &str) -> ArenaString<'a> {
        self.cached_strings
            .get(value)
            .copied()
            .unwrap_or_else(|| self.arena.string(value))
    }
}
