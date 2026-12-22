use super::*;

impl Lowering<'_> {
    pub(super) fn checked_choice_domain(&mut self, domain: CoreExprId) -> TlaId {
        let set = self.expression(domain);
        if self.apalache || !self.source.constant_domain(domain) {
            return set;
        }
        let saved = self.origin.clone();
        self.origin = self.source.expression(domain).origin.clone();
        let empty = self.node(tla::Kind::Set(vec![]));
        let condition = self.not_equal(set, empty);
        let message = self.message("choose has no candidates (empty choice)");
        let failure = self.falsehood();
        let failure = self.assertion(failure, message);
        let value = self.node(tla::Kind::If {
            condition,
            yes: set,
            no: failure,
        });
        self.origin = saved;
        value
    }

    pub(super) fn action(&mut self, id: CoreActionId) -> TlaId {
        if let Some(value) = self.actions[id.0] {
            return value;
        }
        let action = self.source.actions[id.0].clone();
        let saved = self.origin.clone();
        self.origin = action.origin;
        use generated::Action as G;
        use source::ActionKind as A;
        let result = match action.kind {
            A::Updates(updates) => self.writes(id, &updates),
            A::Guard { condition, body }
                if !self.apalache && self.source.update_call(condition).is_some() =>
            {
                self.update_call(condition, body)
            }
            A::Assert {
                assertion,
                condition,
                body,
            } => {
                let original = self.action(body);
                let selector = self.name(self.assert_selector.expect("assert selector"));
                let selected_value = self.node(tla::Kind::Literal(tla::Literal::Int(
                    (assertion + 1).to_string(),
                )));
                let selected = self.equal(selector, selected_value);
                let condition = self.expression(condition);
                let failed = self.not(condition);
                let mut clauses = vec![selected, failed];
                for state in self.source.states.iter().copied() {
                    let before = self.name(state);
                    let after = self.prime(state);
                    clauses.push(self.equal(after, before));
                }
                for (index, flag) in self.assert_flags.clone().into_iter().enumerate() {
                    let after = self.prime(flag);
                    let value = if index == assertion {
                        self.node(tla::Kind::Literal(tla::Literal::Bool(true)))
                    } else {
                        self.name(flag)
                    };
                    clauses.push(self.equal(after, value));
                }
                let failure = self.node(tla::Kind::And(clauses));
                self.node(tla::Kind::Or(vec![original, failure]))
            }
            kind => {
                let pattern = match kind {
                    A::Guard { condition, body } => G::Guard { condition, body },
                    A::Choice(bodies) => {
                        let id = BodiesId(self.bodies.len());
                        self.bodies.push(bodies);
                        G::Choice { bodies: id }
                    }
                    A::Bound {
                        binder,
                        domain,
                        body,
                    } => G::Bound {
                        binder,
                        domain,
                        body,
                    },
                    A::Invoke(symbol, args) => {
                        let signature = self.source.symbol(symbol).signature.clone().unwrap();
                        let mut values = Vec::with_capacity(args.len());
                        let mut checks = Vec::new();
                        for (argument, parameter) in args.iter().zip(&signature.parameters) {
                            let value = self.expression(*argument);
                            let ty = self.source.symbol(*parameter).ty.clone().unwrap();
                            let refinement = self
                                .source
                                .refinements
                                .get(parameter)
                                .cloned()
                                .unwrap_or_default();
                            let label = self.source.symbol(*parameter).source_name.clone();
                            if self.apalache {
                                checks.extend(self.argument_check(
                                    *argument,
                                    &ty,
                                    &refinement,
                                    value,
                                    &label,
                                ));
                                values.push(value);
                                continue;
                            }
                            values.push(self.checked_expression(
                                *argument,
                                &ty,
                                &refinement,
                                value,
                                &label,
                            ));
                        }
                        let function = self.name(symbol);
                        let call = self.node(tla::Kind::Call(function, values.clone()));
                        let call = self.strict_call(
                            &signature.parameters,
                            &args,
                            &values,
                            call,
                            |model, parameter| {
                                Self::action_definition_reads(model, symbol, parameter)
                            },
                        );
                        let call = if checks.is_empty() {
                            call
                        } else {
                            checks.push(call);
                            self.node(tla::Kind::And(checks))
                        };
                        self.actions[id.0] = Some(call);
                        self.origin = saved;
                        return call;
                    }
                    _ => unreachable!(),
                };
                generated::constructor_lower_action(self, &pattern)
            }
        };
        self.actions[id.0] = Some(result);
        self.origin = saved;
        result
    }

    fn writes(&mut self, action: CoreActionId, updates: &source::Updates) -> TlaId {
        let phase = match updates.phase {
            source::Phase::Initial => generated::Phase::Initial,
            source::Phase::Next => generated::Phase::Next,
        };
        let mut clauses = vec![];
        for write in &updates.writes {
            let slot = match write {
                source::Write::Keep(state) => generated::Slot::Keep { state: *state },
                source::Write::Set { state, value, .. } => generated::Slot::Set {
                    phase,
                    state: *state,
                    value: *value,
                },
                source::Write::Uniform {
                    state,
                    binder,
                    domain,
                    value,
                } => generated::Slot::Uniform {
                    state: *state,
                    binder: *binder,
                    domain: *domain,
                    value: *value,
                },
                source::Write::Entries {
                    state,
                    fixed,
                    entries,
                } => {
                    let id = EntriesId(self.entries.len());
                    self.entries.push(entries.clone());
                    generated::Slot::Entries {
                        phase,
                        state: *state,
                        fixed: *fixed,
                        entries: id,
                    }
                }
            };
            let assignment = generated::constructor_lower_slot(self, &slot);
            if self.guarded_updates.covers(action)
                && let source::Write::Entries {
                    fixed: true,
                    entries,
                    ..
                } = write
                && let [entry] = entries.as_slice()
                && entry.guard.is_none()
                && entry.keys.len() == 1
            {
                self.remember_guarded_update(entry.keys[0], assignment);
            }
            clauses.push(assignment);
            let state = match write {
                source::Write::Keep(_) => continue,
                source::Write::Set { state, .. }
                | source::Write::Uniform { state, .. }
                | source::Write::Entries { state, .. } => *state,
            };
            if let source::Write::Set { origin, value, .. } = write
                && let Some((_, domain)) = self
                    .source
                    .fixed_domains
                    .iter()
                    .find(|(fixed, _)| *fixed == state)
                    .copied()
            {
                let saved = self.origin.clone();
                self.origin = origin.clone();
                let written = match updates.phase {
                    _ if self.apalache => self.expression(*value),
                    source::Phase::Initial => self.name(state),
                    source::Phase::Next => self.prime(state),
                };
                let actual = self.domain(written);
                let expected = self.expression(domain);
                let equal = self.equal(actual, expected);
                let name = &self.source.symbol(state).source_name;
                let message =
                    self.message(&format!("{name} does not have its declared fixed key set"));
                let check = self.assertion(equal, message);
                clauses.push(check);
                self.apalache_write_check(check);
                self.origin = saved;
            }
            let ty = self.source.symbol(state).ty.clone().unwrap();
            let refinement = self
                .source
                .refinements
                .get(&state)
                .cloned()
                .unwrap_or_default();
            if self.has_ranges(&ty, &refinement, &mut std::collections::BTreeSet::new()) {
                let proved = matches!(updates.phase, source::Phase::Next)
                    && self.proved_write(write, &ty, &refinement);
                let restore = proved && self.removed("range-write", tla::FactClass::State);
                if proved {
                    self.module.text_moved = true;
                    if !restore {
                        continue;
                    }
                }
                let saved = self.origin.clone();
                self.origin = self
                    .source
                    .ranges
                    .iter()
                    .find(|range| range.symbol == state)
                    .map(|range| range.origin.clone())
                    .unwrap_or_else(|| match write {
                        source::Write::Set { value, .. } => {
                            self.source.expression(*value).origin.clone()
                        }
                        source::Write::Uniform { value, .. } => {
                            self.source.expression(*value).origin.clone()
                        }
                        source::Write::Entries { entries, .. } => {
                            self.source.expression(entries[0].value).origin.clone()
                        }
                        source::Write::Keep(_) => unreachable!(),
                    });
                let written = match updates.phase {
                    source::Phase::Initial => self.name(state),
                    source::Phase::Next => self.prime(state),
                };
                let primed = self.apalache && self.holds_variant(&ty, &mut Default::default());
                let within = match (write, &updates.phase) {
                    _ if self.apalache && !primed => {
                        self.apalache_written_range(write, &ty, &refinement)
                    }
                    (source::Write::Entries { entries, .. }, source::Phase::Next)
                        if self.range_proofs_on() && !restore =>
                    {
                        self.record("range-entries", tla::FactClass::State, None);
                        self.written_entries_in_range(&ty, &refinement, written, entries)
                    }
                    _ => self.checked_range(&ty, &refinement, written),
                };
                let message = self.message(&format!(
                    "{} is outside its declared range",
                    self.source.symbol(state).source_name
                ));
                let message = self.fact_text(restore, "range-write", message);
                if primed {
                    self.primed_write_check(message);
                }
                let check = self.assertion(within, message);
                clauses.push(check);
                self.apalache_write_check(check);
                self.origin = saved;
            }
        }
        for (index, flag) in self.assert_flags.clone().into_iter().enumerate() {
            let value = match updates.phase {
                source::Phase::Initial => self.node(tla::Kind::Literal(tla::Literal::Bool(false))),
                source::Phase::Next => self.mapped_flag_value(index, flag),
            };
            let written = match updates.phase {
                source::Phase::Initial => self.name(flag),
                source::Phase::Next => self.prime(flag),
            };
            clauses.push(self.equal(written, value));
        }
        if let (Some(flag), source::Phase::Initial) = (self.stop_flag, &updates.phase) {
            let written = self.name(flag);
            let value = self.node(tla::Kind::Literal(tla::Literal::Bool(false)));
            clauses.push(self.equal(written, value));
        }
        self.node(tla::Kind::And(clauses))
    }
}
