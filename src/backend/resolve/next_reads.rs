use super::*;

impl Resolver<'_> {
    pub(super) fn resolve_next_reads(&mut self, id: ActionId) -> ast::Result<ActionId> {
        self.resolve_next_path(id, &[])
    }

    pub(super) fn resolve_next_path(
        &mut self,
        id: ActionId,
        wrappers: &[NextWrapper],
    ) -> ast::Result<ActionId> {
        let action = self.output.actions[id.0].clone();
        match action.kind {
            ActionKind::Updates(updates) => {
                let (updates, replacements) = self.resolve_update_primes(updates)?;
                let mut body = self.add_action(ActionKind::Updates(updates), &action.origin);
                for wrapper in wrappers.iter().rev() {
                    let (kind, origin) = match wrapper {
                        NextWrapper::Guard(condition, origin) => (
                            ActionKind::Guard {
                                condition: self.replace_primes(*condition, &replacements)?,
                                body,
                            },
                            origin,
                        ),
                        NextWrapper::Bound(binder, domain, origin) => (
                            ActionKind::Bound {
                                binder: *binder,
                                domain: self.replace_primes(*domain, &replacements)?,
                                body,
                            },
                            origin,
                        ),
                    };
                    body = self.add_action(kind, origin);
                }
                Ok(body)
            }
            ActionKind::Guard { condition, body } => {
                if wrappers.is_empty() && !self.expression_has_prime(condition) {
                    let body = self.resolve_next_path(body, &[])?;
                    return Ok(
                        self.add_action(ActionKind::Guard { condition, body }, &action.origin)
                    );
                }
                let mut nested = wrappers.to_vec();
                nested.push(NextWrapper::Guard(condition, action.origin));
                self.resolve_next_path(body, &nested)
            }
            ActionKind::Assert {
                assertion,
                condition,
                body,
            } => {
                let body = self.resolve_next_path(body, wrappers)?;
                Ok(self.add_action(
                    ActionKind::Assert {
                        assertion,
                        condition,
                        body,
                    },
                    &action.origin,
                ))
            }
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => {
                if wrappers.is_empty() && !self.expression_has_prime(domain) {
                    let body = self.resolve_next_path(body, &[])?;
                    return Ok(self.add_action(
                        ActionKind::Bound {
                            binder,
                            domain,
                            body,
                        },
                        &action.origin,
                    ));
                }
                let mut nested = wrappers.to_vec();
                nested.push(NextWrapper::Bound(binder, domain, action.origin));
                self.resolve_next_path(body, &nested)
            }
            ActionKind::Choice(bodies) => {
                let bodies = bodies
                    .into_iter()
                    .map(|body| self.resolve_next_path(body, wrappers))
                    .collect::<ast::Result<Vec<_>>>()?;
                Ok(self.add_action(ActionKind::Choice(bodies), &action.origin))
            }
            ActionKind::Invoke(..) => unreachable!("expanded next invokes no named action"),
        }
    }

    pub(super) fn resolve_update_primes(
        &mut self,
        mut updates: Updates,
    ) -> ast::Result<(Updates, BTreeMap<SymbolId, ExprId>)> {
        let mut raw = BTreeMap::new();
        for write in &updates.writes {
            let state = Self::write_state(write);
            let value = match write {
                Write::Keep(_) => self.name_expression(state, &updates.origin),
                Write::Set { value, .. } => *value,
                Write::Uniform { value, .. } => *value,
                Write::Entries { entries, .. } => {
                    let mut map = self.name_expression(state, &updates.origin);
                    for entry in entries {
                        map = self.insert_path(map, &entry.keys, entry.value, &entry.origin);
                    }
                    map
                }
            };
            raw.insert(state, value);
        }
        let mut replacements = BTreeMap::new();
        let states = self.output.states.clone();
        for state in states {
            self.resolve_prime_state(state, &raw, &mut replacements, &mut Vec::new())?;
        }
        for write in &mut updates.writes {
            match write {
                Write::Keep(_) => {}
                Write::Set { value, .. } | Write::Uniform { value, .. } => {
                    *value = self.replace_primes(*value, &replacements)?;
                }
                Write::Entries { entries, .. } => {
                    for entry in entries {
                        for key in &mut entry.keys {
                            *key = self.replace_primes(*key, &replacements)?;
                        }
                        entry.value = self.replace_primes(entry.value, &replacements)?;
                        if let Some(guard) = &mut entry.guard {
                            *guard = self.replace_primes(*guard, &replacements)?;
                        }
                    }
                }
            }
        }
        Ok((updates, replacements))
    }

    pub(super) fn resolve_prime_state(
        &mut self,
        state: SymbolId,
        raw: &BTreeMap<SymbolId, ExprId>,
        resolved: &mut BTreeMap<SymbolId, ExprId>,
        stack: &mut Vec<SymbolId>,
    ) -> ast::Result<ExprId> {
        if let Some(value) = resolved.get(&state) {
            return Ok(*value);
        }
        if let Some(start) = stack.iter().position(|candidate| *candidate == state) {
            let mut names = stack[start..]
                .iter()
                .map(|symbol| format!("{}'", self.output.symbol(*symbol).source_name))
                .collect::<Vec<_>>();
            names.push(format!("{}'", self.output.symbol(state).source_name));
            let origin = raw
                .get(&state)
                .map(|value| self.output.expression(*value).origin.clone())
                .unwrap_or_else(|| self.output.symbol(state).origin.clone());
            return Err(origin.error(format!(
                "primed state values form a cycle: {}",
                names.join(" -> ")
            )));
        }
        stack.push(state);
        let value = if let Some(value) = raw.get(&state) {
            let mut dependencies = BTreeSet::new();
            self.prime_dependencies(*value, &mut dependencies);
            for dependency in dependencies {
                self.resolve_prime_state(dependency, raw, resolved, stack)?;
            }
            self.replace_primes(*value, resolved)?
        } else {
            let origin = self.output.symbol(state).origin.clone();
            self.name_expression(state, &origin)
        };
        stack.pop();
        resolved.insert(state, value);
        Ok(value)
    }
}
