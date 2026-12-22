use super::*;

impl Resolver<'_> {
    pub(super) fn compose_actions(
        &mut self,
        left: ActionId,
        right: ActionId,
    ) -> ast::Result<ActionId> {
        let action = self.output.actions[left.0].clone();
        let kind = match action.kind {
            ActionKind::Updates(updates) => return self.prepend_updates(right, updates),
            ActionKind::Guard { condition, body } => ActionKind::Guard {
                condition,
                body: self.compose_actions(body, right)?,
            },
            ActionKind::Assert {
                assertion,
                condition,
                body,
            } => ActionKind::Assert {
                assertion,
                condition,
                body: self.compose_actions(body, right)?,
            },
            ActionKind::Choice(bodies) => ActionKind::Choice(
                bodies
                    .into_iter()
                    .map(|body| self.compose_actions(body, right))
                    .collect::<ast::Result<_>>()?,
            ),
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => ActionKind::Bound {
                binder,
                domain,
                body: self.compose_actions(body, right)?,
            },
            ActionKind::Invoke(..) => unreachable!("partial update tree invokes an action"),
        };
        Ok(self.add_action(kind, &action.origin))
    }

    pub(super) fn prepend_updates(&mut self, id: ActionId, left: Updates) -> ast::Result<ActionId> {
        let action = self.output.actions[id.0].clone();
        let kind = match action.kind {
            ActionKind::Updates(right) => ActionKind::Updates(self.merge_updates(left, right)?),
            ActionKind::Guard { condition, body } => ActionKind::Guard {
                condition,
                body: self.prepend_updates(body, left)?,
            },
            ActionKind::Assert {
                assertion,
                condition,
                body,
            } => ActionKind::Assert {
                assertion,
                condition,
                body: self.prepend_updates(body, left)?,
            },
            ActionKind::Choice(bodies) => ActionKind::Choice(
                bodies
                    .into_iter()
                    .map(|body| self.prepend_updates(body, left.clone()))
                    .collect::<ast::Result<_>>()?,
            ),
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => ActionKind::Bound {
                binder,
                domain,
                body: self.prepend_updates(body, left)?,
            },
            ActionKind::Invoke(..) => unreachable!("partial update tree invokes an action"),
        };
        Ok(self.add_action(kind, &action.origin))
    }

    pub(super) fn finalize_action(&mut self, id: ActionId) -> ast::Result<ActionId> {
        let action = self.output.actions[id.0].clone();
        let kind = match action.kind {
            ActionKind::Updates(mut updates) => {
                let present: BTreeSet<_> = updates.writes.iter().map(Self::write_state).collect();
                for state in &self.output.states {
                    if !present.contains(state) {
                        updates.writes.push(Write::Keep(*state));
                    }
                }
                updates
                    .writes
                    .sort_by_key(|write| Self::write_state(write).0);
                ActionKind::Updates(updates)
            }
            ActionKind::Guard { condition, body } => ActionKind::Guard {
                condition,
                body: self.finalize_action(body)?,
            },
            ActionKind::Assert {
                assertion,
                condition,
                body,
            } => ActionKind::Assert {
                assertion,
                condition,
                body: self.finalize_action(body)?,
            },
            ActionKind::Choice(bodies) => ActionKind::Choice(
                bodies
                    .into_iter()
                    .map(|body| self.finalize_action(body))
                    .collect::<ast::Result<_>>()?,
            ),
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => ActionKind::Bound {
                binder,
                domain,
                body: self.finalize_action(body)?,
            },
            ActionKind::Invoke(..) => unreachable!("partial update tree invokes an action"),
        };
        Ok(self.add_action(kind, &action.origin))
    }

    pub(super) fn merge_updates(&self, left: Updates, right: Updates) -> ast::Result<Updates> {
        let mut writes = left.writes;
        let mut positions = std::collections::HashMap::new();
        for (index, write) in writes.iter().enumerate() {
            positions.entry(Self::write_state(write)).or_insert(index);
        }
        for incoming in right.writes {
            let state = Self::write_state(&incoming);
            let Some(&index) = positions.get(&state) else {
                positions.insert(state, writes.len());
                writes.push(incoming);
                continue;
            };
            let existing = std::mem::replace(&mut writes[index], Write::Keep(state));
            match (existing, incoming) {
                (
                    Write::Entries {
                        state,
                        fixed,
                        mut entries,
                    },
                    Write::Entries {
                        entries: incoming, ..
                    },
                ) => {
                    let mut paths = path_index::PathIndex::new(&self.output);
                    for (index, entry) in entries.iter().enumerate() {
                        paths.insert(&entry.keys, index);
                    }
                    for entry in incoming {
                        if let Some(index) = paths.first_overlap(&entry.keys) {
                            let first = &entries[index];
                            return Err(entry.origin.error(format!(
                                "overlapping updates to {}; first write at {}:{}:{}",
                                self.output.symbol(state).source_name,
                                first.origin.file,
                                first.origin.line,
                                first.origin.column
                            )));
                        }
                        paths.insert(&entry.keys, entries.len());
                        entries.push(entry);
                    }
                    writes[index] = Write::Entries {
                        state,
                        fixed,
                        entries,
                    };
                }
                (first, second) => {
                    let first = Self::write_origin(&first);
                    let second = Self::write_origin(&second);
                    return Err(second.error(format!(
                        "overlapping updates to {}; first write at {}:{}:{}",
                        self.output.symbol(state).source_name,
                        first.file,
                        first.line,
                        first.column
                    )));
                }
            }
        }
        Ok(Updates {
            phase: Phase::Next,
            writes,
            origin: left.origin,
        })
    }

    pub(super) fn write_state(write: &Write) -> SymbolId {
        match write {
            Write::Keep(state) | Write::Set { state, .. } => *state,
            Write::Uniform { state, .. } | Write::Entries { state, .. } => *state,
        }
    }

    pub(super) fn write_origin(write: &Write) -> &ast::Span {
        match write {
            Write::Set { origin, .. } => origin,
            Write::Entries { entries, .. } => &entries[0].origin,
            Write::Keep(_) | Write::Uniform { .. } => unreachable!("partial next write origin"),
        }
    }

    pub(super) fn insert_path(
        &mut self,
        source: ExprId,
        keys: &[ExprId],
        value: ExprId,
        origin: &ast::Span,
    ) -> ExprId {
        let key = keys[0];
        let source_expression = self.output.expression(source).clone();
        let key_expression = self.output.expression(key).clone();
        let value = if keys.len() == 1 {
            value
        } else {
            let ValueType::Map(_, element) = &source_expression.ty else {
                unreachable!("checked nested update source")
            };
            let indexed = self.add_at(
                origin,
                ExprKind::Index(source, key),
                element.as_ref().clone(),
                source_expression
                    .effect
                    .clone()
                    .join(&key_expression.effect),
            );
            self.insert_path(indexed, &keys[1..], value, origin)
        };
        let value_expression = self.output.expression(value).clone();
        self.add_at(
            origin,
            ExprKind::Builtin(Builtin::MapInsert, vec![source, key, value]),
            source_expression.ty,
            source_expression
                .effect
                .join(&key_expression.effect)
                .join(&value_expression.effect),
        )
    }
}
