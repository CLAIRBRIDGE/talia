use super::*;

impl Resolver<'_> {
    pub(super) fn updates(
        &mut self,
        updates: &[ast::Update],
        phase: Phase,
        env: &Scope,
        span: &ast::Span,
        complete: bool,
    ) -> ast::Result<Updates> {
        let mut grouped: BTreeMap<SymbolId, Vec<&ast::Update>> = BTreeMap::new();
        for u in updates {
            let (name, _) = update_target(&u.target);
            grouped.entry(self.globals[name]).or_default().push(u);
        }
        let mut writes = vec![];
        for state in self.output.states.clone() {
            let Some(group) = grouped.get(&state) else {
                if complete && phase == Phase::Next {
                    writes.push(Write::Keep(state));
                }
                continue;
            };
            let d = &self.checked.declarations[state.0];
            let ast::DeclKind::State { domain, .. } = &d.kind else {
                unreachable!()
            };
            if group[0].uniform {
                let domain = self.expr(domain.as_ref().unwrap(), &Scope::new())?;
                let ValueType::Map(key, _) = self.output.symbol(state).ty.clone().unwrap() else {
                    unreachable!()
                };
                let binder = self.local("_", key.as_ref().clone(), false, &group[0].span);
                let value = self.expr(&group[0].value, env)?;
                writes.push(Write::Uniform {
                    state,
                    binder,
                    domain,
                    value,
                });
            } else if matches!(group[0].target.kind, ast::ExprKind::Index(..)) {
                let mut entries = vec![];
                for u in group {
                    let (_, keys) = update_target(&u.target);
                    entries.push(Entry {
                        keys: keys
                            .into_iter()
                            .map(|key| self.expr(key, env))
                            .collect::<ast::Result<_>>()?,
                        value: self.expr(&u.value, env)?,
                        guard: u
                            .guard
                            .as_ref()
                            .map(|guard| self.expr(guard, env))
                            .transpose()?,
                        origin: u.span.clone(),
                    });
                }
                writes.push(Write::Entries {
                    state,
                    fixed: domain.is_some(),
                    entries,
                });
            } else {
                writes.push(Write::Set {
                    state,
                    value: self.expr(&group[0].value, env)?,
                    origin: group[0].span.clone(),
                });
            }
        }
        Ok(Updates {
            phase,
            writes,
            origin: span.clone(),
        })
    }

    pub(super) fn prune_actions(&mut self) {
        fn copy(
            id: ActionId,
            old: &[Action],
            new: &mut Vec<Action>,
            mapped: &mut BTreeMap<usize, ActionId>,
        ) -> ActionId {
            if let Some(id) = mapped.get(&id.0) {
                return *id;
            }
            let action = old[id.0].clone();
            let kind = match action.kind {
                ActionKind::Guard { condition, body } => ActionKind::Guard {
                    condition,
                    body: copy(body, old, new, mapped),
                },
                ActionKind::Assert {
                    assertion,
                    condition,
                    body,
                } => ActionKind::Assert {
                    assertion,
                    condition,
                    body: copy(body, old, new, mapped),
                },
                ActionKind::Choice(bodies) => ActionKind::Choice(
                    bodies
                        .into_iter()
                        .map(|body| copy(body, old, new, mapped))
                        .collect(),
                ),
                ActionKind::Bound {
                    binder,
                    domain,
                    body,
                } => ActionKind::Bound {
                    binder,
                    domain,
                    body: copy(body, old, new, mapped),
                },
                other => other,
            };
            let result = ActionId(new.len());
            new.push(Action {
                kind,
                origin: action.origin,
            });
            mapped.insert(id.0, result);
            result
        }
        let old = std::mem::take(&mut self.output.actions);
        let mut new = Vec::new();
        let mut mapped = BTreeMap::new();
        for definition in &mut self.output.definitions {
            match &mut definition.kind {
                DefinitionKind::Action { body, .. } | DefinitionKind::Init(body) => {
                    *body = copy(*body, &old, &mut new, &mut mapped);
                }
                _ => {}
            }
        }
        self.output.actions = new;
    }
}
