use super::*;

impl Model {
    pub fn reachable_expressions(&self) -> BTreeSet<ExprId> {
        self.reachable_expressions_from(std::iter::empty(), std::iter::empty())
    }

    pub fn reachable_expressions_from(
        &self,
        roots: impl IntoIterator<Item = ExprId>,
        opaque: impl IntoIterator<Item = SymbolId>,
    ) -> BTreeSet<ExprId> {
        self.reachable_code_from(roots, opaque).0
    }

    pub(crate) fn reachable_code(&self) -> (BTreeSet<ExprId>, BTreeSet<ActionId>) {
        self.reachable_code_from(std::iter::empty(), std::iter::empty())
    }

    fn reachable_code_from(
        &self,
        roots: impl IntoIterator<Item = ExprId>,
        opaque: impl IntoIterator<Item = SymbolId>,
    ) -> (BTreeSet<ExprId>, BTreeSet<ActionId>) {
        fn function(
            model: &Model,
            definitions: &[Option<&DefinitionKind>],
            symbol: SymbolId,
            expressions: &mut BTreeSet<ExprId>,
            functions: &mut BTreeSet<SymbolId>,
            actions: &mut BTreeSet<ActionId>,
        ) {
            if !functions.insert(symbol) {
                return;
            }
            if let Some(DefinitionKind::Function { body, .. }) = definitions[symbol.0] {
                if let Some(requires) = model
                    .function_contracts
                    .get(&symbol)
                    .and_then(|contract| contract.requires)
                {
                    expression(
                        model,
                        definitions,
                        requires,
                        expressions,
                        functions,
                        actions,
                    );
                }
                expression(model, definitions, *body, expressions, functions, actions);
            }
        }
        fn action(
            model: &Model,
            definitions: &[Option<&DefinitionKind>],
            id: ActionId,
            expressions: &mut BTreeSet<ExprId>,
            functions: &mut BTreeSet<SymbolId>,
            actions: &mut BTreeSet<ActionId>,
        ) {
            if !actions.insert(id) {
                return;
            }
            macro_rules! visit {
                ($value:expr) => {
                    expression(model, definitions, $value, expressions, functions, actions)
                };
            }
            match &model.actions[id.0].kind {
                ActionKind::Updates(updates) => {
                    for write in &updates.writes {
                        match write {
                            Write::Keep(_) => {}
                            Write::Set { value, .. } => {
                                visit!(*value)
                            }
                            Write::Uniform { domain, value, .. } => {
                                visit!(*domain);
                                visit!(*value);
                            }
                            Write::Entries { entries, .. } => {
                                for entry in entries {
                                    if let Some(guard) = entry.guard {
                                        visit!(guard);
                                    }
                                    for key in &entry.keys {
                                        visit!(*key);
                                    }
                                    visit!(entry.value);
                                }
                            }
                        }
                    }
                }
                ActionKind::Guard { condition, body } => {
                    visit!(*condition);
                    action(model, definitions, *body, expressions, functions, actions);
                }
                ActionKind::Assert {
                    condition, body, ..
                } => {
                    visit!(*condition);
                    action(model, definitions, *body, expressions, functions, actions);
                }
                ActionKind::Choice(bodies) => {
                    for body in bodies {
                        action(model, definitions, *body, expressions, functions, actions);
                    }
                }
                ActionKind::Bound { domain, body, .. } => {
                    visit!(*domain);
                    action(model, definitions, *body, expressions, functions, actions);
                }
                ActionKind::Invoke(symbol, arguments) => {
                    for argument in arguments {
                        visit!(*argument);
                    }
                    if let Some(DefinitionKind::Action { body, .. } | DefinitionKind::Init(body)) =
                        definitions[symbol.0]
                    {
                        action(model, definitions, *body, expressions, functions, actions);
                    }
                }
            }
        }
        fn expression(
            model: &Model,
            definitions: &[Option<&DefinitionKind>],
            id: ExprId,
            expressions: &mut BTreeSet<ExprId>,
            functions: &mut BTreeSet<SymbolId>,
            actions: &mut BTreeSet<ActionId>,
        ) {
            if !expressions.insert(id) {
                return;
            }
            macro_rules! visit {
                ($value:expr) => {
                    expression(model, definitions, $value, expressions, functions, actions)
                };
            }
            match &model.expression(id).kind {
                ExprKind::Literal(_)
                | ExprKind::Unreachable(_)
                | ExprKind::Name(_)
                | ExprKind::Prime(_) => {}
                ExprKind::Operator(symbol) => {
                    function(model, definitions, *symbol, expressions, functions, actions)
                }
                ExprKind::Lambda { body, .. }
                | ExprKind::After(body)
                | ExprKind::Unary(_, body)
                | ExprKind::Field(body, _)
                | ExprKind::Position(body, _) => visit!(*body),
                ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                    visit!(*left);
                    visit!(*right);
                }
                ExprKind::Call(symbol, arguments) => {
                    for argument in arguments {
                        visit!(*argument);
                    }
                    function(model, definitions, *symbol, expressions, functions, actions);
                }
                ExprKind::Apply(function, arguments) => {
                    visit!(*function);
                    for argument in arguments {
                        visit!(*argument);
                    }
                }
                ExprKind::Builtin(_, values) | ExprKind::Tuple(values) => {
                    for value in values {
                        visit!(*value);
                    }
                }
                ExprKind::Record(fields) | ExprKind::Message { fields, .. } => {
                    for (_, value) in fields {
                        visit!(*value);
                    }
                }
                ExprKind::RecordUpdate { source, fields } => {
                    visit!(*source);
                    for (_, value) in fields {
                        visit!(*value);
                    }
                }
                ExprKind::MapLiteral(entries) => {
                    for (key, value) in entries {
                        visit!(*key);
                        visit!(*value);
                    }
                }
                ExprKind::MapUpdate {
                    source, entries, ..
                } => {
                    visit!(*source);
                    for (key, value) in entries {
                        visit!(*key);
                        visit!(*value);
                    }
                }
                ExprKind::Map { binders, value } => {
                    for (_, domain) in binders {
                        visit!(*domain);
                    }
                    visit!(*value);
                }
                ExprKind::SetFilter { binders, predicate } => {
                    for (_, domain) in binders {
                        visit!(*domain);
                    }
                    visit!(*predicate);
                }
                ExprKind::SetMap {
                    binders,
                    value,
                    predicate,
                } => {
                    for (_, domain) in binders {
                        visit!(*domain);
                    }
                    visit!(*value);
                    if let Some(predicate) = predicate {
                        visit!(*predicate);
                    }
                }
                ExprKind::Quant { domain, value, .. } => {
                    visit!(*domain);
                    visit!(*value);
                }
                ExprKind::Case { value, arms } => {
                    visit!(*value);
                    for (_, arm) in arms {
                        visit!(*arm);
                    }
                }
            }
        }

        let mut definitions = vec![None; self.symbols.len()];
        for definition in &self.definitions {
            definitions[definition.symbol.0] = Some(&definition.kind);
        }
        let mut expressions = BTreeSet::new();
        let mut functions = opaque.into_iter().collect::<BTreeSet<_>>();
        let mut actions = BTreeSet::new();
        for definition in &self.definitions {
            match &definition.kind {
                DefinitionKind::Value(value)
                | DefinitionKind::Assume(value)
                | DefinitionKind::Reach(value) => expression(
                    self,
                    &definitions,
                    *value,
                    &mut expressions,
                    &mut functions,
                    &mut actions,
                ),
                DefinitionKind::Action { body, .. } | DefinitionKind::Init(body) => action(
                    self,
                    &definitions,
                    *body,
                    &mut expressions,
                    &mut functions,
                    &mut actions,
                ),
                DefinitionKind::Spec {
                    fairness,
                    action_constraints,
                    ..
                } => {
                    for clause in fairness {
                        for argument in &clause.arguments {
                            expression(
                                self,
                                &definitions,
                                *argument,
                                &mut expressions,
                                &mut functions,
                                &mut actions,
                            );
                        }
                        for (_, bound) in &clause.bounds {
                            expression(
                                self,
                                &definitions,
                                *bound,
                                &mut expressions,
                                &mut functions,
                                &mut actions,
                            );
                        }
                    }
                    for constraint in action_constraints {
                        expression(
                            self,
                            &definitions,
                            *constraint,
                            &mut expressions,
                            &mut functions,
                            &mut actions,
                        );
                    }
                }
                DefinitionKind::Function { .. } | DefinitionKind::Enum(_) => {}
            }
        }
        for root in roots {
            expression(
                self,
                &definitions,
                root,
                &mut expressions,
                &mut functions,
                &mut actions,
            );
        }
        (expressions, actions)
    }

    pub fn constant_domain(&self, id: ExprId) -> bool {
        if self.pattern_choice_domains.contains(&id) {
            return false;
        }
        fn free_local(model: &Model, id: ExprId, bound: &mut Vec<SymbolId>) -> bool {
            let expression = model.expression(id);
            match &expression.kind {
                ExprKind::Literal(_) | ExprKind::Unreachable(_) => false,
                ExprKind::Name(symbol) | ExprKind::Prime(symbol) => {
                    model.symbol(*symbol).kind == SymbolKind::Local && !bound.contains(symbol)
                }
                ExprKind::Operator(_) => false,
                ExprKind::Lambda { parameters, body } => {
                    let count = bound.len();
                    bound.extend(parameters);
                    let found = free_local(model, *body, bound);
                    bound.truncate(count);
                    found
                }
                ExprKind::After(value)
                | ExprKind::Unary(_, value)
                | ExprKind::Field(value, _)
                | ExprKind::Position(value, _) => free_local(model, *value, bound),
                ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                    free_local(model, *left, bound) || free_local(model, *right, bound)
                }
                ExprKind::Call(_, values)
                | ExprKind::Builtin(_, values)
                | ExprKind::Tuple(values) => {
                    values.iter().any(|value| free_local(model, *value, bound))
                }
                ExprKind::Apply(function, values) => {
                    free_local(model, *function, bound)
                        || values.iter().any(|value| free_local(model, *value, bound))
                }
                ExprKind::Record(fields) | ExprKind::Message { fields, .. } => fields
                    .iter()
                    .any(|(_, value)| free_local(model, *value, bound)),
                ExprKind::RecordUpdate { source, fields } => {
                    free_local(model, *source, bound)
                        || fields
                            .iter()
                            .any(|(_, value)| free_local(model, *value, bound))
                }
                ExprKind::MapLiteral(entries) => entries.iter().any(|(key, value)| {
                    free_local(model, *key, bound) || free_local(model, *value, bound)
                }),
                ExprKind::MapUpdate {
                    source, entries, ..
                } => {
                    free_local(model, *source, bound)
                        || entries.iter().any(|(key, value)| {
                            free_local(model, *key, bound) || free_local(model, *value, bound)
                        })
                }
                ExprKind::Quant {
                    binder,
                    domain,
                    value,
                    ..
                } => {
                    if free_local(model, *domain, bound) {
                        return true;
                    }
                    bound.push(*binder);
                    let found = free_local(model, *value, bound);
                    bound.pop();
                    found
                }
                ExprKind::Map { binders, value }
                | ExprKind::SetFilter {
                    binders,
                    predicate: value,
                }
                | ExprKind::SetMap {
                    binders,
                    value,
                    predicate: None,
                } => {
                    let count = bound.len();
                    for (binder, domain) in binders {
                        if free_local(model, *domain, bound) {
                            bound.truncate(count);
                            return true;
                        }
                        bound.push(*binder);
                    }
                    let found = free_local(model, *value, bound);
                    bound.truncate(count);
                    found
                }
                ExprKind::SetMap {
                    binders,
                    value,
                    predicate: Some(predicate),
                } => {
                    let count = bound.len();
                    for (binder, domain) in binders {
                        if free_local(model, *domain, bound) {
                            bound.truncate(count);
                            return true;
                        }
                        bound.push(*binder);
                    }
                    let found =
                        free_local(model, *predicate, bound) || free_local(model, *value, bound);
                    bound.truncate(count);
                    found
                }
                ExprKind::Case { value, arms } => {
                    free_local(model, *value, bound)
                        || arms.iter().any(|(_, arm)| free_local(model, *arm, bound))
                }
            }
        }
        let effect = &self.expression(id).effect;
        effect.base == Level::Constant
            && effect.parameters.is_empty()
            && !free_local(self, id, &mut Vec::new())
    }
}
