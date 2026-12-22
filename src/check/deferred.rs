use super::*;

impl Checker<'_> {
    pub(super) fn collection_member(
        &mut self,
        expression: &Expr,
        receiver: Ty,
        field: &str,
    ) -> Result<Ty> {
        let (builtin, result) = self.collection_member_type(receiver, field, &expression.span)?;
        self.model
            .resolved_builtins
            .insert(expression.span.clone(), builtin);
        self.model
            .source_types
            .insert(expression.span.clone(), result);
        Ok(result)
    }

    pub(super) fn collection_member_type(
        &mut self,
        receiver: Ty,
        field: &str,
        span: &Span,
    ) -> Result<(String, Ty)> {
        let receiver_type = self.model.types.get(receiver).clone();
        let selected = match (field, receiver_type) {
            ("size", Type::Set(_)) => ("set.size", self.scalar(Type::Int)),
            ("size", Type::List(_)) => ("list.length", self.scalar(Type::Int)),
            ("size", Type::Map(_, _)) => ("map.size", self.scalar(Type::Int)),
            ("keys", Type::Map(key, _)) => {
                let result = self.scalar(Type::Set(key));
                ("map.keys", result)
            }
            ("subsets", Type::Set(element)) => {
                let inner = self.scalar(Type::Set(element));
                let result = self.scalar(Type::Set(inner));
                ("set.subsets", result)
            }
            (_, actual) => {
                return Err(span.error(format!(
                    "{field} is not available on {}",
                    match actual {
                        Type::Var => "an unresolved value".into(),
                        _ => self.model.types.show(receiver),
                    }
                )));
            }
        };
        Ok((selected.0.into(), selected.1))
    }

    pub(super) fn resolve_deferred(&mut self) -> Result<()> {
        let mut pending = std::mem::take(&mut self.deferred)
            .into_iter()
            .map(Some)
            .collect::<Vec<_>>();
        let mut waiting = BTreeMap::<Ty, Vec<usize>>::new();
        let mut ready = BTreeSet::new();
        for (index, deferred) in pending.iter().enumerate() {
            let selector = self.model.types.root(deferred.as_ref().unwrap().selector);
            if matches!(self.model.types.nodes[selector], Type::Var) {
                waiting.entry(selector).or_default().push(index);
            } else {
                ready.insert((0usize, index));
            }
        }
        self.model.types.links_changed = Some(Vec::new());
        let result = (|| {
            while let Some((round, index)) = ready.pop_first() {
                let Some(deferred) = pending[index].take() else {
                    continue;
                };
                self.deferred = vec![deferred];
                let unresolved = self.resolve_deferred_round()?;
                debug_assert!(unresolved.is_empty());
                let changes = std::mem::take(self.model.types.links_changed.as_mut().unwrap());
                for (from, to) in changes {
                    let Some(dependents) = waiting.remove(&from) else {
                        continue;
                    };
                    let root = self.model.types.root(to);
                    if matches!(self.model.types.nodes[root], Type::Var) {
                        waiting.entry(root).or_default().extend(dependents);
                    } else {
                        for dependent in dependents {
                            ready.insert((round + usize::from(dependent <= index), dependent));
                        }
                    }
                }
            }
            if let Some(deferred) = pending.iter().flatten().next() {
                Err(self.unresolved_deferred(deferred))
            } else {
                Ok(())
            }
        })();
        self.model.types.links_changed = None;
        result
    }

    pub(super) fn resolve_deferred_round(&mut self) -> Result<Vec<Deferred>> {
        let mut unresolved = Vec::new();
        for deferred in std::mem::take(&mut self.deferred) {
            if matches!(self.model.types.get(deferred.selector), Type::Var) {
                unresolved.push(deferred);
                continue;
            }
            match deferred.kind {
                DeferredKind::Call {
                    name,
                    arguments,
                    actuals,
                    callee_span,
                } => {
                    let selector = self.model.types.get(deferred.selector).clone();
                    if matches!(selector, Type::Var) {
                        return Err(deferred.span.error(format!(
                            "{name}: cannot tell whether {} is {} here; give {} a type",
                            deferred.selector_name,
                            kind_phrase(unprefixed_kinds(&name).unwrap()),
                            deferred.selector_name
                        )));
                    }
                    let Some(full) = unprefixed_builtin(&name, &selector) else {
                        return Err(deferred.span.error(wrong_selector_message(
                            &name,
                            &deferred.selector_name,
                            &self.model.types.show(deferred.selector),
                        )));
                    };
                    if builtin_arity(full).is_some_and(|arity| arity != actuals.len()) {
                        return Err(deferred
                            .span
                            .error(format!("wrong argument count for {name}")));
                    }
                    let actual = if let Some(helper) = crate::modules::option_helper(full) {
                        let (function_type, result) = self.authored_call(
                            helper,
                            &arguments.iter().collect::<Vec<_>>(),
                            &actuals,
                            &deferred.span,
                        )?;
                        self.model.source_types.insert(callee_span, function_type);
                        self.model
                            .resolved_calls
                            .insert(deferred.span.clone(), helper.into());
                        result
                    } else {
                        let result = self.builtin_types(full, &actuals, &deferred.span)?;
                        self.model
                            .resolved_builtins
                            .insert(deferred.span.clone(), full.into());
                        result
                    };
                    self.model
                        .types
                        .unify(deferred.result, actual, &deferred.span)?;
                }
                DeferredKind::Member { field } => {
                    let selector = self.model.types.get(deferred.selector).clone();
                    if let Type::Parameterized(owner, arguments) = selector {
                        let record = self.record_for_arguments(&owner, &arguments);
                        let actual = if record.is_message() {
                            match self.parameterized_shared_field(&record, &field, &deferred.span) {
                                Ok(actual) => actual,
                                Err(constructors) => {
                                    let matching = record
                                        .constructors
                                        .keys()
                                        .filter(|constructor| !constructors.contains(constructor))
                                        .map(String::as_str)
                                        .collect::<Vec<_>>();
                                    return Err(deferred.span.error(format!(
                                        "field access is not available on multi-constructor type {owner}\nhelp: use case to match {}; constructors without the same field are {}",
                                        join_or(&matching),
                                        join_or(&constructors.iter().map(String::as_str).collect::<Vec<_>>())
                                    )));
                                }
                            }
                        } else {
                            let Some(actual) = record.field_index.get(&field) else {
                                return Err(deferred
                                    .span
                                    .error(format!("unknown field {field} on record {owner}")));
                            };
                            *actual
                        };
                        self.model
                            .types
                            .unify(deferred.result, actual, &deferred.span)?;
                    } else if let Type::Record(owner) = selector {
                        let record = self.record_schema(&owner);
                        if record.is_message() {
                            match self.shared_field(&owner, &field, &deferred.span) {
                                Ok(actual) => {
                                    self.model.types.unify(
                                        deferred.result,
                                        actual,
                                        &deferred.span,
                                    )?;
                                    continue;
                                }
                                Err(constructors) => {
                                    let matching = record
                                        .constructors
                                        .keys()
                                        .filter(|constructor| !constructors.contains(constructor))
                                        .map(String::as_str)
                                        .collect::<Vec<_>>();
                                    return Err(deferred.span.error(format!(
                                        "field access is not available on multi-constructor type {owner}\nhelp: use case to match {}; constructors without the same field are {}",
                                        join_or(&matching),
                                        join_or(&constructors.iter().map(String::as_str).collect::<Vec<_>>())
                                    )));
                                }
                            }
                        }
                        let Some(actual) = record.field_index.get(&field) else {
                            return Err(deferred
                                .span
                                .error(format!("unknown field {field} on record {owner}")));
                        };
                        self.model
                            .types
                            .unify(deferred.result, *actual, &deferred.span)?;
                    } else if matches!(selector, Type::Var) {
                        return Err(deferred.span.error(format!(
                            ".{field}: cannot tell the type of {} here; give {} a type",
                            deferred.selector_name, deferred.selector_name
                        )));
                    } else {
                        let (builtin, actual) =
                            self.collection_member_type(deferred.selector, &field, &deferred.span)?;
                        self.model
                            .types
                            .unify(deferred.result, actual, &deferred.span)?;
                        self.model.resolved_builtins.insert(deferred.span, builtin);
                    }
                }
                DeferredKind::Contains { element } => {
                    let (builtin, expected) = match self.model.types.get(deferred.selector).clone()
                    {
                        Type::Set(value) => ("set.contains", value),
                        Type::List(value) => ("list.contains", value),
                        Type::Map(key, _) => ("map.contains", key),
                        Type::Var => {
                            return Err(deferred.span.error(format!(
                                "in: cannot tell whether {} is a set, list, or map here; give {} a type",
                                deferred.selector_name, deferred.selector_name
                            )));
                        }
                        _ => {
                            return Err(deferred.span.error(format!(
                                "in needs a set, list, or map; {} is {}",
                                deferred.selector_name,
                                self.model.types.show(deferred.selector)
                            )));
                        }
                    };
                    self.model
                        .types
                        .unify_found_first(element, expected, &deferred.span)?;
                    self.model
                        .resolved_builtins
                        .insert(deferred.span, builtin.into());
                }
                DeferredKind::Index { key } => {
                    match self.model.types.get(deferred.selector).clone() {
                        Type::Map(expected, value) => {
                            self.model
                                .types
                                .unify_found_first(key, expected, &deferred.span)?;
                            self.model
                                .types
                                .unify(deferred.result, value, &deferred.span)?;
                        }
                        Type::List(value) => {
                            self.want(key, Type::Int, &deferred.span)?;
                            self.model
                                .types
                                .unify(deferred.result, value, &deferred.span)?;
                        }
                        Type::Var => {
                            return Err(deferred.span.error(format!(
                            "indexing: cannot tell whether {} is a map or a list here; give {} a type",
                            deferred.selector_name, deferred.selector_name
                        )));
                        }
                        _ => {
                            return Err(deferred.span.error(format!(
                                "indexing needs a map or a list; {} is {}",
                                deferred.selector_name,
                                self.model.types.show(deferred.selector)
                            )));
                        }
                    }
                }
                DeferredKind::Position { position } => {
                    match self.model.types.get(deferred.selector).clone() {
                        Type::Tuple(values) => {
                            let Some(value) = values.get(position).copied() else {
                                return Err(deferred.span.error(format!(
                                    "tuple position {position} is out of range for {} positions",
                                    values.len()
                                )));
                            };
                            self.model
                                .types
                                .unify(deferred.result, value, &deferred.span)?;
                        }
                        Type::Var => {
                            return Err(deferred.span.error(format!(
                                ".{position}: cannot tell the type of {} here; give {} a tuple type",
                                deferred.selector_name, deferred.selector_name
                            )));
                        }
                        _ => {
                            return Err(deferred.span.error(format!(
                                "tuple position access needs a tuple, found {}",
                                self.model.types.show(deferred.selector)
                            )));
                        }
                    }
                }
            }
        }
        Ok(unresolved)
    }

    pub(super) fn unresolved_deferred(&self, deferred: &Deferred) -> Diagnostic {
        let message = match &deferred.kind {
            DeferredKind::Call { name, .. } => format!(
                "{name}: cannot tell whether {} is {} here; give {} a type",
                deferred.selector_name,
                kind_phrase(unprefixed_kinds(name).unwrap()),
                deferred.selector_name
            ),
            DeferredKind::Member { .. } => format!(
                "cannot tell the type of {} here; give {} a type",
                deferred.selector_name, deferred.selector_name
            ),
            DeferredKind::Contains { .. } => format!(
                "in: cannot tell whether {} is a set, list, or map here; give {} a type",
                deferred.selector_name, deferred.selector_name
            ),
            DeferredKind::Index { .. } => format!(
                "indexing: cannot tell whether {} is a map or a list here; give {} a type",
                deferred.selector_name, deferred.selector_name
            ),
            DeferredKind::Position { position } => format!(
                ".{position}: cannot tell the type of {} here; give {} a tuple type",
                deferred.selector_name, deferred.selector_name
            ),
        };
        deferred.span.error(message)
    }
}
