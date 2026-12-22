use super::runtime_calls::RuntimeWalk;
use super::*;

impl Lowering<'_> {
    pub(super) fn runtime_checks_in(&mut self, id: TlaId, active: TlaId) -> Vec<FoundRuntimeCheck> {
        self.runtime_checks_in_cached(
            id,
            active,
            &mut std::collections::BTreeSet::new(),
            &mut RuntimeWalk::default(),
        )
    }

    pub(super) fn runtime_checks_in_cached(
        &mut self,
        id: TlaId,
        active: TlaId,
        visiting: &mut std::collections::BTreeSet<SymbolId>,
        cache: &mut RuntimeWalk,
    ) -> Vec<FoundRuntimeCheck> {
        if crate::backend::text_stop::stopped() {
            return Vec::new();
        }
        if let Some((condition, body)) = self.runtime_guards.get(&id.0).copied() {
            let mut found = self.runtime_checks_in_cached(condition, active, visiting, cache);
            let condition = self.runtime_shared_condition(condition);
            let guarded = self.runtime_and(active, condition);
            found.extend(self.runtime_checks_in_cached(body, guarded, visiting, cache));
            return found;
        }
        let node = self.module.expressions[id.0].clone();
        match node.kind {
            tla::Kind::Call(function, arguments)
                if matches!(
                    self.module.expressions[function.0].kind,
                    tla::Kind::Builtin(tla::Builtin::Assert)
                ) && arguments.len() == 2 =>
            {
                let condition = self.runtime_condition(arguments[0]);
                let message = match &self.module.expressions[arguments[1].0].kind {
                    tla::Kind::Literal(tla::Literal::String(message)) => message.clone(),
                    _ => "Talia runtime check failed".into(),
                };
                let failed = self.runtime_not(condition);
                let bad = self.runtime_and(active, failed);
                let mut found = self.runtime_checks_in_cached(condition, active, visiting, cache);
                if self.runtime_bool(bad) != Some(false) {
                    found.push(FoundRuntimeCheck {
                        bad,
                        message,
                        source: node.origin,
                    });
                }
                found
            }
            tla::Kind::If { condition, yes, no } => {
                let mut found = self.runtime_checks_in_cached(condition, active, visiting, cache);
                let path_condition = self.runtime_shared_condition(condition);
                let yes_active = self.runtime_and(active, path_condition);
                found.extend(self.runtime_checks_in_cached(yes, yes_active, visiting, cache));
                let not_condition = self.runtime_not(path_condition);
                let no_active = self.runtime_and(active, not_condition);
                found.extend(self.runtime_checks_in_cached(no, no_active, visiting, cache));
                found
            }
            tla::Kind::Call(function, ref arguments)
                if matches!(
                    self.module.expressions[function.0].kind,
                    tla::Kind::Builtin(tla::Builtin::ApaFoldSet | tla::Builtin::ApaFoldSeqLeft)
                ) && arguments.len() == 3 =>
            {
                let arguments = arguments.clone();
                let mut found = Vec::new();
                for argument in arguments.iter().copied() {
                    found.extend(self.runtime_checks_in_cached(argument, active, visiting, cache));
                }
                found.extend(
                    self.runtime_fold_checks(function, &arguments, active, visiting, cache),
                );
                found
            }
            tla::Kind::Call(function, arguments) => {
                let mut found = Vec::new();
                for argument in arguments.iter().copied() {
                    found.extend(self.runtime_checks_in_cached(argument, active, visiting, cache));
                }
                let applied = if let tla::Kind::Builtin(tla::Builtin::SelectSeq) =
                    self.module.expressions[function.0].kind
                    && let [sequence, test] = arguments[..]
                {
                    Some(self.runtime_selected(sequence, test, visiting, cache))
                } else {
                    self.runtime_applied(function, &arguments, visiting, cache)
                };
                let Some(applied) = applied else {
                    if !matches!(self.module.expressions[function.0].kind, tla::Kind::Name(_)) {
                        found.extend(
                            self.runtime_checks_in_cached(function, active, visiting, cache),
                        );
                    }
                    return found;
                };
                for mut check in applied {
                    check.bad = self.runtime_and(active, check.bad);
                    found.push(check);
                }
                found
            }
            tla::Kind::Name(symbol) => {
                let mut found = self.runtime_named(id, symbol, visiting, cache);
                for check in &mut found {
                    check.bad = self.runtime_and(active, check.bad);
                }
                found
            }
            tla::Kind::Quant {
                universal: _,
                binder,
                domain,
                value,
            } => {
                let mut found = self.runtime_checks_in_cached(domain, active, visiting, cache);
                let truth = self.truth();
                let outer = !cache.scope.insert(binder);
                let checks = self.runtime_checks_in_cached(value, truth, visiting, cache);
                if !outer {
                    cache.scope.remove(&binder);
                }
                for mut check in checks {
                    let exists = self.node(tla::Kind::Quant {
                        universal: false,
                        binder,
                        domain,
                        value: check.bad,
                    });
                    check.bad = self.runtime_and(active, exists);
                    found.push(check);
                }
                found
            }
            tla::Kind::Let { bindings, value } if self.runtime.checked_lets.contains(&id.0) => {
                let mut found = Vec::new();
                for (_, bound) in &bindings {
                    found.extend(self.runtime_checks_in_cached(*bound, active, visiting, cache));
                }
                let substitutions = bindings
                    .into_iter()
                    .collect::<std::collections::BTreeMap<_, _>>();
                let mut memo = std::collections::HashMap::new();
                for mut check in self.runtime_checks_in_cached(value, active, visiting, cache) {
                    check.bad = self.substitute_tla(check.bad, &substitutions, &mut memo);
                    found.push(check);
                }
                found
            }
            tla::Kind::Let { bindings, value } => {
                let substitutions = bindings
                    .into_iter()
                    .collect::<std::collections::BTreeMap<_, _>>();
                let mut memo = std::collections::HashMap::new();
                let value = self.substitute_tla(value, &substitutions, &mut memo);
                self.runtime_checks_in_cached(value, active, visiting, cache)
            }
            tla::Kind::After(value) => {
                let truth = self.truth();
                let mut found = self.runtime_checks_in_cached(value, truth, visiting, cache);
                for check in &mut found {
                    let after = self.node(tla::Kind::After(check.bad));
                    check.bad = self.runtime_and(active, after);
                }
                found
            }
            tla::Kind::Unary(_, value) | tla::Kind::Enabled(value) => {
                self.runtime_checks_in_cached(value, active, visiting, cache)
            }
            tla::Kind::Binary(_, left, right)
            | tla::Kind::Index(left, right)
            | tla::Kind::FunctionSet {
                domain: left,
                range: right,
            }
            | tla::Kind::Stutter {
                action: left,
                frame: right,
            }
            | tla::Kind::TemporalStep {
                action: left,
                frame: right,
                ..
            }
            | tla::Kind::Fairness {
                action: left,
                frame: right,
                ..
            } => {
                let mut found = self.runtime_checks_in_cached(left, active, visiting, cache);
                found.extend(self.runtime_checks_in_cached(right, active, visiting, cache));
                found
            }
            tla::Kind::And(values)
            | tla::Kind::Or(values)
            | tla::Kind::Tuple(values)
            | tla::Kind::Set(values) => {
                let mut found = Vec::new();
                for value in values {
                    found.extend(self.runtime_checks_in_cached(value, active, visiting, cache));
                }
                found
            }
            tla::Kind::Except { source, fields } => {
                let mut found = self.runtime_checks_in_cached(source, active, visiting, cache);
                for (_, value) in fields {
                    found.extend(self.runtime_checks_in_cached(value, active, visiting, cache));
                }
                found
            }
            tla::Kind::Record(fields) | tla::Kind::RecordSet(fields) => {
                let mut found = Vec::new();
                for (_, value) in fields {
                    found.extend(self.runtime_checks_in_cached(value, active, visiting, cache));
                }
                found
            }
            tla::Kind::FunctionLiteral(entries) => {
                let mut found = Vec::new();
                for (key, value) in entries {
                    found.extend(self.runtime_checks_in_cached(key, active, visiting, cache));
                    found.extend(self.runtime_checks_in_cached(value, active, visiting, cache));
                }
                found
            }
            tla::Kind::FunctionExcept { source, entries } => {
                let mut found = self.runtime_checks_in_cached(source, active, visiting, cache);
                for (keys, value) in entries {
                    for key in keys {
                        found.extend(self.runtime_checks_in_cached(key, active, visiting, cache));
                    }
                    found.extend(self.runtime_checks_in_cached(value, active, visiting, cache));
                }
                found
            }
            tla::Kind::Field(value, _) => {
                self.runtime_checks_in_cached(value, active, visiting, cache)
            }
            tla::Kind::SetFilter {
                binder,
                domain,
                predicate,
            } => {
                let mut found = self.runtime_checks_in_cached(domain, active, visiting, cache);
                let bound = [(binder, domain)];
                found.extend(
                    self.runtime_checks_bound(&bound, None, predicate, active, visiting, cache),
                );
                found
            }
            tla::Kind::Map { binders, value } | tla::Kind::SetMapCartesian { binders, value } => {
                let mut found = Vec::new();
                for (_, domain) in &binders {
                    found.extend(self.runtime_checks_in_cached(*domain, active, visiting, cache));
                }
                if let Some(written) = self.runtime_written_value(&binders, value) {
                    found.extend(self.runtime_checks_in_cached(written, active, visiting, cache));
                } else {
                    found.extend(
                        self.runtime_checks_bound(&binders, None, value, active, visiting, cache),
                    );
                }
                found
            }
            tla::Kind::SetMap {
                binders,
                value,
                predicate,
            } => {
                let mut found = Vec::new();
                for (index, (_, domain)) in binders.iter().enumerate() {
                    let outer = &binders[..index];
                    found.extend(
                        self.runtime_checks_bound(outer, None, *domain, active, visiting, cache),
                    );
                }
                if let Some(predicate) = predicate {
                    found.extend(
                        self.runtime_checks_bound(
                            &binders, None, predicate, active, visiting, cache,
                        ),
                    );
                }
                found.extend(
                    self.runtime_checks_bound(&binders, predicate, value, active, visiting, cache),
                );
                found
            }
            tla::Kind::Choose {
                domain, predicate, ..
            } => {
                let found = self.runtime_checks_in_cached(domain, active, visiting, cache);
                let _ = predicate;
                found
            }
            tla::Kind::Case(arms) => {
                let mut found = Vec::new();
                let mut remaining = active;
                for (condition, value) in arms {
                    let arm_active = if let Some(condition) = condition {
                        found.extend(
                            self.runtime_checks_in_cached(condition, remaining, visiting, cache),
                        );
                        let condition = self.runtime_shared_condition(condition);
                        let arm_active = self.runtime_and(remaining, condition);
                        let rejected = self.runtime_not(condition);
                        remaining = self.runtime_and(remaining, rejected);
                        arm_active
                    } else {
                        remaining
                    };
                    found.extend(self.runtime_checks_in_cached(value, arm_active, visiting, cache));
                }
                found
            }
            tla::Kind::LetOperator {
                name,
                parameters,
                body,
                value,
            } => {
                let truth = self.truth();
                let templates = self.runtime_checks_in_cached(body, truth, visiting, cache);
                let saved = cache.templates.insert(name, templates);
                let saved_parameters = cache.local_operators.insert(name, parameters.clone());
                let mut found = self.runtime_checks_in_cached(value, active, visiting, cache);
                match saved {
                    Some(saved) => cache.templates.insert(name, saved),
                    None => cache.templates.remove(&name),
                };
                match saved_parameters {
                    Some(saved) => cache.local_operators.insert(name, saved),
                    None => cache.local_operators.remove(&name),
                };
                for check in &mut found {
                    if self.runtime_reads_symbol(check.bad, name) {
                        check.bad = self.node(tla::Kind::LetOperator {
                            name,
                            parameters: parameters.clone(),
                            body,
                            value: check.bad,
                        });
                    }
                }
                found
            }
            tla::Kind::LetFunction {
                name,
                binder,
                domain,
                body,
                value,
            } => {
                let mut found = self.runtime_checks_in_cached(domain, active, visiting, cache);
                for check in self.runtime_checks_in_cached(value, active, visiting, cache) {
                    let mut check = check;
                    check.bad = self.node(tla::Kind::LetFunction {
                        name,
                        binder,
                        domain,
                        body,
                        value: check.bad,
                    });
                    found.push(check);
                }
                found
            }
            tla::Kind::Lambda { .. }
            | tla::Kind::Literal(_)
            | tla::Kind::Prime(_)
            | tla::Kind::Builtin(_) => Vec::new(),
        }
    }

    fn runtime_written_value(
        &mut self,
        binders: &[(SymbolId, TlaId)],
        value: TlaId,
    ) -> Option<TlaId> {
        let [(binder, _)] = binders else {
            return None;
        };
        let names_binder = |id: TlaId| {
            let kind = &self.module.expressions[id.0].kind;
            matches!(kind, tla::Kind::Name(symbol) if symbol == binder)
        };
        let tla::Kind::If { condition, yes, no } = self.module.expressions[value.0].kind else {
            return None;
        };
        let tla::Kind::Binary(tla::Binary::Equal, left, written) =
            self.module.expressions[condition.0].kind
        else {
            return None;
        };
        let tla::Kind::Index(_, key) = self.module.expressions[no.0].kind else {
            return None;
        };
        if !(names_binder(left) && names_binder(key)) {
            return None;
        }
        let binder = binders[0].0;
        if !self.runtime_reads_symbol(yes, binder) {
            return Some(yes);
        }
        let substitutions = std::collections::BTreeMap::from([(binder, written)]);
        Some(self.substitute_tla(yes, &substitutions, &mut Default::default()))
    }

    fn runtime_checks_bound(
        &mut self,
        binders: &[(SymbolId, TlaId)],
        condition: Option<TlaId>,
        value: TlaId,
        active: TlaId,
        visiting: &mut std::collections::BTreeSet<SymbolId>,
        cache: &mut RuntimeWalk,
    ) -> Vec<FoundRuntimeCheck> {
        let truth = self.truth();
        let added = binders
            .iter()
            .filter(|(binder, _)| cache.scope.insert(*binder))
            .map(|(binder, _)| *binder)
            .collect::<Vec<_>>();
        let mut found = self.runtime_checks_in_cached(value, truth, visiting, cache);
        for binder in added {
            cache.scope.remove(&binder);
        }
        for check in &mut found {
            let mut bad = match condition {
                Some(condition) => self.runtime_and(condition, check.bad),
                None => check.bad,
            };
            for (binder, domain) in binders.iter().rev() {
                bad = self.node(tla::Kind::Quant {
                    universal: false,
                    binder: *binder,
                    domain: *domain,
                    value: bad,
                });
            }
            check.bad = self.runtime_and(active, bad);
        }
        found
    }
}
