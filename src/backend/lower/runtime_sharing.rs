use super::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Default)]
pub(super) struct RuntimeShare {
    pub(super) write_checks: Vec<TlaId>,
    pub(super) checked_lets: BTreeSet<usize>,
    pub(super) primed_write_checks: BTreeSet<(String, ast::Span)>,
    ranges: BTreeMap<usize, SymbolId>,
    range_keys: super::sharing::ValueKeys,
    range_parameters: Vec<(ValueType, SymbolId)>,
    values: Vec<(TlaId, ValueType, SymbolId)>,
    lifted: HashMap<usize, (SymbolId, Vec<SymbolId>)>,
    lets: HashMap<(usize, SymbolId), SymbolId>,
    state_definitions: Option<BTreeMap<SymbolId, bool>>,
    pub(super) unrolled_templates: BTreeMap<SymbolId, Vec<FoundRuntimeCheck>>,
}

impl Lowering<'_> {
    pub(super) fn checked_range(
        &mut self,
        ty: &ValueType,
        refinement: &source::Refinement,
        value: TlaId,
    ) -> TlaId {
        if !self.apalache || !ty.complete() {
            return self.range_predicate(ty, refinement, value);
        }
        let parameter = match self.runtime.range_parameters.iter().find(|(t, _)| t == ty) {
            Some((_, parameter)) => *parameter,
            None => {
                let parameter = self.fresh(ty.clone());
                self.runtime.range_parameters.push((ty.clone(), parameter));
                parameter
            }
        };
        let read = self.name(parameter);
        let body = self.range_predicate(ty, refinement, read);
        if !self.runtime_closed(body, &[parameter]) || self.runtime_reads(body, false) {
            let substitutions = BTreeMap::from([(parameter, value)]);
            return self.substitute_tla(body, &substitutions, &mut HashMap::new());
        }
        let key = self.runtime.range_keys.key(&self.module, body);
        let symbol = match self.runtime.ranges.get(&key) {
            Some(symbol) => *symbol,
            None => {
                let name = format!("TaliaRange_{}", self.runtime.ranges.len());
                let symbol = self.special(&name, None);
                self.module.symbols[symbol.0].signature = Some(source::Signature {
                    parameters: vec![parameter],
                    result: ValueType::Bool,
                    effect: source::Effect::at(source::Level::Constant),
                    type_parameters: vec![],
                });
                self.define(symbol, vec![parameter], body, false, false);
                self.runtime.ranges.insert(key, symbol);
                symbol
            }
        };
        let function = self.name(symbol);
        self.node(tla::Kind::Call(function, vec![value]))
    }

    pub(super) fn runtime_instances(
        &mut self,
        templates: Vec<FoundRuntimeCheck>,
        parameters: &[SymbolId],
        arguments: &[TlaId],
        walk: &super::runtime_calls::RuntimeWalk,
        unrolled: bool,
    ) -> Vec<FoundRuntimeCheck> {
        if crate::backend::text_stop::stopped() {
            return Vec::new();
        }
        let scope = walk.scope.clone();
        let mut values = arguments.to_vec();
        let mut lets = Vec::new();
        for (index, (parameter, argument)) in parameters.iter().zip(arguments).enumerate() {
            let ty = match &self.module.symbols[parameter.0].ty {
                Some(ty) if ty.complete() && !matches!(ty, ValueType::Function(..)) => ty.clone(),
                _ => continue,
            };
            let lambda = matches!(
                self.module.expressions[argument.0].kind,
                tla::Kind::Lambda { .. }
            );
            let copies = unrolled && self.unrolled_copies(*argument, &ty, parameters);
            if !self.apalache
                || lambda
                || (!copies && !self.runtime_larger(*argument, 6))
                || !templates
                    .iter()
                    .any(|check| self.runtime_reads_symbol(check.bad, *parameter))
            {
                continue;
            }
            let lifted = if copies {
                None
            } else {
                self.runtime_lifted(*argument, ty.clone())
            };
            if let Some(value) = lifted {
                values[index] = value;
            } else {
                let known = (!copies)
                    .then(|| self.runtime.lets.get(&(argument.0, *parameter)).copied())
                    .flatten();
                let name = match known {
                    Some(name) => name,
                    None if copies => self.fresh(ty),
                    None => {
                        let name = self.fresh(ty);
                        self.runtime.lets.insert((argument.0, *parameter), name);
                        name
                    }
                };
                lets.push((name, *argument));
                values[index] = self.name(name);
            }
        }
        templates
            .into_iter()
            .take_while(|_| !crate::backend::text_stop::stopped())
            .map(|mut check| {
                let mut bad = self.runtime_instantiate(check.bad, parameters, &values, &scope);
                for (name, argument) in lets.iter().rev() {
                    if self.runtime_reads_symbol(bad, *name) {
                        bad = self.node(tla::Kind::LetOperator {
                            name: *name,
                            parameters: vec![],
                            body: *argument,
                            value: bad,
                        });
                    }
                }
                check.bad = bad;
                check
            })
            .collect()
    }

    pub(super) fn runtime_shared_condition(&mut self, condition: TlaId) -> TlaId {
        if !self.apalache || !self.runtime_larger(condition, 12) {
            return condition;
        }
        self.runtime_lifted(condition, ValueType::Bool)
            .unwrap_or(condition)
    }

    pub(super) fn runtime_merged(
        &mut self,
        checks: Vec<FoundRuntimeCheck>,
    ) -> Vec<FoundRuntimeCheck> {
        let mut merged: Vec<(FoundRuntimeCheck, Vec<TlaId>)> = Vec::new();
        for check in checks {
            match merged
                .iter_mut()
                .find(|(known, _)| known.message == check.message && known.source == check.source)
            {
                Some((_, failures)) => failures.push(check.bad),
                None => {
                    let failure = check.bad;
                    merged.push((check, vec![failure]));
                }
            }
        }
        merged
            .into_iter()
            .map(|(mut check, failures)| {
                let bad = match failures.as_slice() {
                    [failure] => *failure,
                    _ => self.node(tla::Kind::Or(failures)),
                };
                check.bad = if self.runtime_bool(bad).is_some() {
                    bad
                } else {
                    self.runtime_lifted(bad, ValueType::Bool).unwrap_or(bad)
                };
                check
            })
            .collect()
    }

    fn runtime_lifted(&mut self, value: TlaId, ty: ValueType) -> Option<TlaId> {
        if !ty.complete() {
            return None;
        }
        let free = self.runtime_free(value, &mut HashMap::new());
        let locals = free
            .into_iter()
            .filter(|symbol| !self.runtime_global(symbol))
            .collect::<Vec<_>>();
        if locals.is_empty() {
            return Some(self.runtime_value(value, ty));
        }
        let typed = locals.iter().all(|symbol| {
            matches!(&self.module.symbols[symbol.0].ty,
                Some(ty) if ty.complete() && !matches!(ty, ValueType::Function(..)))
        });
        if !typed {
            return None;
        }
        let (symbol, parameters) = match self.runtime.lifted.get(&value.0) {
            Some(known) => known.clone(),
            None => {
                let count = self.runtime.values.len() + self.runtime.lifted.len();
                let name = format!("TaliaValue_{count}");
                let symbol = self.special(&name, None);
                self.module.symbols[symbol.0].signature = Some(source::Signature {
                    parameters: locals.clone(),
                    result: ty,
                    effect: source::Effect::at(source::Level::State),
                    type_parameters: vec![],
                });
                self.define(symbol, locals.clone(), value, false, false);
                self.runtime
                    .lifted
                    .insert(value.0, (symbol, locals.clone()));
                (symbol, locals)
            }
        };
        let function = self.name(symbol);
        let arguments = parameters
            .iter()
            .map(|parameter| self.name(*parameter))
            .collect();
        Some(self.node(tla::Kind::Call(function, arguments)))
    }

    fn runtime_larger(&self, id: TlaId, limit: usize) -> bool {
        let mut pending = vec![id];
        let mut count = 0;
        while let Some(id) = pending.pop() {
            count += 1;
            if count > limit {
                return true;
            }
            let mut kind = self.module.expressions[id.0].kind.clone();
            super::sharing::children(&mut kind, |child| pending.push(*child));
        }
        false
    }

    fn runtime_value(&mut self, value: TlaId, ty: ValueType) -> TlaId {
        let existing = self
            .runtime
            .values
            .iter()
            .find(|(known, known_ty, _)| *known_ty == ty && self.runtime_same(*known, value))
            .map(|(_, _, symbol)| *symbol);
        let symbol = existing.unwrap_or_else(|| {
            let count = self.runtime.values.len() + self.runtime.lifted.len();
            let name = format!("TaliaValue_{count}");
            let symbol = self.special(&name, Some(ty.clone()));
            self.define(symbol, vec![], value, false, false);
            self.runtime.values.push((value, ty, symbol));
            symbol
        });
        self.name(symbol)
    }

    pub(super) fn prime_runtime_condition(&mut self, condition: TlaId) -> TlaId {
        if self.runtime.state_definitions.is_none() {
            let reading = self
                .module
                .definitions
                .iter()
                .filter(|definition| self.runtime_reads(definition.value, false))
                .map(|definition| (definition.name, definition.parameters.is_empty()))
                .collect();
            self.runtime.state_definitions = Some(reading);
        }
        let reading = self.runtime.state_definitions.clone().unwrap_or_default();
        self.primed_reads(condition, &reading, &mut HashMap::new())
    }

    fn primed_reads(
        &mut self,
        id: TlaId,
        reading: &BTreeMap<SymbolId, bool>,
        memo: &mut HashMap<usize, TlaId>,
    ) -> TlaId {
        if let Some(result) = memo.get(&id.0) {
            return *result;
        }
        let node = self.module.expressions[id.0].clone();
        let reads = |symbol: &SymbolId, nullary: bool| reading.get(symbol) == Some(&nullary);
        let result = match &node.kind {
            tla::Kind::Name(symbol) if self.source.states.contains(symbol) => self.prime(*symbol),
            tla::Kind::Name(symbol) if reads(symbol, true) => self.node(tla::Kind::After(id)),
            tla::Kind::Call(function, _)
                if matches!(self.module.expressions[function.0].kind,
                    tla::Kind::Name(symbol) if reads(&symbol, false)) =>
            {
                self.node(tla::Kind::After(id))
            }
            tla::Kind::Prime(_) | tla::Kind::After(_) => id,
            _ => {
                let mut kind = node.kind.clone();
                let mut children = Vec::new();
                super::sharing::children(&mut kind, |child| children.push(*child));
                let primed = children
                    .into_iter()
                    .map(|child| self.primed_reads(child, reading, memo))
                    .collect::<Vec<_>>();
                let mut next = primed.into_iter();
                super::sharing::children(&mut kind, |child| {
                    *child = next.next().expect("one result per child")
                });
                if kind == node.kind {
                    id
                } else {
                    self.module.push(kind, &node.origin)
                }
            }
        };
        memo.insert(id.0, result);
        result
    }

    fn runtime_closed(&self, id: TlaId, allowed: &[SymbolId]) -> bool {
        let free = self.runtime_free(id, &mut HashMap::new());
        free.iter()
            .all(|symbol| allowed.contains(symbol) || self.runtime_global(symbol))
    }

    fn runtime_global(&self, symbol: &SymbolId) -> bool {
        self.source.states.contains(symbol)
            || self.module.constants.contains(symbol)
            || self.module.variables.contains(symbol)
            || self
                .module
                .definitions
                .iter()
                .any(|definition| definition.name == *symbol)
    }

    fn runtime_free(
        &self,
        id: TlaId,
        memo: &mut HashMap<usize, BTreeSet<SymbolId>>,
    ) -> BTreeSet<SymbolId> {
        if let Some(free) = memo.get(&id.0) {
            return free.clone();
        }
        if crate::backend::text_stop::stopped() {
            return BTreeSet::new();
        }
        crate::stack::maybe_grow(|| {
            let mut kind = self.module.expressions[id.0].kind.clone();
            let mut free = BTreeSet::new();
            if let tla::Kind::Name(symbol) | tla::Kind::Prime(symbol) = kind {
                free.insert(symbol);
            }
            let mut children = Vec::new();
            super::sharing::children(&mut kind, |child| children.push(*child));
            for child in children {
                free.extend(self.runtime_free(child, memo));
            }
            for binder in super::sharing::bound(&kind) {
                free.remove(&binder);
            }
            memo.insert(id.0, free.clone());
            free
        })
    }
}
