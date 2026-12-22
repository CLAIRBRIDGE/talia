use super::*;
use std::cell::RefCell;
use std::collections::BTreeMap;

pub(super) struct Reader<'a> {
    model: &'a core::Model,
    pub(super) definitions: Vec<Option<&'a DefinitionKind>>,
    indices: Vec<Option<usize>>,
    validation_reads: bool,
    definition_reads: RefCell<BTreeMap<(SymbolId, BTreeSet<SymbolId>), Reads>>,
}

impl<'a> Reader<'a> {
    pub(super) fn new(model: &'a core::Model) -> Self {
        let mut definitions = vec![None; model.symbols.len()];
        for definition in &model.definitions {
            definitions[definition.symbol.0] = Some(&definition.kind);
        }
        let mut indices = vec![None; model.symbols.len()];
        for (index, symbol) in model.states.iter().enumerate() {
            indices[symbol.0] = Some(index);
        }
        Self {
            model,
            definitions,
            indices,
            validation_reads: model
                .refinements
                .values()
                .chain(model.result_refinements.values())
                .any(|r| !r.is_none())
                || model.records.values().any(|record| {
                    record
                        .field_refinements
                        .iter()
                        .chain(record.constructor_refinements.values().flatten())
                        .any(|r| !r.is_none())
                }),
            definition_reads: RefCell::default(),
        }
    }

    fn empty(&self) -> Reads {
        Reads {
            variables: Variables::empty(self.model.states.len()),
            state_only: true,
        }
    }

    fn unknown(&self) -> Reads {
        Reads {
            variables: Variables::all(self.model.states.len()),
            state_only: false,
        }
    }

    pub(super) fn expression(
        &self,
        id: ExprId,
        bound: &BTreeSet<SymbolId>,
        visiting: &mut BTreeSet<SymbolId>,
        depth: usize,
    ) -> Reads {
        let expression = self.model.expression(id);
        if depth >= 128
            || expression.effect.base > core::Level::State
            || self.model.inlined_requires.contains_key(&id)
        {
            return self.unknown();
        }
        let mut reads = self.empty();
        macro_rules! visit {
            ($id:expr) => {
                reads.extend(self.expression($id, bound, visiting, depth + 1))
            };
        }
        match &expression.kind {
            ExprKind::Literal(_) | ExprKind::Unreachable(_) => {}
            ExprKind::Name(symbol) => {
                if let Some(index) = self.indices[symbol.0] {
                    reads.variables.insert(index);
                } else if bound.contains(symbol) {
                } else if let Some(DefinitionKind::Value(body) | DefinitionKind::Reach(body)) =
                    self.definitions[symbol.0]
                {
                    let key = (*symbol, bound.clone());
                    let known = self.definition_reads.borrow().get(&key).cloned();
                    if let Some(known) = known {
                        reads.extend(known);
                    } else {
                        if !visiting.insert(*symbol) {
                            return self.unknown();
                        }
                        let body_reads = self.expression(*body, bound, visiting, depth + 1);
                        visiting.remove(symbol);
                        self.definition_reads
                            .borrow_mut()
                            .insert(key, body_reads.clone());
                        reads.extend(body_reads);
                    }
                } else if !matches!(
                    self.model.symbol(*symbol).kind,
                    SymbolKind::Parameter | SymbolKind::Constant | SymbolKind::Enum
                ) {
                    return self.unknown();
                }
            }
            ExprKind::Call(symbol, arguments) => {
                for argument in arguments {
                    visit!(*argument);
                }
                let Some(DefinitionKind::Function { parameters, body }) =
                    self.definitions[symbol.0]
                else {
                    return self.unknown();
                };
                if self.validation_reads
                    || self.model.function_contracts.get(symbol).is_some_and(|c| {
                        c.requires.is_some() || c.decreases.is_some() || c.recursive
                    })
                    || self
                        .model
                        .result_refinements
                        .get(symbol)
                        .is_some_and(|r| !r.is_none())
                    || parameters
                        .iter()
                        .any(|p| self.model.refinements.get(p).is_some_and(|r| !r.is_none()))
                    || !visiting.insert(*symbol)
                {
                    return self.unknown();
                }
                let mut scope = bound.clone();
                scope.extend(parameters);
                reads.extend(self.expression(*body, &scope, visiting, depth + 1));
                visiting.remove(symbol);
            }
            ExprKind::Prime(_)
            | ExprKind::After(_)
            | ExprKind::Operator(_)
            | ExprKind::Lambda { .. }
            | ExprKind::Apply(..) => return self.unknown(),
            ExprKind::Unary(core::Unary::Always | core::Unary::Eventually, _) => {
                return self.unknown();
            }
            ExprKind::Unary(_, value)
            | ExprKind::Position(value, _)
            | ExprKind::Field(value, _) => visit!(*value),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                visit!(*left);
                visit!(*right);
            }
            ExprKind::Builtin(core::Builtin::ListFilter | core::Builtin::ListMap, arguments) => {
                let [list, callback] = arguments.as_slice() else {
                    return self.unknown();
                };
                let ExprKind::Lambda { parameters, body } = &self.model.expression(*callback).kind
                else {
                    return self.unknown();
                };
                if parameters
                    .iter()
                    .any(|p| self.model.refinements.get(p).is_some_and(|r| !r.is_none()))
                {
                    return self.unknown();
                }
                visit!(*list);
                let mut scope = bound.clone();
                scope.extend(parameters);
                reads.extend(self.expression(*body, &scope, visiting, depth + 1));
            }
            ExprKind::Builtin(
                core::Builtin::SetPick
                | core::Builtin::ChoiceGuard
                | core::Builtin::FoldSet
                | core::Builtin::FoldFunctionOn
                | core::Builtin::FoldFunction
                | core::Builtin::SumBy
                | core::Builtin::FoldList,
                _,
            ) => {
                return self.unknown();
            }
            ExprKind::Builtin(_, values) | ExprKind::Tuple(values) => {
                for value in values {
                    visit!(*value);
                }
            }
            ExprKind::Record(fields) | ExprKind::Message { fields, .. } => {
                if self.validation_reads {
                    return self.unknown();
                }
                for (_, value) in fields {
                    visit!(*value);
                }
            }
            ExprKind::RecordUpdate { source, fields } => {
                if self.validation_reads {
                    return self.unknown();
                }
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
            ExprKind::Map { binders, value }
            | ExprKind::SetFilter {
                binders,
                predicate: value,
            }
            | ExprKind::SetMap { binders, value, .. } => {
                let mut scope = bound.clone();
                for (binder, domain) in binders {
                    reads.extend(self.expression(*domain, &scope, visiting, depth + 1));
                    scope.insert(*binder);
                }
                reads.extend(self.expression(*value, &scope, visiting, depth + 1));
                if let ExprKind::SetMap {
                    predicate: Some(predicate),
                    ..
                } = &expression.kind
                {
                    reads.extend(self.expression(*predicate, &scope, visiting, depth + 1));
                }
            }
            ExprKind::Quant {
                binder,
                domain,
                value,
                ..
            } => {
                visit!(*domain);
                let mut scope = bound.clone();
                scope.insert(*binder);
                reads.extend(self.expression(*value, &scope, visiting, depth + 1));
            }
            ExprKind::Case { value, arms } => {
                visit!(*value);
                for (pattern, body) in arms {
                    let mut scope = bound.clone();
                    match pattern {
                        core::Pattern::Record { bindings, .. } => {
                            scope.extend(bindings.iter().map(|(_, symbol)| *symbol))
                        }
                        core::Pattern::Tuple { bindings } => {
                            scope.extend(bindings.iter().map(|(_, symbol)| *symbol))
                        }
                        _ => {}
                    }
                    reads.extend(self.expression(*body, &scope, visiting, depth + 1));
                }
            }
        }
        reads
    }

    pub(super) fn action(
        &self,
        id: ActionId,
        visiting: &mut BTreeSet<ActionId>,
        depth: usize,
    ) -> Action {
        if depth >= 128 || !visiting.insert(id) {
            return Action {
                writes: Variables::all(self.model.states.len()),
            };
        }
        let mut result = Action {
            writes: Variables::empty(self.model.states.len()),
        };
        macro_rules! child {
            ($id:expr) => {{
                let child = self.action($id, visiting, depth + 1);
                result.writes.extend(&child.writes);
            }};
        }
        match &self.model.actions[id.0].kind {
            ActionKind::Updates(updates) => {
                if updates.phase == core::Phase::Initial {
                    result.writes = Variables::all(self.model.states.len());
                }
                for write in &updates.writes {
                    let symbol = match write {
                        Write::Keep(_) => continue,
                        Write::Set { state, .. }
                        | Write::Uniform { state, .. }
                        | Write::Entries { state, .. } => *state,
                    };
                    if let Some(index) = self.indices[symbol.0] {
                        result.writes.insert(index);
                    } else {
                        result.writes = Variables::all(self.model.states.len());
                    }
                }
            }
            ActionKind::Guard { body, .. }
            | ActionKind::Assert { body, .. }
            | ActionKind::Bound { body, .. } => child!(*body),
            ActionKind::Choice(bodies) => {
                for body in bodies {
                    child!(*body);
                }
            }
            ActionKind::Invoke(symbol, _) => {
                if let Some(DefinitionKind::Action { body, .. }) = self.definitions[symbol.0] {
                    child!(*body);
                } else {
                    result.writes = Variables::all(self.model.states.len());
                }
            }
        }
        visiting.remove(&id);
        result
    }

    pub(super) fn conjuncts(
        &self,
        id: ExprId,
        leaves: &mut Vec<ExprId>,
        visiting: &mut BTreeSet<SymbolId>,
        depth: usize,
    ) {
        if depth < 128 {
            match &self.model.expression(id).kind {
                ExprKind::Binary(core::Binary::And, left, right) => {
                    self.conjuncts(*left, leaves, visiting, depth + 1);
                    self.conjuncts(*right, leaves, visiting, depth + 1);
                    return;
                }
                ExprKind::Name(symbol)
                    if matches!(
                        self.model.symbol(*symbol).kind,
                        SymbolKind::Derived | SymbolKind::Property
                    ) =>
                {
                    if let Some(DefinitionKind::Value(body)) = self.definitions[symbol.0]
                        && visiting.insert(*symbol)
                    {
                        self.conjuncts(*body, leaves, visiting, depth + 1);
                        visiting.remove(symbol);
                        return;
                    }
                }
                _ => {}
            }
        }
        leaves.push(id);
    }
}
