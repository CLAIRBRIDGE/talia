use super::*;
use std::collections::BTreeMap;

mod after;
mod bounds;
mod distinct;
mod guards;
mod list_index;
mod literal_keys;
mod ranges;
mod rows;
mod type_checks;

pub(super) type StateFacts = Vec<(SymbolId, CoreExprId)>;

#[derive(Default)]
pub(super) struct KeyProofs {
    domains: BTreeMap<SymbolId, Vec<CoreExprId>>,
    arguments: BTreeMap<SymbolId, Vec<CoreExprId>>,
    values: BTreeMap<SymbolId, CoreExprId>,
    functions: BTreeMap<SymbolId, CoreExprId>,
    bounds: BTreeMap<SymbolId, bounds::Bounds>,
    rows: BTreeMap<SymbolId, CoreExprId>,
    state_subsets: BTreeMap<SymbolId, Vec<CoreExprId>>,
    pub(super) after_expressions: std::collections::BTreeSet<CoreExprId>,
    nonempty_lists: std::collections::BTreeSet<CoreExprId>,
    closed_functions: std::collections::BTreeSet<SymbolId>,
    calls: BTreeMap<SymbolId, Vec<Vec<CoreExprId>>>,
    action_parameters: BTreeMap<SymbolId, (SymbolId, usize)>,
    pattern_fields: BTreeMap<SymbolId, Vec<(ValueType, source::Refinement)>>,
}

impl KeyProofs {
    pub(super) fn new(model: &source::Model) -> Self {
        use source::{ActionKind as A, DefinitionKind as D, ExprKind as E, Write};
        let mut proofs = Self {
            closed_functions: model
                .definitions
                .iter()
                .filter_map(|d| matches!(d.kind, D::Function { .. }).then_some(d.symbol))
                .collect(),
            ..Self::default()
        };
        for expression in &model.expressions {
            if let E::Operator(symbol) | E::Name(symbol) = expression.kind {
                proofs.closed_functions.remove(&symbol);
            }
        }
        for definition in &model.definitions {
            match &definition.kind {
                D::Value(value) => {
                    proofs.values.insert(definition.symbol, *value);
                }
                D::Function { body, .. }
                    if model.expression(*body).effect.base == source::Level::Constant =>
                {
                    proofs.functions.insert(definition.symbol, *body);
                }
                D::Action { parameters, .. } => {
                    for (index, parameter) in parameters.iter().enumerate() {
                        proofs
                            .action_parameters
                            .insert(*parameter, (definition.symbol, index));
                    }
                }
                D::Assume(value) => proofs.assumption(model, *value),
                D::Spec { fairness, .. } => {
                    for clause in fairness {
                        for (binder, domain) in &clause.bounds {
                            proofs.domains.entry(*binder).or_default().push(*domain);
                        }
                        proofs.call(model, clause.target, &clause.arguments);
                    }
                }
                _ => {}
            }
        }
        for expression in &model.expressions {
            match &expression.kind {
                E::Map { binders, .. }
                | E::SetFilter { binders, .. }
                | E::SetMap { binders, .. } => {
                    for (binder, domain) in binders {
                        proofs.domains.entry(*binder).or_default().push(*domain);
                    }
                }
                E::Quant { binder, domain, .. } => {
                    proofs.domains.entry(*binder).or_default().push(*domain);
                }
                E::Call(symbol, arguments) => proofs.call(model, *symbol, arguments),
                E::Case { arms, .. } => proofs.pattern_names(model, arms),
                _ => {}
            }
        }
        for action in &model.actions {
            match &action.kind {
                A::Bound { binder, domain, .. } => {
                    proofs.domains.entry(*binder).or_default().push(*domain);
                }
                A::Invoke(symbol, arguments) => proofs.call(model, *symbol, arguments),
                A::Updates(updates) => {
                    for write in &updates.writes {
                        if let Write::Uniform { binder, domain, .. } = write {
                            proofs.domains.entry(*binder).or_default().push(*domain);
                        }
                    }
                }
                _ => {}
            }
        }
        proofs.collect_after_expressions(model);
        proofs.infer_state_subsets(model);
        proofs.infer_rows(model);
        proofs.infer_nonempty_lists(model);
        proofs
    }

    fn call(&mut self, model: &source::Model, symbol: SymbolId, args: &[CoreExprId]) {
        if !matches!(
            model.symbol(symbol).kind,
            source::SymbolKind::Action | source::SymbolKind::Branch
        ) && !self.closed_functions.contains(&symbol)
        {
            return;
        }
        self.calls.entry(symbol).or_default().push(args.to_vec());
        if let Some(signature) = &model.symbol(symbol).signature {
            for (parameter, argument) in signature.parameters.iter().zip(args) {
                self.arguments
                    .entry(*parameter)
                    .or_default()
                    .push(*argument);
            }
        }
    }

    fn pattern_names(&mut self, model: &source::Model, arms: &[(source::Pattern, CoreExprId)]) {
        for (pattern, _) in arms {
            let source::Pattern::Record {
                owner,
                constructor,
                bindings,
                ..
            } = pattern
            else {
                continue;
            };
            let record = &model.records[owner];
            let (Some(fields), Some(refinements)) = (
                record.constructors.get(constructor),
                record.constructor_refinements.get(constructor),
            ) else {
                continue;
            };
            for (field, symbol) in bindings {
                let Some(position) = fields.iter().position(|(name, _)| name == field) else {
                    continue;
                };
                self.pattern_fields
                    .entry(*symbol)
                    .or_default()
                    .push((fields[position].1.clone(), refinements[position].clone()));
            }
        }
    }

    pub(super) fn binds(&self, symbol: SymbolId) -> bool {
        self.domains.contains_key(&symbol)
    }

    pub(super) fn nonempty_list(&self, expression: CoreExprId) -> bool {
        self.nonempty_lists.contains(&expression)
    }

    pub(super) fn state_facts(&self) -> (StateFacts, StateFacts) {
        let rows = self.rows.iter().map(|(s, d)| (*s, *d)).collect();
        let subsets = self
            .state_subsets
            .iter()
            .flat_map(|(s, targets)| targets.iter().map(|t| (*s, *t)))
            .collect();
        (rows, subsets)
    }

    fn value(&self, model: &source::Model, symbol: SymbolId) -> Option<CoreExprId> {
        let value = *self.values.get(&symbol)?;
        (model.expression(value).effect.base == source::Level::Constant).then_some(value)
    }

    pub(super) fn same(
        &self,
        model: &source::Model,
        a: CoreExprId,
        b: CoreExprId,
        fuel: usize,
    ) -> bool {
        use source::{ExprKind as E, Literal as L};
        if fuel == 0 {
            return false;
        }
        let fuel = fuel - 1;
        if a == b {
            return true;
        }
        let left = &model.expression(a).kind;
        let right = &model.expression(b).kind;
        if let E::Name(s) = left {
            if let E::Name(t) = right
                && s == t
            {
                return true;
            }
            if let Some(value) = self.value(model, *s) {
                return self.same(model, value, b, fuel);
            }
        }
        if let E::Name(s) = right
            && let Some(value) = self.value(model, *s)
        {
            return self.same(model, a, value, fuel);
        }
        match (left, right) {
            (E::Literal(L::Int(a)), E::Literal(L::Int(b))) => a == b,
            (E::Literal(L::String(a)), E::Literal(L::String(b))) => a == b,
            (E::Literal(L::Bool(a)), E::Literal(L::Bool(b))) => a == b,
            (
                E::Literal(L::Enum {
                    owner: a,
                    variant: x,
                }),
                E::Literal(L::Enum {
                    owner: b,
                    variant: y,
                }),
            ) => a == b && x == y,
            (E::Index(a, b), E::Index(c, d)) => {
                self.same(model, *a, *c, fuel) && self.same(model, *b, *d, fuel)
            }
            (E::Tuple(a), E::Tuple(b)) if a.len() == b.len() => {
                a.iter().zip(b).all(|(a, b)| self.same(model, *a, *b, fuel))
            }
            (E::Binary(op, a, b), E::Binary(other, c, d)) if op == other => {
                self.same(model, *a, *c, fuel) && self.same(model, *b, *d, fuel)
            }
            (E::Builtin(op, a), E::Builtin(other, b)) if op == other && a.len() == b.len() => {
                a.iter().zip(b).all(|(a, b)| self.same(model, *a, *b, fuel))
            }
            _ => false,
        }
    }

    fn read_member(
        &self,
        model: &source::Model,
        key: CoreExprId,
        set: CoreExprId,
        fuel: usize,
    ) -> bool {
        use source::{Builtin as B, ExprKind as E};
        if fuel == 0 {
            return false;
        }
        if self.member(model, key, set, fuel) {
            return true;
        }
        match &model.expression(key).kind {
            E::Name(symbol) => self
                .values
                .get(symbol)
                .is_some_and(|value| self.read_member(model, *value, set, fuel - 1)),
            E::Builtin(B::SetPick, args) => self.subset(model, args[0], set, fuel - 1),
            _ => false,
        }
    }

    fn subset(
        &self,
        model: &source::Model,
        set: CoreExprId,
        target: CoreExprId,
        fuel: usize,
    ) -> bool {
        use source::{Builtin as B, ExprKind as E};
        if fuel == 0 {
            return false;
        }
        let fuel = fuel - 1;
        if self.same(model, set, target, fuel) {
            return true;
        }
        match &model.expression(set).kind {
            E::Name(symbol) => {
                self.state_subsets.get(symbol).is_some_and(|targets| {
                    targets
                        .iter()
                        .any(|proved| self.same(model, *proved, target, fuel))
                }) || self
                    .value(model, *symbol)
                    .is_some_and(|value| self.subset(model, value, target, fuel))
                    || self.chosen_subset(model, *symbol, target, fuel)
            }
            E::Builtin(B::SetDifference | B::SetRemove | B::SetIntersect, args) => {
                self.subset(model, args[0], target, fuel)
            }
            E::SetFilter { binders, .. } if binders.len() == 1 => {
                self.subset(model, binders[0].1, target, fuel)
            }
            E::Call(symbol, _) => self
                .functions
                .get(symbol)
                .is_some_and(|body| self.subset(model, *body, target, fuel)),
            _ => false,
        }
    }

    fn chosen_subset(
        &self,
        model: &source::Model,
        binder: SymbolId,
        target: CoreExprId,
        fuel: usize,
    ) -> bool {
        self.domains.get(&binder).is_some_and(|domains| {
            !domains.is_empty()
                && domains.iter().all(|domain| {
                    self.subsets_base(model, *domain, fuel)
                        .is_some_and(|base| self.subset(model, base, target, fuel))
                })
        })
    }

    fn subsets_base(
        &self,
        model: &source::Model,
        set: CoreExprId,
        fuel: usize,
    ) -> Option<CoreExprId> {
        use source::{Builtin as B, ExprKind as E};
        if fuel == 0 {
            return None;
        }
        let fuel = fuel - 1;
        match &model.expression(set).kind {
            E::Builtin(B::SetSubsets, args) => (model.expression(args[0]).effect.base
                == source::Level::Constant)
                .then_some(args[0]),
            E::SetFilter { binders, .. } if binders.len() == 1 => {
                self.subsets_base(model, binders[0].1, fuel)
            }
            E::Name(symbol) => self
                .value(model, *symbol)
                .and_then(|value| self.subsets_base(model, value, fuel)),
            _ => None,
        }
    }

    fn member(&self, model: &source::Model, key: CoreExprId, set: CoreExprId, fuel: usize) -> bool {
        self.member_memo(model, key, set, fuel, &mut BTreeMap::new())
    }

    fn member_memo(
        &self,
        model: &source::Model,
        key: CoreExprId,
        set: CoreExprId,
        fuel: usize,
        memo: &mut BTreeMap<(CoreExprId, CoreExprId), bool>,
    ) -> bool {
        if let Some(result) = memo.get(&(key, set)) {
            return *result;
        }
        memo.insert((key, set), false);
        let result = self.member_inner(model, key, set, fuel, memo);
        memo.insert((key, set), result);
        result
    }

    fn member_inner(
        &self,
        model: &source::Model,
        key: CoreExprId,
        set: CoreExprId,
        fuel: usize,
        memo: &mut BTreeMap<(CoreExprId, CoreExprId), bool>,
    ) -> bool {
        use source::{Binary as B, Builtin as F, ExprKind as E};
        if fuel == 0 {
            return false;
        }
        let fuel = fuel - 1;
        if let E::Name(symbol) = &model.expression(key).kind {
            if let Some(domains) = self.domains.get(symbol) {
                return domains
                    .iter()
                    .all(|domain| self.subset(model, *domain, set, fuel));
            }
            if let Some(arguments) = self.arguments.get(symbol) {
                return arguments
                    .iter()
                    .all(|argument| self.member_memo(model, *argument, set, fuel, memo));
            }
            if let Some(value) = self.value(model, *symbol) {
                return self.member_memo(model, value, set, fuel, memo);
            }
        }
        if let E::Name(symbol) = &model.expression(set).kind {
            return self
                .value(model, *symbol)
                .is_some_and(|value| self.member_memo(model, key, value, fuel, memo));
        }
        let Some(value) = self.integer(model, key, fuel).exact() else {
            return false;
        };
        let (low, high) = match &model.expression(set).kind {
            E::Binary(B::Range, low, high) => (*low, *high),
            E::Builtin(F::Range, args) => (args[0], args[1]),
            _ => return false,
        };
        self.integer(model, low, fuel)
            .max
            .is_some_and(|low| low <= value)
            && self
                .integer(model, high, fuel)
                .min
                .is_some_and(|high| value <= high)
    }
}

impl Lowering<'_> {
    pub(super) fn type_membership(&mut self, id: CoreExprId) -> Option<TlaId> {
        type_checks::lower(self, id)
    }

    pub(super) fn total_constant_set(&self, id: CoreExprId) -> bool {
        self.proofs_on() && type_checks::total_constant(&self.key_proofs, self.source, id, 64)
    }

    pub(super) fn fixed_read_key(&self, map: CoreExprId, key: CoreExprId) -> bool {
        !self.apalache_inductive
            && self.proofs_on()
            && self
                .key_proofs
                .map_domain(self.source, map)
                .is_some_and(|domain| self.key_proofs.read_member(self.source, key, domain, 64))
    }

    pub(super) fn fixed_key(&self, map: CoreExprId, key: CoreExprId) -> bool {
        !self.apalache_inductive
            && self.proofs_on()
            && self
                .key_proofs
                .map_domain(self.source, map)
                .is_some_and(|domain| self.key_proofs.member(self.source, key, domain, 64))
    }

    pub(super) fn fixed_state_key(&self, state: SymbolId, key: CoreExprId) -> bool {
        !self.apalache_inductive
            && self.proofs_on()
            && self.source.fixed_domains.iter().any(|(symbol, domain)| {
                *symbol == state && self.key_proofs.member(self.source, key, *domain, 64)
            })
    }

    pub(super) fn fixed_state_path(&self, state: SymbolId, keys: &[CoreExprId]) -> bool {
        match keys {
            [key] => self.fixed_state_key(state, *key),
            [outer, inner] => {
                self.fixed_state_key(state, *outer)
                    && self.key_proofs.row_key(self.source, state, *inner)
            }
            _ => false,
        }
    }

    pub(super) fn paths_differ(&self, left: &[CoreExprId], right: &[CoreExprId]) -> bool {
        !self.apalache && self.proofs_on() && self.key_proofs.paths_differ(self.source, left, right)
    }
}
