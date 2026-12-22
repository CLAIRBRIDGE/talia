use super::*;
use crate::backend::list_bounds::{interval_power, interval_products, interval_quotients};

type Key = (ExprId, BTreeMap<SymbolId, ExprId>);

pub(super) struct Evaluator<'a> {
    model: &'a Model,
    definitions: Vec<Option<ExprId>>,
    pub(super) called: BTreeSet<SymbolId>,
    calls: BTreeMap<SymbolId, Vec<&'a [ExprId]>>,
    integers: BTreeMap<Key, Option<(i128, i128)>>,
    sets: BTreeMap<Key, Option<BTreeSet<String>>>,
    lists: BTreeMap<Key, Option<usize>>,
    keys: BTreeMap<Key, Option<String>>,
}

impl<'a> Evaluator<'a> {
    pub(super) fn new(model: &'a Model) -> Self {
        let mut definitions = vec![None; model.symbols.len()];
        for definition in &model.definitions {
            if let DefinitionKind::Value(value) = definition.kind {
                definitions[definition.symbol.0] = Some(value);
            }
        }
        let mut called = BTreeSet::new();
        let mut calls: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for id in model.reachable_expressions() {
            if let ExprKind::Call(symbol, arguments) = &model.expression(id).kind {
                called.insert(*symbol);
                if !model.recursive_calls.contains_key(&id) {
                    calls.entry(*symbol).or_default().push(arguments.as_slice());
                }
            }
        }
        Self {
            model,
            definitions,
            called,
            calls,
            integers: BTreeMap::new(),
            sets: BTreeMap::new(),
            lists: BTreeMap::new(),
            keys: BTreeMap::new(),
        }
    }

    pub(super) fn external_list_bound(
        &mut self,
        function: SymbolId,
        parameter: SymbolId,
        bounds: &crate::backend::list_bounds::Bounds,
    ) -> Option<usize> {
        let signature = self.model.symbol(function).signature.as_ref()?;
        let position = signature
            .parameters
            .iter()
            .position(|value| *value == parameter)?;
        self.external_calls(function)
            .into_iter()
            .map(|arguments| bounds.expressions.get(&arguments[position]).copied())
            .collect::<Option<Vec<_>>>()?
            .into_iter()
            .max()
    }

    pub(super) fn finite_type_size(
        &mut self,
        ty: &ValueType,
        refinement: Option<&Refinement>,
    ) -> Option<usize> {
        self.finite_type_size_memo(ty, refinement, &mut std::collections::BTreeMap::new())
    }

    fn finite_type_size_memo(
        &mut self,
        ty: &ValueType,
        refinement: Option<&Refinement>,
        memo: &mut std::collections::BTreeMap<(ValueType, Option<Refinement>), Option<usize>>,
    ) -> Option<usize> {
        let key = (ty.clone(), refinement.cloned());
        if let Some(value) = memo.get(&key) {
            return *value;
        }
        let result = (|| match (ty, refinement) {
            (ValueType::Int, Some(Refinement::Range { low, high, .. })) => {
                let low = self.eval_int(*low, &BTreeMap::new())?.0;
                let high = self.eval_int(*high, &BTreeMap::new())?.1;
                usize::try_from(high.checked_sub(low)?.checked_add(1)?).ok()
            }
            (ValueType::Bool, _) => Some(2),
            (ValueType::Enum(owner), _) => self.model.definitions.iter().find_map(|definition| {
                (definition.symbol == *owner)
                    .then_some(&definition.kind)
                    .and_then(|kind| match kind {
                        DefinitionKind::Enum(values) => Some(values.len()),
                        _ => None,
                    })
            }),
            (ValueType::Tuple(values), Some(Refinement::Tuple(refinements))) => values
                .iter()
                .zip(refinements)
                .try_fold(1usize, |size, (value, refinement)| {
                    size.checked_mul(self.finite_type_size_memo(value, Some(refinement), memo)?)
                }),
            (ValueType::Tuple(values), _) => values.iter().try_fold(1usize, |size, value| {
                size.checked_mul(self.finite_type_size_memo(value, None, memo)?)
            }),
            _ => None,
        })();
        memo.insert(key, result);
        result
    }

    pub(super) fn parameter_upper_bound(&mut self, parameter: SymbolId) -> Option<usize> {
        let Refinement::Range { high, .. } = self.model.refinements.get(&parameter)? else {
            return None;
        };
        usize::try_from(self.eval_int(*high, &BTreeMap::new())?.1).ok()
    }

    pub(super) fn external_parameter_bound(
        &mut self,
        function: SymbolId,
        parameter: SymbolId,
    ) -> Option<usize> {
        let signature = self.model.symbol(function).signature.as_ref()?;
        let position = signature
            .parameters
            .iter()
            .position(|value| *value == parameter)?;
        self.external_calls(function)
            .into_iter()
            .map(|arguments| self.eval_int(arguments[position], &BTreeMap::new()))
            .collect::<Option<Vec<_>>>()?
            .into_iter()
            .map(|(_, high)| usize::try_from(high))
            .collect::<Result<Vec<_>, _>>()
            .ok()?
            .into_iter()
            .max()
    }

    pub(super) fn external_measure_bound(
        &mut self,
        function: SymbolId,
        measure: ExprId,
    ) -> Option<usize> {
        let parameters = &self.model.symbol(function).signature.as_ref()?.parameters;
        self.external_calls(function)
            .into_iter()
            .map(|arguments| {
                let substitutions = parameters
                    .iter()
                    .copied()
                    .zip(arguments.iter().copied())
                    .collect();
                self.eval_int(measure, &substitutions)
                    .and_then(|(_, high)| usize::try_from(high).ok())
            })
            .collect::<Option<Vec<_>>>()?
            .into_iter()
            .max()
    }

    fn external_calls(&self, function: SymbolId) -> Vec<&'a [ExprId]> {
        self.calls.get(&function).cloned().unwrap_or_default()
    }

    fn definition(&self, symbol: SymbolId) -> Option<ExprId> {
        self.definitions[symbol.0]
    }

    fn eval_int(
        &mut self,
        id: ExprId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
    ) -> Option<(i128, i128)> {
        let key = (id, substitutions.clone());
        if let Some(value) = self.integers.get(&key) {
            return *value;
        }
        let value = self.eval_int_uncached(id, substitutions);
        self.integers.insert(key, value);
        value
    }

    fn eval_int_uncached(
        &mut self,
        id: ExprId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
    ) -> Option<(i128, i128)> {
        let point = |value: i128| Some((value, value));
        match &self.model.expression(id).kind {
            ExprKind::Literal(Literal::Int(value)) => point(value.parse().ok()?),
            ExprKind::Name(symbol) => substitutions
                .get(symbol)
                .copied()
                .or_else(|| self.definition(*symbol))
                .and_then(|value| self.eval_int(value, substitutions))
                .or_else(|| self.parameter_interval(*symbol)),
            ExprKind::Unary(Unary::Neg, value) => {
                let (low, high) = self.eval_int(*value, substitutions)?;
                Some((high.checked_neg()?, low.checked_neg()?))
            }
            ExprKind::Binary(operator, left, right) => {
                let (ll, lh) = self.eval_int(*left, substitutions)?;
                let (rl, rh) = self.eval_int(*right, substitutions)?;
                match operator {
                    Binary::Add => Some((ll.checked_add(rl)?, lh.checked_add(rh)?)),
                    Binary::Sub => Some((ll.checked_sub(rh)?, lh.checked_sub(rl)?)),
                    Binary::Mul => interval_products(ll, lh, rl, rh),
                    Binary::Div => interval_quotients(ll, lh, rl, rh),
                    Binary::Mod if ll == lh && rl == rh && rl > 0 => point(ll.rem_euclid(rl)),
                    Binary::Mod if rl > 0 => Some((0, rh - 1)),
                    Binary::Pow if rl == rh => interval_power(ll, lh, rl),
                    _ => None,
                }
            }
            ExprKind::Builtin(Builtin::Abs, values) => {
                let (low, high) = self.eval_int(values[0], substitutions)?;
                let (from, to) = (low.checked_abs()?, high.checked_abs()?);
                let least = if low <= 0 && high >= 0 {
                    0
                } else {
                    from.min(to)
                };
                Some((least, from.max(to)))
            }
            ExprKind::Builtin(Builtin::SetSize, values) => {
                point(i128::try_from(self.eval_set(values[0], substitutions)?.len()).ok()?)
            }
            ExprKind::Builtin(Builtin::ListLength, values) => {
                point(i128::try_from(self.eval_list_length(values[0], substitutions)?).ok()?)
            }
            _ => None,
        }
    }

    fn parameter_interval(&self, symbol: SymbolId) -> Option<(i128, i128)> {
        Some((
            *self.model.scenario_integer_min.get(&symbol)?,
            *self.model.scenario_integer_max.get(&symbol)?,
        ))
    }

    fn eval_set(
        &mut self,
        id: ExprId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
    ) -> Option<BTreeSet<String>> {
        let key = (id, substitutions.clone());
        if let Some(value) = self.sets.get(&key) {
            return value.clone();
        }
        let value = self.eval_set_uncached(id, substitutions);
        self.sets.insert(key, value.clone());
        value
    }

    fn eval_set_uncached(
        &mut self,
        id: ExprId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
    ) -> Option<BTreeSet<String>> {
        match &self.model.expression(id).kind {
            ExprKind::Name(symbol) => substitutions
                .get(symbol)
                .copied()
                .or_else(|| self.definition(*symbol))
                .and_then(|value| self.eval_set(value, substitutions)),
            ExprKind::Builtin(Builtin::SetEmpty, _) => Some(BTreeSet::new()),
            ExprKind::Builtin(Builtin::SetOf, values) => values
                .iter()
                .map(|value| self.constant_key(*value, substitutions))
                .collect(),
            ExprKind::Builtin(Builtin::SetUnion, values) => {
                let mut left = self.eval_set(values[0], substitutions)?;
                left.extend(self.eval_set(values[1], substitutions)?);
                Some(left)
            }
            ExprKind::Builtin(Builtin::SetDifference, values) => {
                let mut left = self.eval_set(values[0], substitutions)?;
                for value in self.eval_set(values[1], substitutions)? {
                    left.remove(&value);
                }
                Some(left)
            }
            _ => None,
        }
    }

    fn eval_list_length(
        &mut self,
        id: ExprId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
    ) -> Option<usize> {
        let key = (id, substitutions.clone());
        if let Some(value) = self.lists.get(&key) {
            return *value;
        }
        let value = self.eval_list_length_uncached(id, substitutions);
        self.lists.insert(key, value);
        value
    }

    fn eval_list_length_uncached(
        &mut self,
        id: ExprId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
    ) -> Option<usize> {
        match &self.model.expression(id).kind {
            ExprKind::Name(symbol) => substitutions
                .get(symbol)
                .copied()
                .or_else(|| self.definition(*symbol))
                .and_then(|value| self.eval_list_length(value, substitutions)),
            ExprKind::Builtin(Builtin::ListEmpty, _) => Some(0),
            ExprKind::Builtin(Builtin::ListOf, values) => Some(values.len()),
            ExprKind::Builtin(Builtin::ListRest, values) => self
                .eval_list_length(values[0], substitutions)?
                .checked_sub(1),
            _ => None,
        }
    }

    fn constant_key(
        &mut self,
        id: ExprId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
    ) -> Option<String> {
        let key = (id, substitutions.clone());
        if let Some(value) = self.keys.get(&key) {
            return value.clone();
        }
        let value = self.constant_key_uncached(id, substitutions);
        self.keys.insert(key, value.clone());
        value
    }

    fn constant_key_uncached(
        &mut self,
        id: ExprId,
        substitutions: &BTreeMap<SymbolId, ExprId>,
    ) -> Option<String> {
        match &self.model.expression(id).kind {
            ExprKind::Literal(Literal::Int(value)) => Some(format!("i:{value}")),
            ExprKind::Literal(Literal::Bool(value)) => Some(format!("b:{value}")),
            ExprKind::Literal(Literal::String(value)) => Some(format!("s:{value}")),
            ExprKind::Literal(Literal::Enum { owner, variant }) => {
                Some(format!("e:{}:{variant}", owner.0))
            }
            ExprKind::Name(symbol) => substitutions
                .get(symbol)
                .copied()
                .or_else(|| self.definition(*symbol))
                .and_then(|value| self.constant_key(value, substitutions)),
            _ => None,
        }
    }
}

#[cfg(test)]
#[path = "diamond_tests.rs"]
mod diamond_tests;
