use super::*;

impl<'a> ExpressionRef<'a> {
    pub(super) fn plain(id: ExprId) -> Self {
        Self {
            id,
            bindings: vec![],
            substitutions: vec![],
        }
    }

    pub(super) fn substitution(&self, symbol: SymbolId) -> Option<&ExpressionRef<'a>> {
        self.substitutions
            .iter()
            .find(|(candidate, _)| *candidate == symbol)
            .map(|(_, value)| value.as_ref())
    }
}

impl<'s, 'a> FormulaStore<'s, 'a> {
    pub(super) fn new(explorer: &'s Explorer<'a>, scenario: &'s str) -> Self {
        let mut store = Self {
            explorer,
            scenario,
            formulas: vec![],
            ids: HashMap::default(),
            inlined_requires: Vec::new(),
        };
        store.intern(Formula::True);
        store.intern(Formula::False);
        store
    }

    pub(super) fn intern(&mut self, formula: Formula<'a>) -> FormulaId {
        if let Some(id) = self.ids.get(&formula) {
            return *id;
        }
        let id = u32::try_from(self.formulas.len()).expect("temporal formula count exceeds u32");
        self.formulas.push(formula.clone());
        self.ids.insert(formula, id);
        id
    }

    pub(super) fn formula(&self, id: FormulaId) -> &Formula<'a> {
        &self.formulas[id as usize]
    }

    pub(super) fn merge_eventually_always(&mut self, root: FormulaId) -> FormulaId {
        let mut normalized = Vec::with_capacity(self.formulas.len());
        let count = self.formulas.len();
        for id in 0..count {
            let formula = match self.formulas[id].clone() {
                Formula::And(left, right) => {
                    let mut pending = vec![normalized[left as usize], normalized[right as usize]];
                    let mut others = Vec::new();
                    let mut eventual = Vec::new();
                    while let Some(child) = pending.pop() {
                        match *self.formula(child) {
                            Formula::And(left, right) => {
                                pending.push(right);
                                pending.push(left);
                            }
                            Formula::Until(0, always) => match *self.formula(always) {
                                Formula::Release(1, inner) => eventual.push(inner),
                                _ => others.push(child),
                            },
                            _ => others.push(child),
                        }
                    }
                    if eventual.len() < 2 {
                        Formula::And(normalized[left as usize], normalized[right as usize])
                    } else {
                        let inner = eventual
                            .into_iter()
                            .fold(0, |acc, next| self.and(acc, next));
                        let always = self.intern(Formula::Release(1, inner));
                        let eventual = self.intern(Formula::Until(0, always));
                        let merged = others
                            .into_iter()
                            .fold(eventual, |acc, next| self.and(acc, next));
                        normalized.push(merged);
                        continue;
                    }
                }
                Formula::Or(left, right) => {
                    Formula::Or(normalized[left as usize], normalized[right as usize])
                }
                Formula::Next(inner) => Formula::Next(normalized[inner as usize]),
                Formula::Until(left, right) => {
                    Formula::Until(normalized[left as usize], normalized[right as usize])
                }
                Formula::Release(left, right) => {
                    Formula::Release(normalized[left as usize], normalized[right as usize])
                }
                atom => atom,
            };
            normalized.push(self.intern(formula));
        }
        normalized[root as usize]
    }

    pub(super) fn is_temporal(&self, expression: &ExpressionRef<'a>) -> bool {
        let node = self.explorer.model.expression(expression.id);
        if node.effect.base == core::Level::Temporal {
            return true;
        }
        if node.effect.parameters.iter().any(|symbol| {
            expression
                .substitution(*symbol)
                .is_some_and(|value| self.is_temporal(value))
        }) {
            return true;
        }
        match &node.kind {
            ExprKind::Name(symbol) => expression
                .substitution(*symbol)
                .is_some_and(|value| self.is_temporal(value)),
            _ => false,
        }
    }

    fn record_inlined_requires(&mut self, expression: &ExpressionRef<'a>) {
        if let Some(contracts) = self.explorer.model.inlined_requires.get(&expression.id) {
            for contract in contracts {
                let check = (
                    ExpressionRef {
                        id: contract.condition,
                        bindings: expression.bindings.clone(),
                        substitutions: expression.substitutions.clone(),
                    },
                    contract.clone(),
                );
                if !self.inlined_requires.contains(&check) {
                    self.inlined_requires.push(check);
                }
            }
        }
    }

    pub(super) fn build(
        &mut self,
        expression: ExpressionRef<'a>,
        negate: bool,
    ) -> Result<FormulaId, String> {
        if !self.is_temporal(&expression) {
            return Ok(self.intern(Formula::Literal(expression, !negate)));
        }
        self.record_inlined_requires(&expression);
        let node = self.explorer.model.expression(expression.id).clone();
        let child = |id| ExpressionRef {
            id,
            bindings: expression.bindings.clone(),
            substitutions: expression.substitutions.clone(),
        };
        if let ExprKind::Unary(outer @ (Unary::Always | Unary::Eventually), value) = node.kind
            && let Some(step) = self.step_form(outer, child(value))
        {
            self.record_inlined_requires(&child(value));
            return Ok(self.step_recurrence(outer, step, negate));
        }
        match node.kind {
            ExprKind::Name(symbol) => {
                if let Some(value) = expression.substitution(symbol).cloned() {
                    return self.build(value, negate);
                }
                match self.explorer.definitions[symbol.0] {
                    Some(DefinitionKind::Value(value)) => self.build(child(*value), negate),
                    _ => Err("temporal name does not resolve to a value".into()),
                }
            }
            ExprKind::Unary(Unary::Not, value) => self.build(child(value), !negate),
            ExprKind::Unary(Unary::Always, value) => {
                let value = self.build(child(value), negate)?;
                if negate {
                    let truth = self.intern(Formula::True);
                    Ok(self.intern(Formula::Until(truth, value)))
                } else {
                    let falsity = self.intern(Formula::False);
                    Ok(self.intern(Formula::Release(falsity, value)))
                }
            }
            ExprKind::Unary(Unary::Eventually, value) => {
                let value = self.build(child(value), negate)?;
                if negate {
                    let falsity = self.intern(Formula::False);
                    Ok(self.intern(Formula::Release(falsity, value)))
                } else {
                    let truth = self.intern(Formula::True);
                    Ok(self.intern(Formula::Until(truth, value)))
                }
            }
            ExprKind::Binary(operator, left, right) => {
                self.build_binary(operator, child(left), child(right), negate)
            }
            ExprKind::Call(symbol, arguments) => {
                let DefinitionKind::Function { parameters, body } = self.explorer.definitions
                    [symbol.0]
                    .ok_or_else(|| "temporal call does not resolve to a function".to_string())?
                else {
                    return Err("temporal call does not resolve to a function".into());
                };
                let mut substitutions = expression.substitutions.clone();
                for (parameter, argument) in parameters.iter().zip(arguments) {
                    substitutions.retain(|(candidate, _)| candidate != parameter);
                    substitutions.push((*parameter, Box::new(child(argument))));
                }
                substitutions.sort_by_key(|(symbol, _)| *symbol);
                self.build(
                    ExpressionRef {
                        id: *body,
                        bindings: expression.bindings,
                        substitutions,
                    },
                    negate,
                )
            }
            ExprKind::Quant {
                universal,
                binder,
                domain,
                value,
            } => {
                let domain = child(domain);
                let values = self
                    .eval_set(&domain, None)
                    .map_err(|error| error.to_string())?;
                let conjunction = universal != negate;
                let mut result = if conjunction { 0 } else { 1 };
                for item in values {
                    let mut value = child(value);
                    value.bindings.retain(|(symbol, _)| *symbol != binder);
                    value.bindings.push((binder, item));
                    value.bindings.sort_by_key(|(symbol, _)| *symbol);
                    let current = self.build(value, negate)?;
                    result = if conjunction {
                        self.and(result, current)
                    } else {
                        self.or(result, current)
                    };
                }
                Ok(result)
            }
            _ => Err(format!(
                "temporal expression at {}:{} is outside the native fragment",
                node.origin.file, node.origin.line
            )),
        }
    }

    pub(super) fn build_binary(
        &mut self,
        operator: Binary,
        left: ExpressionRef<'a>,
        right: ExpressionRef<'a>,
        negate: bool,
    ) -> Result<FormulaId, String> {
        match operator {
            Binary::And | Binary::Or | Binary::Implies => {
                let (left_negate, right_negate, conjunction) = match operator {
                    Binary::And => (negate, negate, !negate),
                    Binary::Or => (negate, negate, negate),
                    Binary::Implies => (!negate, negate, negate),
                    _ => unreachable!(),
                };
                let left = self.build(left, left_negate)?;
                let right = self.build(right, right_negate)?;
                Ok(if conjunction {
                    self.and(left, right)
                } else {
                    self.or(left, right)
                })
            }
            Binary::Equivalent | Binary::Equal | Binary::NotEqual
                if self.is_temporal(&left) || self.is_temporal(&right) =>
            {
                let unequal = (operator == Binary::NotEqual) != negate;
                let left_positive = self.build(left.clone(), false)?;
                let left_negative = self.build(left, true)?;
                let right_positive = self.build(right.clone(), false)?;
                let right_negative = self.build(right, true)?;
                if unequal {
                    let first = self.and(left_positive, right_negative);
                    let second = self.and(left_negative, right_positive);
                    Ok(self.or(first, second))
                } else {
                    let first = self.and(left_positive, right_positive);
                    let second = self.and(left_negative, right_negative);
                    Ok(self.or(first, second))
                }
            }
            _ => Err(format!(
                "temporal use of {:?} is outside the native fragment",
                operator
            )),
        }
    }

    pub(super) fn step_form(
        &self,
        outer: Unary,
        value: ExpressionRef<'a>,
    ) -> Option<ExpressionRef<'a>> {
        let node = self.explorer.model.expression(value.id);
        let ExprKind::Unary(inner @ (Unary::Always | Unary::Eventually), step) = node.kind else {
            return None;
        };
        if inner == outer {
            return None;
        }
        let step = ExpressionRef {
            id: step,
            bindings: value.bindings.clone(),
            substitutions: value.substitutions.clone(),
        };
        (!self.is_temporal(&step)
            && self.explorer.model.expression(step.id).effect.base == core::Level::Action)
            .then_some(step)
    }

    pub(super) fn step_recurrence(
        &mut self,
        outer: Unary,
        step: ExpressionRef<'a>,
        negate: bool,
    ) -> FormulaId {
        let inner = outer == Unary::Always;
        let positive = inner != negate;
        let literal = self.intern(Formula::Step(step, inner, positive));
        let truth = self.intern(Formula::True);
        let falsity = self.intern(Formula::False);
        if positive {
            let eventually = self.intern(Formula::Until(truth, literal));
            self.intern(Formula::Release(falsity, eventually))
        } else {
            let always = self.intern(Formula::Release(falsity, literal));
            self.intern(Formula::Until(truth, always))
        }
    }

    pub(super) fn eval_step(
        &self,
        expression: &ExpressionRef<'a>,
        before: &State<'a>,
        after: &State<'a>,
    ) -> Result<bool, RuntimeError> {
        let mut environment = self.explorer.scenario_environment(self.scenario)?;
        for (symbol, value) in &expression.bindings {
            environment[symbol.0] = Some(*value);
        }
        for (symbol, value) in &expression.substitutions {
            let mut nested = self.explorer.scenario_environment(self.scenario)?;
            let value = self.eval_with_environment(value, Some(before), &mut nested)?;
            environment[symbol.0] = Some(value);
        }
        self.explorer
            .eval_step_bool(expression.id, before, after, &mut environment)
    }

    pub(super) fn and(&mut self, left: FormulaId, right: FormulaId) -> FormulaId {
        if left == 1 || right == 1 {
            1
        } else if left == 0 {
            right
        } else if right == 0 || left == right {
            left
        } else {
            self.intern(Formula::And(left, right))
        }
    }

    pub(super) fn or(&mut self, left: FormulaId, right: FormulaId) -> FormulaId {
        if left == 0 || right == 0 {
            0
        } else if left == 1 {
            right
        } else if right == 1 || left == right {
            left
        } else {
            self.intern(Formula::Or(left, right))
        }
    }

    pub(super) fn eval_set(
        &self,
        expression: &ExpressionRef<'a>,
        state: Option<&State<'a>>,
    ) -> Result<ValueSet<'a>, RuntimeError> {
        let value = self.eval(expression, state)?;
        let Value::Set(values) = value else {
            return Err(RuntimeError {
                stop: None,
                message: "expected set while expanding temporal quantifier".into(),
                source: self.explorer.model.expression(expression.id).origin.clone(),
            });
        };
        Ok(values)
    }

    pub(super) fn eval(
        &self,
        expression: &ExpressionRef<'a>,
        state: Option<&State<'a>>,
    ) -> Result<Value<'a>, RuntimeError> {
        let mut environment = self.explorer.scenario_environment(self.scenario)?;
        self.eval_with_environment(expression, state, &mut environment)
    }

    pub(super) fn eval_reusing(
        &self,
        expression: &ExpressionRef<'a>,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
    ) -> Result<Value<'a>, RuntimeError> {
        let mark = environment.mark();
        for (symbol, value) in &expression.bindings {
            environment.bind(symbol.0, Some(*value));
        }
        for (symbol, value) in &expression.substitutions {
            let mut nested = self.explorer.scenario_environment(self.scenario)?;
            let value = self.eval_with_environment(value, state, &mut nested)?;
            environment.bind(symbol.0, Some(value));
        }
        let result = self.explorer.eval(expression.id, state, environment);
        debug_assert_eq!(
            environment.mark(),
            mark + expression.bindings.len() + expression.substitutions.len()
        );
        environment.truncate(mark);
        result
    }

    pub(super) fn eval_with_environment(
        &self,
        expression: &ExpressionRef<'a>,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
    ) -> Result<Value<'a>, RuntimeError> {
        for (symbol, value) in &expression.bindings {
            environment[symbol.0] = Some(*value);
        }
        for (symbol, value) in &expression.substitutions {
            let mut nested = self.explorer.scenario_environment(self.scenario)?;
            let value = self.eval_with_environment(value, state, &mut nested)?;
            environment[symbol.0] = Some(value);
        }
        self.explorer.eval(expression.id, state, environment)
    }
}
