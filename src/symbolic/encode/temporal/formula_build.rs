use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn temporal_formula(&mut self, job: &Job) -> Result<Formula, String> {
        let expression = self
            .model
            .symbols
            .iter()
            .position(|symbol| {
                symbol.source_name == job.checked_property() && symbol.kind == SymbolKind::Property
            })
            .and_then(|symbol| match self.definitions[symbol] {
                Some(DefinitionKind::Value(expression)) => Some(*expression),
                _ => None,
            })
            .ok_or_else(|| located(&job.span, "temporal property has no expression"))?;
        let mut formula = Formula::new();
        let error_start = self.errors.len();
        let observation_start = self.observations.len();
        let root = self.temporal_build(&mut formula, TemporalRef::plain(expression), true);
        self.errors.truncate(error_start);
        self.observations.truncate(observation_start);
        formula.root = root?;
        Ok(formula)
    }

    pub(super) fn is_temporal(&self, reference: &TemporalRef) -> bool {
        let node = self.model.expression(reference.id);
        if node.effect.base == core::Level::Temporal {
            return true;
        }
        if node.effect.parameters.iter().any(|symbol| {
            reference
                .substitution(*symbol)
                .is_some_and(|value| self.is_temporal(value))
        }) {
            return true;
        }
        match &node.kind {
            ExprKind::Name(symbol) => reference
                .substitution(*symbol)
                .is_some_and(|value| self.is_temporal(value)),
            _ => false,
        }
    }

    pub(super) fn constant_reference(&self, reference: &TemporalRef) -> bool {
        let node = self.model.expression(reference.id);
        node.effect.base == core::Level::Constant
            && node.effect.parameters.iter().all(|symbol| {
                reference
                    .substitution(*symbol)
                    .is_none_or(|value| self.constant_reference(value))
            })
    }

    pub(super) fn temporal_build(
        &mut self,
        formula: &mut Formula,
        reference: TemporalRef,
        negate: bool,
    ) -> Result<usize, String> {
        let key = (reference.clone(), negate);
        if let Some(result) = formula.built.get(&key) {
            return Ok(*result);
        }
        let effects = (
            self.next_fresh,
            self.next_shared,
            self.pending.len(),
            self.pending_assertions.len(),
            self.errors.len(),
            self.observations.len(),
        );
        let result = self.temporal_build_uncached(formula, reference, negate);
        let after = (
            self.next_fresh,
            self.next_shared,
            self.pending.len(),
            self.pending_assertions.len(),
            self.errors.len(),
            self.observations.len(),
        );
        if effects == after
            && let Ok(value) = &result
        {
            formula.built.insert(key, *value);
        }
        result
    }

    pub(super) fn temporal_build_uncached(
        &mut self,
        formula: &mut Formula,
        reference: TemporalRef,
        negate: bool,
    ) -> Result<usize, String> {
        if !self.is_temporal(&reference) {
            return Ok(formula.atom(reference, !negate));
        }
        let node = self.model.expression(reference.id).clone();
        if let ExprKind::Unary(outer @ (Unary::Always | Unary::Eventually), value) = node.kind
            && let Some(step) = self.step_form(outer, reference.child(value))
        {
            let inner = outer == Unary::Always;
            let positive = inner != negate;
            let literal = formula.atom_of(step, Some(inner), positive);
            return Ok(if positive {
                let eventually = formula.intern(Node::Eventually(literal));
                formula.intern(Node::Always(eventually))
            } else {
                let always = formula.intern(Node::Always(literal));
                formula.intern(Node::Eventually(always))
            });
        }
        match node.kind {
            ExprKind::Name(symbol) => {
                if let Some(value) = reference.substitution(symbol).cloned() {
                    return self.temporal_build(formula, value, negate);
                }
                match self.definitions[symbol.0] {
                    Some(DefinitionKind::Value(value)) => {
                        let value = *value;
                        self.temporal_build(formula, reference.child(value), negate)
                    }
                    _ => Err(unsupported_form(&node.origin, "a name that is not a value")),
                }
            }
            ExprKind::Unary(Unary::Not, value) => {
                self.temporal_build(formula, reference.child(value), !negate)
            }
            ExprKind::Unary(Unary::Always, value) => {
                let value = self.temporal_build(formula, reference.child(value), negate)?;
                Ok(formula.intern(if negate {
                    Node::Eventually(value)
                } else {
                    Node::Always(value)
                }))
            }
            ExprKind::Unary(Unary::Eventually, value) => {
                let value = self.temporal_build(formula, reference.child(value), negate)?;
                Ok(formula.intern(if negate {
                    Node::Always(value)
                } else {
                    Node::Eventually(value)
                }))
            }
            ExprKind::Binary(operator, left, right) => self.temporal_binary(
                formula,
                operator,
                reference.child(left),
                reference.child(right),
                negate,
                &node.origin,
            ),
            ExprKind::Call(symbol, arguments) => {
                let Some(DefinitionKind::Function { parameters, body }) =
                    self.definitions[symbol.0]
                else {
                    return Err(unsupported_form(
                        &node.origin,
                        "a call of something that is not a function",
                    ));
                };
                let (parameters, body) = (parameters.clone(), *body);
                self.temporal_substitute(formula, &reference, &parameters, &arguments, body, negate)
            }
            ExprKind::Apply(function, arguments) => {
                let ExprKind::Lambda { parameters, body } =
                    self.model.expression(function).kind.clone()
                else {
                    return Err(unsupported_form(
                        &node.origin,
                        "an application of a function value",
                    ));
                };
                self.temporal_substitute(formula, &reference, &parameters, &arguments, body, negate)
            }
            ExprKind::Quant {
                universal,
                binder,
                domain,
                value,
            } => {
                let domain_reference = reference.child(domain);
                if !self.constant_reference(&domain_reference) {
                    return Err(unsupported_form(
                        &self.model.expression(domain).origin,
                        "a quantifier over a domain that is not constant",
                    ));
                }
                let mut environment = self.temporal_environment(&domain_reference, 0)?;
                let items = self.whole_run_domain(domain, 0, &mut environment)?;
                let conjunction = universal != negate;
                let mut result = if conjunction { TRUE } else { FALSE };
                for item in items {
                    let mut value = reference.child(value);
                    value.bindings.retain(|(symbol, _)| *symbol != binder);
                    value.bindings.push((binder, item.value));
                    value.bindings.sort_by_key(|(symbol, _)| *symbol);
                    let mut current = self.temporal_build(formula, value, negate)?;
                    if item.condition != "true" {
                        current = if conjunction {
                            let outside =
                                formula.intern(Node::Fixed(format!("(not {})", item.condition)));
                            formula.or(outside, current)
                        } else {
                            let inside = formula.intern(Node::Fixed(item.condition));
                            formula.and(inside, current)
                        };
                    }
                    result = if conjunction {
                        formula.and(result, current)
                    } else {
                        formula.or(result, current)
                    };
                }
                Ok(result)
            }
            ExprKind::Case { .. } => Err(unsupported_form(&node.origin, "match")),
            _ => Err(unsupported_form(&node.origin, "this expression")),
        }
    }

    pub(super) fn step_form(&self, outer: Unary, value: TemporalRef) -> Option<TemporalRef> {
        let ExprKind::Unary(inner @ (Unary::Always | Unary::Eventually), step) =
            self.model.expression(value.id).kind
        else {
            return None;
        };
        let step = value.child(step);
        (inner != outer
            && !self.is_temporal(&step)
            && self.model.expression(step.id).effect.base == core::Level::Action)
            .then_some(step)
    }

    pub(super) fn temporal_substitute(
        &mut self,
        formula: &mut Formula,
        reference: &TemporalRef,
        parameters: &[SymbolId],
        arguments: &[ExprId],
        body: ExprId,
        negate: bool,
    ) -> Result<usize, String> {
        let mut substitutions = reference.substitutions.clone();
        for (parameter, argument) in parameters.iter().zip(arguments) {
            substitutions.retain(|(candidate, _)| candidate != parameter);
            substitutions.push((*parameter, Box::new(reference.child(*argument))));
        }
        substitutions.sort_by_key(|(symbol, _)| *symbol);
        self.temporal_build(
            formula,
            TemporalRef {
                id: body,
                bindings: reference.bindings.clone(),
                substitutions,
            },
            negate,
        )
    }

    pub(super) fn temporal_binary(
        &mut self,
        formula: &mut Formula,
        operator: Binary,
        left: TemporalRef,
        right: TemporalRef,
        negate: bool,
        origin: &Span,
    ) -> Result<usize, String> {
        match operator {
            Binary::And | Binary::Or | Binary::Implies => {
                let (left_negate, right_negate, conjunction) = match operator {
                    Binary::And => (negate, negate, !negate),
                    Binary::Or => (negate, negate, negate),
                    Binary::Implies => (!negate, negate, negate),
                    _ => unreachable!(),
                };
                let left = self.temporal_build(formula, left, left_negate)?;
                let right = self.temporal_build(formula, right, right_negate)?;
                Ok(if conjunction {
                    formula.and(left, right)
                } else {
                    formula.or(left, right)
                })
            }
            Binary::Equivalent | Binary::Equal | Binary::NotEqual => {
                let unequal = (operator == Binary::NotEqual) != negate;
                let left_positive = self.temporal_build(formula, left.clone(), false)?;
                let left_negative = self.temporal_build(formula, left, true)?;
                let right_positive = self.temporal_build(formula, right.clone(), false)?;
                let right_negative = self.temporal_build(formula, right, true)?;
                let (first, second) = if unequal {
                    (
                        formula.and(left_positive, right_negative),
                        formula.and(left_negative, right_positive),
                    )
                } else {
                    (
                        formula.and(left_positive, right_positive),
                        formula.and(left_negative, right_negative),
                    )
                };
                Ok(formula.or(first, second))
            }
            _ => Err(unsupported_form(
                origin,
                &format!("the operator {}", binary_text(operator)),
            )),
        }
    }
}

pub(super) fn unsupported_form(origin: &Span, form: &str) -> String {
    located(
        origin,
        &format!("not supported on the symbolic engine (Z3) yet: {form} in a temporal formula"),
    )
}

pub(super) fn binary_text(operator: Binary) -> &'static str {
    match operator {
        Binary::Add => "+",
        Binary::Sub => "-",
        Binary::Mul => "*",
        Binary::Div => "//",
        Binary::Mod => "%",
        Binary::Pow => "^",
        Binary::Less => "<",
        Binary::Greater => ">",
        Binary::LessEqual => "<=",
        Binary::GreaterEqual => ">=",
        Binary::Equal => "==",
        Binary::NotEqual => "!=",
        Binary::Equivalent => "<=>",
        Binary::And => "&&",
        Binary::Or => "||",
        Binary::Implies => "=>",
        Binary::Range => "..",
    }
}
