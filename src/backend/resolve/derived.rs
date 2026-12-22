use super::*;

pub(super) struct DerivedCache {
    pub(super) bodies: BTreeMap<SymbolId, ExprId>,
    dependencies: Vec<Vec<SymbolId>>,
    step_spans: BTreeMap<SymbolId, Vec<ast::Span>>,
    expanded: BTreeMap<SymbolId, ExprId>,
    primed: BTreeMap<(SymbolId, ast::Span), ExprId>,
    state_primes: BTreeMap<(SymbolId, ast::Span), ExprId>,
}

impl DerivedCache {
    pub(super) fn new(checked: &Checked) -> Self {
        let derived: BTreeMap<_, _> = checked
            .declarations
            .iter()
            .enumerate()
            .filter(|(_, d)| matches!(d.kind, ast::DeclKind::Derived(_)))
            .map(|(index, d)| (d.name.clone(), SymbolId(index)))
            .collect();
        let dependencies = checked
            .declarations
            .iter()
            .map(|d| {
                if !matches!(d.kind, ast::DeclKind::Derived(_)) {
                    return Vec::new();
                }
                crate::check::references(d)
                    .iter()
                    .filter_map(|name| derived.get(name).copied())
                    .collect()
            })
            .collect();
        let mut step_spans = BTreeMap::new();
        let steps = crate::check::step_names(&checked.declarations, &checked.names);
        for (index, declaration) in checked.declarations.iter().enumerate() {
            let ast::DeclKind::Property(kind, body) = &declaration.kind else {
                continue;
            };
            let spans = match kind.as_str() {
                "invariant" if crate::check::block_reads_after(body) => vec![body.span.clone()],
                "temporal" => crate::check::temporal_step_spans(&steps, body),
                _ => Vec::new(),
            };
            step_spans.insert(SymbolId(index), spans);
        }
        Self {
            bodies: BTreeMap::new(),
            dependencies,
            step_spans,
            expanded: BTreeMap::new(),
            primed: BTreeMap::new(),
            state_primes: BTreeMap::new(),
        }
    }
}

impl Resolver<'_> {
    pub(super) fn in_step_invariant(&self, origin: &ast::Span) -> bool {
        self.current_declaration
            .and_then(|id| self.derived.step_spans.get(&id))
            .is_some_and(|spans| {
                spans.iter().any(|span| {
                    span.file == origin.file && span.start <= origin.start && origin.end <= span.end
                })
            })
    }

    pub(super) fn expanded_derived(
        &mut self,
        symbol: SymbolId,
        origin: &ast::Span,
        active: &mut BTreeSet<SymbolId>,
    ) -> ast::Result<ExprId> {
        self.expand_derived(symbol, origin, active, false)
    }

    fn expand_derived(
        &mut self,
        symbol: SymbolId,
        origin: &ast::Span,
        active: &mut BTreeSet<SymbolId>,
        primed: bool,
    ) -> ast::Result<ExprId> {
        if let Some(value) = self.derived.expanded.get(&symbol) {
            return Ok(*value);
        }
        if !active.insert(symbol) {
            return Err(origin.error(if primed {
                "derived cycle reached while resolving a primed value"
            } else {
                "derived cycle reached while resolving an after-state value"
            }));
        }
        self.declaration(symbol)?;
        let body = self.derived.bodies.get(&symbol).copied().ok_or_else(|| {
            origin.error(if primed {
                "primed derived value has no definition"
            } else {
                "after-state derived value has no definition"
            })
        })?;
        let mut replacements = BTreeMap::new();
        for dependency in self.derived.dependencies[symbol.0].clone() {
            let value = self.expand_derived(dependency, origin, active, primed)?;
            replacements.insert(dependency, value);
        }
        let value = self.substitute_expression(body, &replacements);
        active.remove(&symbol);
        self.derived.expanded.insert(symbol, value);
        Ok(value)
    }

    pub(super) fn primed_derived(
        &mut self,
        symbol: SymbolId,
        origin: &ast::Span,
        active: &mut BTreeSet<SymbolId>,
    ) -> ast::Result<ExprId> {
        let key = (symbol, origin.clone());
        if let Some(value) = self.derived.primed.get(&key) {
            return Ok(*value);
        }
        let body = self.expand_derived(symbol, origin, active, true)?;
        let mut replacements = BTreeMap::new();
        for state in self.output.states.clone() {
            let key = (state, origin.clone());
            let id = if let Some(id) = self.derived.state_primes.get(&key) {
                *id
            } else {
                let id = ExprId(self.output.expressions.len());
                self.output.expressions.push(Expression {
                    kind: ExprKind::Prime(state),
                    ty: self.output.symbol(state).ty.clone().expect("typed state"),
                    effect: Effect::at(Level::Action),
                    origin: origin.clone(),
                });
                self.derived.state_primes.insert(key, id);
                id
            };
            replacements.insert(state, id);
        }
        let value = self.substitute_expression(body, &replacements);
        self.derived.primed.insert(key, value);
        Ok(value)
    }
}

#[cfg(test)]
#[path = "diamond_tests.rs"]
mod diamond_tests;
