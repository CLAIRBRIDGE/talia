use super::*;

type Locals = Vec<(SymbolId, Constant)>;
pub(super) type ConstantKey = (ExprId, Locals);
pub(super) type ConstantResult = Result<Constant, String>;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct ExpressionKey {
    id: ExprId,
    depth: usize,
    environment: usize,
    active: usize,
    sources: usize,
    recursion: usize,
    binder_depth: usize,
    expand_quantifier_nest: Option<bool>,
}

#[derive(Clone, Default)]
pub(super) struct ExpressionScope {
    pub(super) key_slots: BTreeMap<String, key_slots::KeySlots>,
    store_keys: BTreeMap<String, Vec<String>>,
    cache: BTreeMap<ExpressionKey, Term>,
    bindings: Vec<(String, String, String)>,
    captures: BTreeMap<String, String>,
    state_depths: BTreeSet<usize>,
    guards: HashMap<String, usize>,
    terms: BTreeMap<(String, ValueType), String>,
}

impl ExpressionScope {
    fn binding_sort(&self, name: &str) -> Option<&str> {
        let shared_id = |name: &str| name.strip_prefix("shared_term_")?.parse::<usize>().ok();
        let id = shared_id(name)?;
        let index = self
            .bindings
            .binary_search_by_key(&Some(id), |(name, _, _)| shared_id(name))
            .ok()?;
        let (bound_name, _, sort) = &self.bindings[index];
        (name == bound_name).then_some(sort.as_str())
    }
}

impl Encoder<'_> {
    pub(super) fn constant(
        &self,
        id: ExprId,
        locals: &mut HashMap<SymbolId, Constant>,
    ) -> Result<Constant, String> {
        super::super::stop::check()?;
        let mut bindings: Locals = locals.iter().map(|(k, v)| (*k, v.clone())).collect();
        bindings.sort_by_key(|(symbol, _)| *symbol);
        let key = (id, bindings);
        if let Some(result) = self.constant_cache.borrow().get(&key) {
            return result.clone();
        }
        let result = crate::stack::maybe_grow(|| self.constant_inner(id, locals));
        if !super::super::stop::stopped() {
            self.constant_cache.borrow_mut().insert(key, result.clone());
        }
        result
    }

    pub(super) fn expr(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Term, String> {
        super::super::stop::check()?;
        if self.expression_scope.is_none() {
            return self.expr_scoped(id, depth, environment, active);
        }
        crate::stack::maybe_grow(|| {
            let scope = self.expression_scope.as_mut().unwrap();
            scope.state_depths.insert(depth);
            let active_id = if let Some(id) = scope.guards.get(active) {
                *id
            } else {
                let id = scope.guards.len();
                scope.guards.insert(active.to_owned(), id);
                id
            };
            let key = ExpressionKey {
                id,
                depth,
                environment: environment.identity(),
                active: active_id,
                sources: self.domain_sources.identity(),
                recursion: self.recursion_depths.identity(),
                binder_depth: self.symbolic_binder_depth,
                expand_quantifier_nest: self.expand_quantifier_nest,
            };
            if let Some(term) = self.expression_scope.as_ref().unwrap().cache.get(&key) {
                return Ok(term.clone());
            }
            let pending = self.pending.len();
            let assertions = self.pending_assertions.len();
            let mut term = self.expr_inner(id, depth, environment, active)?;
            if !is_atom(&term.text) && smt_decimal(&term.text).is_err() {
                let slots = if self.finite_nested_keys && key_slots::supports_slots(&term.ty) {
                    self.slots_for(&term.text).cloned()
                } else {
                    None
                };
                let store_keys = self.store_keys(&term.text).cloned();
                let identity = (term.text.clone(), term.ty.clone());
                let scope = self.expression_scope.as_mut().unwrap();
                if let Some(name) = scope.terms.get(&identity) {
                    term.text = name.clone();
                } else {
                    let sort = self.cached_sort(&term.ty)?;
                    let text = std::mem::take(&mut term.text);
                    term.text = self.bind_shared(text, sort);
                    self.expression_scope
                        .as_mut()
                        .unwrap()
                        .terms
                        .insert(identity, term.text.clone());
                }
                self.remember_slots(&term.text, slots);
                if let Some(keys) = store_keys {
                    self.remember_store_keys(&term.text, keys);
                }
            }
            if pending == self.pending.len()
                && assertions == self.pending_assertions.len()
                && environment.identity() == key.environment
                && self.domain_sources.identity() == key.sources
            {
                self.expression_scope
                    .as_mut()
                    .unwrap()
                    .cache
                    .insert(key, term.clone());
            }
            Ok(term)
        })
    }

    pub(super) fn bind_shared(&mut self, text: String, sort: String) -> String {
        let name = format!("shared_term_{}", self.next_shared);
        self.next_shared += 1;
        self.equality_budget.add_stores(&text);
        self.expression_scope
            .as_mut()
            .expect("expression scope")
            .bindings
            .push((name.clone(), text, sort));
        name
    }

    fn store_keys(&self, term: &str) -> Option<&Vec<String>> {
        self.expression_scope.as_ref()?.store_keys.get(term)
    }

    pub(super) fn remember_store_keys(&mut self, term: &str, keys: Vec<String>) {
        if !self.model.fixed_domains.is_empty()
            && let Some(scope) = &mut self.expression_scope
        {
            scope.store_keys.insert(term.to_owned(), keys);
        }
    }

    pub(super) fn expr_with_store_keys(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(Term, Option<Vec<String>>), String> {
        if self.expression_scope.is_some() {
            let term = self.expr(id, depth, environment, active)?;
            let keys = self.store_keys(&term.text).cloned();
            return Ok((term, keys));
        }
        self.expr_scoped_with_store_keys(id, depth, environment, active)
    }

    pub(super) fn expr_scoped(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Term, String> {
        self.expr_scoped_with_store_keys(id, depth, environment, active)
            .map(|(term, _)| term)
    }

    fn expr_scoped_with_store_keys(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(Term, Option<Vec<String>>), String> {
        let mut profile = if self.expression_scope.is_none() {
            crate::observe::span("symbolic-encode-expression")
        } else {
            None
        };
        let work_start = self.scope_work;
        let mut captures = BTreeMap::new();
        for term in environment.iter().flatten() {
            if is_atom(&term.text)
                && smt_decimal(&term.text).is_err()
                && !matches!(term.text.as_str(), "true" | "false")
            {
                captures.insert(term.text.clone(), self.cached_sort(&term.ty)?);
            }
        }
        self.scope_work[0] += 1;
        self.scope_work[1] += captures.len() as u64;
        let parent = self.expression_scope.replace(ExpressionScope {
            captures,
            ..Default::default()
        });
        let has_parent = parent.is_some();
        if let Some(parent) = parent {
            if self.finite_nested_keys {
                self.expression_scope.as_mut().unwrap().key_slots = parent.key_slots.clone();
            }
            self.enclosing_expression_scopes.push(parent);
        }
        let error_start = self.errors.len();
        let observation_start = self.observations.len();
        let assertion_start = self.pending_assertions.len();
        let definition_start = self.pending_definitions.len();
        let result = self.expr(id, depth, environment, active);
        let store_keys = result
            .as_ref()
            .ok()
            .and_then(|term| self.store_keys(&term.text))
            .cloned();
        let slots = result
            .as_ref()
            .ok()
            .filter(|term| self.finite_nested_keys && key_slots::supports_slots(&term.ty))
            .and_then(|term| self.slots_for(&term.text))
            .cloned();
        let mut scope = self.expression_scope.take().unwrap();
        if has_parent {
            self.expression_scope = self.enclosing_expression_scopes.pop();
        }
        let mut term = match result {
            Ok(term) => term,
            Err(error) => {
                self.pending_definitions.truncate(definition_start);
                self.errors.truncate(error_start);
                self.observations.truncate(observation_start);
                self.pending_assertions.truncate(assertion_start);
                return Err(error);
            }
        };
        self.scope_work[3] += 2 * (self.model.states.len() * scope.state_depths.len()) as u64;
        self.scope_work[4] += scope.bindings.len() as u64;
        for state in &self.model.states {
            let sort = self.cached_sort(self.model.symbol(*state).ty.as_ref().unwrap())?;
            for depth in &scope.state_depths {
                scope
                    .captures
                    .insert(state_name(*state, *depth), sort.clone());
                scope
                    .captures
                    .insert(state_name(*state, *depth + 1), sort.clone());
            }
        }
        if let Some(parent) = &mut self.expression_scope {
            parent.state_depths.extend(&scope.state_depths);
        }
        let mut helpers = BTreeMap::<String, (String, BTreeSet<String>)>::new();
        let mut pending_hits = 0u64;
        for (name, value, sort) in &scope.bindings {
            if let Err(error) = super::super::stop::check() {
                self.pending_definitions.truncate(definition_start);
                self.errors.truncate(error_start);
                self.observations.truncate(observation_start);
                self.pending_assertions.truncate(assertion_start);
                return Err(error);
            }
            let mut captures = BTreeSet::new();
            let value = rewrite_atoms(value, |atom| {
                if let Some((call, free)) = helpers.get(atom) {
                    captures.extend(free.iter().cloned());
                    Some(call.clone())
                } else {
                    if self.capture_sort(&scope, atom).is_some() {
                        if !scope.captures.contains_key(atom) && self.pending.sort(atom).is_some() {
                            pending_hits += 1;
                        }
                        captures.insert(atom.to_owned());
                    }
                    None
                }
            });
            let parameters = captures
                .iter()
                .map(|name| {
                    let sort = self.capture_sort(&scope, name).expect("captured symbol");
                    format!("({name} {sort})")
                })
                .collect::<Vec<_>>()
                .join(" ");
            self.pending_definitions
                .push(format!("(define-fun {name} ({parameters}) {sort} {value})"));
            let call = if captures.is_empty() {
                name.clone()
            } else {
                format!(
                    "({name} {})",
                    captures.iter().cloned().collect::<Vec<_>>().join(" ")
                )
            };
            self.scope_work[5] += captures.len() as u64;
            helpers.insert(name.clone(), (call, captures));
        }
        self.scope_work[2] += pending_hits;
        let wrap = |text: &str| {
            rewrite_atoms(text, |atom| helpers.get(atom).map(|(call, _)| call.clone()))
        };
        for error in &mut self.errors[error_start..] {
            error.condition = wrap(&error.condition);
        }
        for observation in &mut self.observations[observation_start..] {
            observation.condition = wrap(&observation.condition);
            observation.term = wrap(&observation.term);
        }
        for assertion in &mut self.pending_assertions[assertion_start..] {
            *assertion = wrap(assertion);
        }
        term.text = wrap(&term.text);
        let mut slots = slots;
        if let Some(fact) = &mut slots {
            fact.slots_rebind(&wrap);
        }
        self.remember_slots(&term.text, slots);
        let store_keys =
            store_keys.map(|keys| keys.iter().map(|key| wrap(key)).collect::<Vec<_>>());
        if let Some(keys) = &store_keys {
            self.remember_store_keys(&term.text, keys.clone());
        }
        let output = Ok((term, store_keys));
        if let Some(span) = &mut profile {
            for (index, key) in [
                "scopes",
                "environment_captures",
                "pending_lookups",
                "state_captures",
                "bindings",
                "binding_parameters",
            ]
            .into_iter()
            .enumerate()
            {
                span.count(key, self.scope_work[index] - work_start[index]);
            }
        }
        output
    }

    fn capture_sort<'a>(&'a self, scope: &'a ExpressionScope, name: &str) -> Option<&'a str> {
        scope
            .captures
            .get(name)
            .map(String::as_str)
            .or_else(|| self.pending.sort(name))
            .or_else(|| {
                self.expression_scope
                    .iter()
                    .chain(self.enclosing_expression_scopes.iter().rev())
                    .find_map(|parent| {
                        parent
                            .binding_sort(name)
                            .or_else(|| parent.captures.get(name).map(String::as_str))
                    })
            })
    }
}

fn rewrite_atoms(text: &str, mut replace: impl FnMut(&str) -> Option<String>) -> String {
    let mut output = String::with_capacity(text.len());
    for piece in text.split_inclusive(|c: char| c == '(' || c == ')' || c.is_whitespace()) {
        let atom = piece.trim_end_matches(|c: char| c == '(' || c == ')' || c.is_whitespace());
        if let Some(value) = replace(atom) {
            output.push_str(&value);
        } else {
            output.push_str(atom);
        }
        output.push_str(&piece[atom.len()..]);
    }
    output
}

#[cfg(test)]
mod tests {
    use super::super::tests::compile;
    use super::*;

    #[test]
    fn failed_expression_scope_skips_helpers_and_preserves_preexisting_state() {
        let source = concat!(
            "state x: Int\n",
            "init { x = 1 }\n",
            "step { next {} }\n",
            "invariant fail_mid_scope {\n",
            "  ((x + 1) // x == 2) && (list.bounded({1, 2, 3, 4, 5}, 8).size > 0)\n",
            "}\n",
            "spec main {}\n",
        );
        let (checked, compilation) = compile(source);
        let bounds = crate::backend::list_bounds::analyze(&compilation.source, Some(1)).unwrap();
        let mut encoder = Encoder::new(&compilation.source, &checked, "", &bounds).unwrap();
        let expr_id = compilation
            .source
            .definitions
            .iter()
            .find_map(|definition| match definition.kind {
                DefinitionKind::Value(body)
                    if compilation.source.symbol(definition.symbol).source_name
                        == "fail_mid_scope" =>
                {
                    Some(body)
                }
                _ => None,
            })
            .unwrap();
        let span = compilation.source.expression(expr_id).origin.clone();
        encoder.errors.push(ErrorSite {
            condition: "preexisting".into(),
            span: span.clone(),
            message: "preexisting".into(),
        });
        encoder.observations.push(IntegerObservation {
            condition: "preexisting".into(),
            term: "preexisting".into(),
            span,
        });
        encoder.pending_assertions.push("preexisting".into());
        encoder.pending_definitions.push("preexisting".into());
        let mut environment = encoder.base_environment();
        let error = encoder
            .expr_scoped(expr_id, 0, &mut environment, "true")
            .unwrap_err();
        assert!(error.contains("list.bounded"), "{error}");
        assert!(encoder.expression_scope.is_none());
        assert_eq!(encoder.errors.len(), 1);
        assert_eq!(encoder.errors[0].message, "preexisting");
        assert_eq!(encoder.observations.len(), 1);
        assert_eq!(encoder.observations[0].term, "preexisting");
        assert_eq!(encoder.pending_assertions, vec!["preexisting"]);
        assert_eq!(encoder.pending_definitions, vec!["preexisting"]);
    }
}
