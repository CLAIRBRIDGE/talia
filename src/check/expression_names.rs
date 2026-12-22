use super::*;

impl Checker<'_> {
    pub(super) fn expr_name(&mut self, e: &Expr, env: &Env, temporal: bool) -> Result<Ty> {
        let ExprKind::Name(n) = &e.kind else {
            unreachable!("expression dispatch")
        };
        let t = {
            if let Some(t) = env.get(n) {
                *t
            } else if let Some(name) = self.model.constructors.get(n) {
                let owner = name.clone();
                if self.model.records.contains_key(&owner) {
                    let (record, instance) = self.record_instance(&owner);
                    let fields = record.constructor_fields(n).unwrap();
                    if !fields.is_empty() {
                        return Err(e
                            .span
                            .error(format!("record constructor {n} requires labelled fields")));
                    }
                    self.parameterized_constructor_uses.push((
                        instance,
                        e.span.clone(),
                        owner,
                        n.clone(),
                    ));
                    self.model.source_types.insert(e.span.clone(), instance);
                    return Ok(instance);
                }
                self.scalar(Type::Enum(owner))
            } else if let Some(i) = self.indices.get(n) {
                match &self.declarations[*i].kind {
                    DeclKind::Param(_)
                    | DeclKind::Const(..)
                    | DeclKind::Derived(_)
                    | DeclKind::State { .. }
                    | DeclKind::Enum(_) => self.model.globals[n],
                    DeclKind::Fn(..) => self.function_instance(n),
                    DeclKind::Record { .. } | DeclKind::Message(_) => {
                        return Err(e
                            .span
                            .error(format!("record type {n} cannot be used as a value")));
                    }
                    DeclKind::Property(k, _)
                        if k == "invariant" || (temporal && k == "temporal") =>
                    {
                        self.step_name_read(n, &e.span)?;
                        self.model.globals[n]
                    }
                    DeclKind::Update(..) => {
                        return Err(e
                            .span
                            .error(format!("update {n} may be called only inside next")));
                    }
                    DeclKind::Action(parameters, _) | DeclKind::Branch(parameters, _) => {
                        if self.prime_context == PrimeContext::Temporal {
                            return Err(e.span.error(TEMPORAL_STEP_PLACEMENT));
                        }
                        if !self.prime_context.reads_steps() {
                            return Err(e.span.error(if self.synthetic_eval {
                                    format!("{n} cannot be used as a value here")
                                } else {
                                    "actions cannot be used as values; use the action in step, or test it in a step invariant".into()
                                }));
                        }
                        if !parameters.is_empty() {
                            return Err(e.span.error(
                                if self.prime_context == PrimeContext::TemporalStep {
                                    format!("action {n} needs arguments in this temporal property")
                                } else {
                                    format!("action {n} needs arguments in this step invariant")
                                },
                            ));
                        }
                        self.scalar(Type::Bool)
                    }
                    _ => {
                        return Err(e.span.error(format!("{n} cannot be used as a value here")));
                    }
                }
            } else {
                let message = crate::community::name_error(n, |library| {
                    self.indices
                        .keys()
                        .any(|name| name.starts_with(&format!("talia__{library}__")))
                })
                .unwrap_or_else(|| format!("unknown name {n}"));
                return Err(e.span.error(message));
            }
        };
        self.model.source_types.insert(e.span.clone(), t);
        Ok(t)
    }

    pub(super) fn expr_prime(&mut self, e: &Expr) -> Result<Ty> {
        let ExprKind::Prime(n) = &e.kind else {
            unreachable!("expression dispatch")
        };
        let t = {
            if let Some(binding) = self.let_values.get(n).cloned() {
                let mut declarations = self.declarations.to_vec();
                declarations.push(Decl {
                    name: "$primed_let".into(),
                    name_span: e.span.clone(),
                    type_parameters: Vec::new(),
                    kind: DeclKind::Property(
                        "invariant".into(),
                        Block {
                            bindings: vec![(n.clone(), binding)],
                            value: e.clone(),
                            span: e.span.clone(),
                        },
                    ),
                    span: e.span.clone(),
                    public: false,
                    expectations: Vec::new(),
                    allowances: Vec::new(),
                    env: false,
                    synthetic_eval: false,
                    process: None,
                });
                let error = canonicalize_property_primes(&mut declarations)
                    .expect_err("a primed let value is rejected during canonicalization");
                return Err(error);
            }
            if self.in_function_body() {
                return Err(e.span.error(self.function_prime_message()));
            }
            match self.prime_context {
                    PrimeContext::Reach => return Err(e.span.error(format!(
                        "reach checks states, not steps; a property about a step is an invariant: invariant r {{ {n}' > {n} }}"
                    ))),
                    PrimeContext::Temporal => {
                        return Err(e.span.error(TEMPORAL_STEP_PLACEMENT));
                    }
                    PrimeContext::Forbidden => {
                        return Err(e
                            .span
                            .error("primed state values may be read only inside next or an invariant"));
                    }
                    PrimeContext::Next
                    | PrimeContext::StepInvariant
                    | PrimeContext::TemporalStep => {}
                }
            let Some(index) = self.indices.get(n).copied() else {
                return Err(e.span.error(format!("unknown state {n}")));
            };
            match self.declarations[index].kind {
                DeclKind::State { .. } | DeclKind::Derived(_) => {}
                DeclKind::Param(_) => {
                    return Err(e.span.error(format!(
                        "{n} is a parameter; it has no value after the step"
                    )));
                }
                DeclKind::Const(..) => {
                    return Err(e
                        .span
                        .error(format!("{n} is a constant; it has no value after the step")));
                }
                _ => return Err(e.span.error(format!("{n}' is not a state value"))),
            }
            self.model.globals[n]
        };
        self.model.source_types.insert(e.span.clone(), t);
        Ok(t)
    }

    pub(super) fn expr_after(&mut self, e: &Expr, env: &Env, temporal: bool) -> Result<Ty> {
        let ExprKind::After(value) = &e.kind else {
            unreachable!("expression dispatch")
        };
        let t = {
            if expr_reads_after(value) {
                let written = format!("{}'", authored_key(value));
                let once = authored_key(value).trim_end_matches('\'').to_string();
                return Err(e.span.error(format!(
                    "{written} has two primes; a property reads one step, so write {once}'"
                )));
            }
            if self.in_function_body() {
                return Err(e.span.error(self.function_prime_message()));
            }
            if let ExprKind::Call(function, arguments) = &value.kind
                && arguments
                    .iter()
                    .all(|argument| crate::modules::lifted_index(&function.span, &argument.span))
                && let ExprKind::Name(name) = &function.kind
            {
                return Err(e.span.error(format!(
                        "{name}() has no arguments, so it is not primed; declare derived {name} = ... and write {name}'"
                    )));
            }
            if let ExprKind::Name(name) = &value.kind
                && let Some(index) = self.indices.get(name).copied()
            {
                match self.declarations[index].kind {
                    DeclKind::Param(_) => {
                        return Err(e.span.error(format!(
                            "{name} is a parameter; it has no value after the step"
                        )));
                    }
                    DeclKind::Const(..) => {
                        return Err(e.span.error(format!(
                            "{name} is a constant; it has no value after the step"
                        )));
                    }
                    _ => {}
                }
            }
            match self.prime_context {
                    PrimeContext::StepInvariant | PrimeContext::TemporalStep => {
                        self.expr(value, env, temporal)?
                    }
                    PrimeContext::Next => {
                        return Err(e.span.error(
                            "a prime may follow a call or parenthesized expression only in a property; next reads the pre-state, so name the value with let",
                        ));
                    }
                    PrimeContext::Reach => return Err(e.span.error(
                        "reach checks states, not steps; a property about a step is an invariant: invariant r { x' > x }",
                    )),
                    PrimeContext::Temporal => return Err(e.span.error(TEMPORAL_STEP_PLACEMENT)),
                    PrimeContext::Forbidden => return Err(e.span.error(
                        "primed expressions may be read only in an invariant",
                    )),
                }
        };
        self.model.source_types.insert(e.span.clone(), t);
        Ok(t)
    }
}
