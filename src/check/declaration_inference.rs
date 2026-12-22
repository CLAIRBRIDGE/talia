use super::*;

impl Checker<'_> {
    pub(super) fn infer_function_signatures(&mut self, decls: &[Decl]) -> Result<()> {
        for d in decls {
            let DeclKind::Fn(function) = &d.kind else {
                continue;
            };
            let mut ordered = Vec::new();
            for parameter in &function.parameters {
                if let Some(annotation) = &parameter.annotation {
                    collect_type_variables(annotation, &mut ordered);
                }
            }
            let parameter_variables = ordered
                .iter()
                .map(|(name, _)| name.clone())
                .collect::<BTreeSet<_>>();
            let result_only_generics = d.name == "talia__bags__empty";
            if let Some(result) = &function.result {
                let mut result_variables = Vec::new();
                collect_type_variables(result, &mut result_variables);
                if let Some((name, span)) = result_variables
                    .iter()
                    .find(|(name, _)| !parameter_variables.contains(name))
                    && !result_only_generics
                {
                    return Err(span.error(format!(
                        "type variable {name} in the return type must appear in a parameter"
                    )));
                }
                if result_only_generics {
                    ordered.extend(result_variables);
                }
            }
            let variables = ordered
                .iter()
                .map(|(name, _)| name.clone())
                .collect::<BTreeSet<_>>();
            let Type::Function(parameters, result) =
                self.model.types.get(self.model.globals[&d.name]).clone()
            else {
                unreachable!("function declaration has a function type")
            };
            for (parameter, ty) in function.parameters.iter().zip(parameters) {
                if let Some(annotation) = &parameter.annotation {
                    let annotated = self.annotation_with_generics(annotation, &variables)?;
                    self.model
                        .types
                        .unify_found_first(ty, annotated, &annotation.span)?;
                }
            }
            if let Some(annotation) = &function.result {
                let annotated = self.annotation_with_generics(annotation, &variables)?;
                self.model
                    .types
                    .unify_found_first(result, annotated, &annotation.span)?;
            }
            let mut seen = BTreeSet::new();
            ordered.retain(|(name, _)| seen.insert(name.clone()));
            if !ordered.is_empty() {
                self.model.generic_functions.insert(
                    d.name.clone(),
                    ordered.into_iter().map(|(name, _)| name).collect(),
                );
            }
        }
        Ok(())
    }
    pub(super) fn infer_state_annotations(&mut self, decls: &[Decl]) -> Result<()> {
        for d in decls {
            let t = self.model.globals[&d.name];
            match &d.kind {
                DeclKind::Param(Some(a)) => {
                    let at = self.annotation(a)?;
                    self.model.types.unify_found_first(t, at, &d.span)?;
                }
                DeclKind::State { domain, annotation } => {
                    if let Some(domain) = domain {
                        let dt = self.expr(domain, &Env::new(), false)?;
                        let k = self.model.types.fresh();
                        self.want(dt, Type::Set(k), &domain.span)?;
                        let v = self.model.types.fresh();
                        self.want(t, Type::Map(k, v), &d.span)?;
                        if let Some(a) = annotation {
                            let at = self.annotation(a)?;
                            self.model.types.unify_found_first(v, at, &a.span)?;
                        }
                    } else if let Some(a) = annotation {
                        let at = self.annotation(a)?;
                        self.model.types.unify_found_first(t, at, &a.span)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    pub(super) fn infer_declared_values(&mut self, decls: &[Decl]) -> Result<()> {
        for d in decls {
            let t = self.model.globals[&d.name];
            match &d.kind {
                DeclKind::Const(e, annotation) => {
                    let previous = self.synthetic_eval;
                    self.synthetic_eval = d.synthetic_eval;
                    let v = self.expr(e, &Env::new(), false);
                    self.synthetic_eval = previous;
                    let v = v?;
                    self.model.types.unify(t, v, &e.span)?;
                    if let Some(annotation) = annotation {
                        let annotated = self.annotation(annotation)?;
                        self.model
                            .types
                            .unify_found_first(t, annotated, &annotation.span)?;
                    }
                }
                DeclKind::Derived(e) => {
                    self.enabled_allowed = true;
                    let v = self.expr(e, &Env::new(), false);
                    self.enabled_allowed = false;
                    self.model.types.unify(t, v?, &e.span)?;
                }
                _ => {}
            }
        }
        Ok(())
    }
    pub(super) fn infer_declaration_bodies(&mut self, decls: &[Decl]) -> Result<()> {
        let step_names = self.step_names.clone();
        let action_names = step_names
            .iter()
            .map(String::as_str)
            .collect::<BTreeSet<_>>();
        let stepful_temporal = stepful_temporal_properties(decls, &action_names);
        for d in decls {
            let t = self.model.globals[&d.name];
            match &d.kind {
                DeclKind::Fn(function) => {
                    let variables = self
                        .model
                        .generic_functions
                        .get(&d.name)
                        .cloned()
                        .unwrap_or_default()
                        .into_iter()
                        .collect::<BTreeSet<_>>();
                    let env = self.arguments_with_generics(t, &function.parameters, &variables)?;
                    let r = match self.model.types.get(t) {
                        Type::Function(_, r) => *r,
                        _ => unreachable!(),
                    };
                    self.checking_function = Some(d.name.clone());
                    let previous_prime_context = self.prime_context;
                    if self.model.names.is_action_predicate(&d.name) {
                        self.prime_context = PrimeContext::StepInvariant;
                    } else if self.model.names.is_reach_function(&d.name) {
                        self.prime_context = PrimeContext::Reach;
                    } else if self.model.names.is_indexed_temporal_function(&d.name) {
                        self.prime_context = PrimeContext::Temporal;
                    }
                    if let Some(requires) = &function.requires {
                        let condition = self.expr(requires, &env, false)?;
                        self.want(condition, Type::Bool, &requires.span)?;
                    }
                    if let Some(decreases) = &function.decreases {
                        let measure = self.expr(decreases, &env, false)?;
                        self.want(measure, Type::Int, &decreases.span)?;
                    }
                    self.enabled_allowed = true;
                    let result = self.block(
                        &function.body,
                        &env,
                        self.model.names.is_indexed_temporal_function(&d.name),
                    )?;
                    self.enabled_allowed = false;
                    self.prime_context = previous_prime_context;
                    self.checking_function = None;
                    self.model.types.unify(r, result, &function.body.span)?;
                    if let Some(a) = &function.result {
                        let rt = self.annotation_with_generics(a, &variables)?;
                        self.model.types.unify_found_first(r, rt, &a.span)?;
                    }
                    self.validate_recursion(&d.name, function)?;
                }
                DeclKind::Action(args, body) => {
                    let env = self.arguments(t, args)?;
                    self.checking_action = Some(d.name.clone());
                    self.enabled_allowed = true;
                    let result = self.body(body, &env, BodyKind::Action, &d.span);
                    self.enabled_allowed = false;
                    self.checking_action = None;
                    result?;
                }
                DeclKind::Update(args, body) => {
                    let env = self.arguments(t, args)?;
                    self.checking_action = Some(d.name.clone());
                    self.enabled_allowed = true;
                    let result = self.body(body, &env, BodyKind::Update, &d.span);
                    self.enabled_allowed = false;
                    self.checking_action = None;
                    result?;
                }
                DeclKind::Branch(args, body) => {
                    let env = self.arguments(t, args)?;
                    self.checking_action = Some(d.name.clone());
                    self.enabled_allowed = true;
                    let result = self.body(body, &env, BodyKind::Branch, &d.span);
                    self.enabled_allowed = false;
                    self.checking_action = None;
                    result?;
                }
                DeclKind::Step(body) => {
                    self.checking_action = Some(d.name.clone());
                    self.enabled_allowed = true;
                    let result = self.body(body, &Env::new(), BodyKind::Step, &d.span);
                    self.enabled_allowed = false;
                    self.checking_action = None;
                    result?;
                }
                DeclKind::Init(body) => self.init(body, &Env::new(), &d.span)?,
                DeclKind::Assume(b) => {
                    let x = self.block(b, &Env::new(), false)?;
                    self.want(x, Type::Bool, &b.span)?;
                }
                DeclKind::Spec {
                    alias,
                    body,
                    fairness: clauses,
                    constraints,
                    action_constraints,
                    view,
                    ..
                } => {
                    for fairness in validate_spec(body.as_ref(), alias.as_deref(), clauses)? {
                        self.fairness(fairness.target)?;
                        self.fairness_frame(&fairness)?;
                    }
                    for clause in constraints {
                        let Some(index) = self.indices.get(&clause.target.name).copied() else {
                            return Err(clause
                                .target
                                .span
                                .error(format!("unknown derived {}", clause.target.name)));
                        };
                        if !matches!(decls[index].kind, DeclKind::Derived(_)) {
                            return Err(clause.target.span.error(format!(
                                "constraint {} must name a derived value",
                                clause.target.name
                            )));
                        }
                        let ty = self.model.globals[&clause.target.name];
                        self.want(ty, Type::Bool, &clause.target.span)?;
                    }
                    if let Some(clause) = view {
                        let Some(index) = self.indices.get(&clause.target.name).copied() else {
                            return Err(clause
                                .target
                                .span
                                .error(format!("unknown derived {}", clause.target.name)));
                        };
                        if !matches!(decls[index].kind, DeclKind::Derived(_)) {
                            return Err(clause.target.span.error(format!(
                                "view {} must name a derived value",
                                clause.target.name
                            )));
                        }
                    }
                    let previous = self.prime_context;
                    self.prime_context = PrimeContext::StepInvariant;
                    for clause in action_constraints {
                        let ty = self.expr(&clause.value, &Env::new(), false)?;
                        self.want(ty, Type::Bool, &clause.value.span)?;
                    }
                    self.prime_context = previous;
                }
                DeclKind::Property(kind, b) => {
                    let previous = self.prime_context;
                    self.prime_context = match kind.as_str() {
                        "invariant"
                            if block_reads_after(b)
                                || block_reads_action_outside_enabled(b, &action_names) =>
                        {
                            PrimeContext::StepInvariant
                        }
                        "reach" => PrimeContext::Reach,
                        "temporal" => PrimeContext::Temporal,
                        _ => PrimeContext::Forbidden,
                    };
                    if kind == "temporal" {
                        validate_temporal_steps(b, &action_names, &stepful_temporal)?;
                    }
                    self.enabled_allowed = true;
                    let result = self.block(b, &Env::new(), kind == "temporal");
                    self.enabled_allowed = false;
                    self.prime_context = previous;
                    let x = result?;
                    self.want(x, Type::Bool, &b.span)?;
                }
                DeclKind::Scenario { spec, values } => {
                    if let Some(spec) = spec
                        && !self
                            .indices
                            .get(spec)
                            .is_some_and(|i| matches!(decls[*i].kind, DeclKind::Spec { .. }))
                    {
                        return Err(d.span.error(format!("unknown spec {spec}")));
                    }
                    let mut supplied = BTreeSet::new();
                    for (name, value) in values {
                        if !supplied.insert(name) {
                            return Err(value
                                .span
                                .error(format!("duplicate scenario input {name}")));
                        }
                        if !self
                            .indices
                            .get(name)
                            .is_some_and(|i| matches!(decls[*i].kind, DeclKind::Param(_)))
                        {
                            return Err(value.span.error(format!(
                                "scenario may bind only declared parameters: {name}"
                            )));
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}
