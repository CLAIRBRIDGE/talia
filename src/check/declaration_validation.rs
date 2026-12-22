use super::*;

impl Checker<'_> {
    pub(super) fn validate_required_declarations(&mut self, decls: &[Decl]) -> Result<()> {
        if !self.indices.contains_key("init") || !self.indices.contains_key("step") {
            return Err(pipeline::input_span(decls)
                .error("the input bundle requires one init and one step"));
        }
        if !decls
            .iter()
            .any(|d| matches!(d.kind, DeclKind::State { .. }))
        {
            return Err(pipeline::input_span(decls).error("the model must declare state"));
        }
        Ok(())
    }
    pub(super) fn validate_inferred_types(&mut self, decls: &[Decl]) -> Result<()> {
        self.resolve_deferred()?;
        self.model.types.compress_links();
        for (ty, span, owner, constructor) in &self.parameterized_constructor_uses {
            if !self.model.types.complete(*ty)
                && self.model.records[owner]
                    .constructor_fields(constructor)
                    .is_some_and(|fields| fields.is_empty())
            {
                return Err(span.error(format!(
                    "cannot tell which {owner} this {constructor} is; use it where the type is declared, such as a typed state, parameter or fn result"
                )));
            }
        }
        for (ty, span) in &self.unreachable_uses {
            if !self.model.types.complete(*ty) {
                return Err(span.error(
                    "unreachable takes the type of its place, and the type here is not known; use it where a type is fixed, such as a state value, a fn result or an operand of a typed value",
                ));
            }
        }
        for (name, ty, span) in std::mem::take(&mut self.ordered_types) {
            if matches!(self.model.types.get(ty), Type::Var) {
                return Err(span.error(format!(
                    "{name} needs an order on its element type, and the element type is not known here; give the collection a type, for example with a typed const"
                )));
            }
            self.require_value_order(&name, ty, &span)?;
        }
        for d in decls {
            if matches!(d.kind, DeclKind::State { .. })
                && self
                    .model
                    .types
                    .contains_function(self.model.globals[&d.name])
            {
                return Err(d.span.error("function values cannot be stored in state"));
            }
            if matches!(d.kind, DeclKind::Const(..) | DeclKind::Derived(_))
                && self
                    .model
                    .types
                    .contains_function(self.model.globals[&d.name])
            {
                return Err(d
                    .span
                    .error("function values can only be passed as function arguments"));
            }
            if let DeclKind::Fn(function) = &d.kind {
                let Type::Function(parameters, result) =
                    self.model.types.get(self.model.globals[&d.name])
                else {
                    unreachable!()
                };
                if self.model.types.contains_function(*result) {
                    return Err(function
                        .body
                        .span
                        .error("function values cannot be returned"));
                }
                for (parameter, ty) in function.parameters.iter().zip(parameters) {
                    if let Some(container) = self.model.types.function_container(*ty) {
                        return Err(parameter
                            .span
                            .error(format!("function values cannot be stored in a {container}")));
                    }
                }
            }
        }
        for d in decls {
            if matches!(
                d.kind,
                DeclKind::Param(_)
                    | DeclKind::Const(..)
                    | DeclKind::Derived(_)
                    | DeclKind::State { .. }
                    | DeclKind::Fn(..)
                    | DeclKind::Action(..)
                    | DeclKind::Update(..)
                    | DeclKind::Branch(..)
            ) && !self.model.types.complete(self.model.globals[&d.name])
            {
                return Err(d.span.error(format!("cannot infer a complete type for {}; add an annotation or constrain its model uses",d.name)));
            }
        }
        for d in decls {
            if matches!(d.kind, DeclKind::State { .. })
                && !self.complete_type(self.model.globals[&d.name], &mut BTreeSet::new())
            {
                return Err(d.span.error(format!(
                    "cannot infer complete record field types for {}; add field annotations or constrain its model uses",
                    d.name
                )));
            }
        }
        self.validate_recursive_types(decls)
    }
    pub(super) fn validate_scenarios(&mut self, decls: &[Decl]) -> Result<()> {
        let parameters = decls
            .iter()
            .filter(|p| matches!(p.kind, DeclKind::Param(_)))
            .collect::<Vec<_>>();
        for d in decls {
            if let DeclKind::Scenario { values, .. } = &d.kind {
                let supplied = values.iter().map(|(name, _)| name).collect::<BTreeSet<_>>();
                for p in &parameters {
                    if !supplied.contains(&p.name) {
                        return Err(d
                            .span
                            .error(format!("missing required parameter {}", p.name)));
                    }
                }
                for (name, value) in values {
                    self.scenario_value(value)?;
                    let t = self.expr(value, &Env::new(), false)?;
                    self.model
                        .types
                        .unify(self.model.globals[name], t, &value.span)?;
                }
            }
        }
        Ok(())
    }
    pub(super) fn validate_annotations_and_cases(&mut self, decls: &[Decl]) -> Result<()> {
        self.annotations(decls)?;
        self.refresh_shared_fields();
        for (t, patterns, span) in &self.cases {
            let expected = match self.model.types.get(*t) {
                Type::Bool => vec!["True".into(), "False".into()],
                Type::Enum(n) => self.model.enums[n].clone(),
                Type::Record(n) | Type::Parameterized(n, _) => {
                    self.model.records[n].constructors.keys().cloned().collect()
                }
                _ if patterns == &["_"] => vec![],
                _ => {
                    return Err(
                        span.error("a case pattern is an enum constructor, True, False or _")
                    );
                }
            };
            if !patterns.iter().any(|p| p == "_") {
                let missing: Vec<_> = expected
                    .into_iter()
                    .filter(|v| !patterns.contains(v))
                    .collect();
                if !missing.is_empty() {
                    return Err(span.error(format!(
                        "non-exhaustive case; missing {}",
                        missing.join(", ")
                    )));
                }
            }
        }
        Ok(())
    }
}
