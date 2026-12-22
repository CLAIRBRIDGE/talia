use super::*;

pub(crate) fn step_names(
    declarations: &[Decl],
    names: &crate::modules::NameTable,
) -> BTreeSet<String> {
    let mut steps = declarations
        .iter()
        .filter(|declaration| {
            matches!(
                declaration.kind,
                DeclKind::Action(..) | DeclKind::Branch(..)
            ) || names.is_action_predicate(&declaration.name)
        })
        .map(|declaration| declaration.name.clone())
        .collect::<BTreeSet<_>>();
    loop {
        let known = steps.iter().map(String::as_str).collect::<BTreeSet<_>>();
        let found = declarations
            .iter()
            .filter(|declaration| !known.contains(declaration.name.as_str()))
            .filter(|declaration| match &declaration.kind {
                DeclKind::Property(kind, body) => {
                    kind == "invariant"
                        && (block_reads_after(body)
                            || block_reads_action_outside_enabled(body, &known))
                }
                _ => false,
            })
            .map(|declaration| declaration.name.clone())
            .collect::<Vec<_>>();
        if found.is_empty() {
            return steps;
        }
        steps.extend(found);
    }
}

impl Checker<'_> {
    pub(super) fn step_name_read(&self, name: &str, span: &Span) -> Result<()> {
        if !self.step_names.contains(name)
            || self.indices.get(name).is_some_and(|index| {
                matches!(
                    self.declarations[*index].kind,
                    DeclKind::Action(..) | DeclKind::Branch(..)
                )
            })
        {
            return Ok(());
        }
        let in_function = self.in_function_body();
        if self.prime_context.reads_steps() && !in_function {
            return Ok(());
        }
        Err(span.error(match self.prime_context {
            _ if in_function => format!(
                "{name} is a step invariant, and a fn cannot read the state after the step; read {name} in an invariant"
            ),
            PrimeContext::Reach => format!(
                "reach checks states, not steps; {name} is a step invariant, so a property that reads it is an invariant"
            ),
            PrimeContext::Temporal => TEMPORAL_STEP_PLACEMENT.to_string(),
            _ => format!(
                "{name} is a step invariant: it reads the state after the step, so only an invariant or an action constraint can read it"
            ),
        }))
    }

    pub(super) fn bare_action_read(&self, name: &str, e: &Expr, callee: &Expr) -> Result<()> {
        let ExprKind::Call(_, args) = &e.kind else {
            return Ok(());
        };
        let bare = crate::modules::bare_read_callee(&callee.span);
        let parameters = match self
            .indices
            .get(name)
            .map(|index| &self.declarations[*index].kind)
        {
            Some(DeclKind::Action(parameters, _) | DeclKind::Branch(parameters, _)) if bare => {
                parameters.len()
            }
            Some(DeclKind::Fn(function))
                if self.model.names.is_action_predicate(name)
                    && self.model.names.action_path(name).is_some() =>
            {
                function.parameters.len()
            }
            _ => return Ok(()),
        };
        if self.prime_context == PrimeContext::Temporal {
            return Err(e.span.error(TEMPORAL_STEP_PLACEMENT));
        }
        if !self.prime_context.reads_steps() {
            return Err(e.span.error(if self.synthetic_eval {
                format!("{name} cannot be used as a value here")
            } else {
                "actions cannot be used as values; use the action in step, or test it in a step invariant".into()
            }));
        }
        if bare && parameters != args.len() {
            return Err(e
                .span
                .error(if self.prime_context == PrimeContext::TemporalStep {
                    format!("action {name} needs arguments in this temporal property")
                } else {
                    format!("action {name} needs arguments in this step invariant")
                }));
        }
        Ok(())
    }
}
