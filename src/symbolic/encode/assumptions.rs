use super::*;

impl Encoder<'_> {
    pub(super) fn assumption_error(
        &mut self,
        solver: &mut SmtSolver,
    ) -> Result<Option<String>, String> {
        let start = self.errors.len();
        let mut environment = self.base_environment();
        let assumptions = self
            .model
            .definitions
            .iter()
            .filter_map(|definition| match definition.kind {
                DefinitionKind::Assume(expression) => Some((definition.symbol, expression)),
                _ => None,
            })
            .collect::<Vec<_>>();
        for (symbol, expression) in assumptions {
            let name = self.model.symbol(symbol).source_name.clone();
            let levels = self.checked.names.instance_assumption_indices(&name);
            self.assumption_sites(&name, expression, levels, &mut Vec::new(), &mut environment)?;
        }
        self.declare_pending(solver)?;
        let sites = self.errors.split_off(start);
        self.reachable_error(solver, &sites)
    }

    fn assumption_sites(
        &mut self,
        name: &str,
        expression: ExprId,
        levels: usize,
        values: &mut Vec<String>,
        environment: &mut Environment,
    ) -> Result<(), String> {
        if levels > 0
            && let ExprKind::Quant {
                universal: true,
                binder,
                domain,
                value,
            } = self.model.expression(expression).kind
            && let Ok(Constant::Set(_, items)) = self.constant(domain, &mut HashMap::new())
        {
            let ty = self.model.symbol(binder).ty.clone().expect("binder type");
            let saved = environment[binder.0].clone();
            for item in items {
                let text = constant_term(&item, self.model)?;
                environment[binder.0] = Some(Term {
                    text,
                    ty: ty.clone(),
                });
                values.push(self.constant_text(&item));
                let result = self.assumption_sites(name, value, levels - 1, values, environment);
                values.pop();
                if result.is_err() {
                    environment[binder.0] = saved;
                    return result;
                }
            }
            environment[binder.0] = saved;
            return Ok(());
        }
        let term = self.expr(expression, 0, environment, "true")?;
        let note = self
            .checked
            .names
            .instance_assumption_note(name, values)
            .unwrap_or_default();
        self.errors.push(ErrorSite {
            condition: format!("(not {})", term.text),
            span: self.model.expression(expression).origin.clone(),
            message: format!("assumption is false{note}"),
        });
        Ok(())
    }

    fn constant_text(&self, value: &Constant) -> String {
        match value {
            Constant::Int(value) => value.clone(),
            Constant::Bool(value) => if *value { "True" } else { "False" }.into(),
            Constant::Enum(_, variant) => self.checked.names.display(variant).to_string(),
            other => constant_term(other, self.model).unwrap_or_else(|error| error),
        }
    }
}
