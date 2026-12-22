use super::*;

impl Rewriter<'_> {
    pub(super) fn mapped_enabled(&mut self, expression: &mut Expr) -> Result<bool> {
        let (lift, environment) = (self.lift, self.environment);
        if lift.enabled.is_empty()
            && environment
                .instances
                .values()
                .all(|reference| reference.enabled.is_empty())
        {
            return Ok(false);
        }
        let ExprKind::Call(callee, arguments) = &expression.kind else {
            return Ok(false);
        };
        if !matches!(&callee.kind, ExprKind::Name(name) if name == "$enabled") {
            return Ok(false);
        }
        let [target] = arguments.as_slice() else {
            return Ok(false);
        };
        let mut target = target.clone();
        if self.expr(&mut target).is_err() {
            return Ok(false);
        }
        let ExprKind::Call(action, passed) = &target.unparenthesized().kind else {
            return Ok(false);
        };
        let ExprKind::Name(action) = &action.kind else {
            return Ok(false);
        };
        let Some(guard) = lift.enabled.get(action).or_else(|| {
            environment
                .instances
                .values()
                .find_map(|reference| reference.enabled.get(action))
        }) else {
            return Ok(false);
        };
        if let Some(refusal) = &guard.plain {
            return Err(expression.span.error(refusal.enabled_error(&guard.display)));
        }
        if passed.len() != guard.parameters.len() + usize::from(guard.indexed) {
            return Err(expression.span.error(format!(
                "enabled {0} needs arguments; write enabled {0}({1}) for one instance",
                guard.display,
                guard.parameters.join(", ")
            )));
        }
        let callee = Expr {
            kind: ExprKind::Name(guard.guard.clone()),
            span: callee.span.generated("mapped-enabled"),
        };
        expression.kind = ExprKind::Call(Box::new(callee), passed.clone());
        Ok(true)
    }
}
