use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn capture_outside_tlc_warning(
        &mut self,
        solver: &mut SmtSolver,
    ) -> Result<(), String> {
        let observations = std::mem::take(&mut self.observations);
        if self.warning.is_some() {
            return Ok(());
        }
        if observations.is_empty() {
            return Ok(());
        }
        solver.push()?;
        solver.assert(&or(&observations
            .iter()
            .map(|observation| observation.condition.clone())
            .collect::<Vec<_>>()))?;
        let any = solver.check_sat()?;
        solver.pop()?;
        match any {
            Sat::Sat => {}
            Sat::Unsat => return Ok(()),
            Sat::Unknown(reason) => return Err(solver.limit_message(&reason)),
        }
        for observation in observations {
            solver.push()?;
            solver.assert(&observation.condition)?;
            let status = solver.check_sat()?;
            match status {
                Sat::Sat => {
                    let value = solver
                        .get_values(std::slice::from_ref(&observation.term))?
                        .into_iter()
                        .next()
                        .ok_or("Z3 omitted an observed integer value")?
                        .1;
                    solver.pop()?;
                    self.warning = Some(outside_tlc_range_warning(
                        observation.span,
                        smt_decimal(&value)?,
                    ));
                    return Ok(());
                }
                Sat::Unknown(reason) => {
                    solver.pop()?;
                    return Err(solver.limit_message(&reason));
                }
                Sat::Unsat => {}
            }
            solver.pop()?;
        }
        Ok(())
    }
}

pub(super) fn first_model_warning(
    model: &core::Model,
    checked: &Checked,
    scenario: &str,
) -> Option<trace::Warning> {
    let negated = model
        .expressions
        .iter()
        .filter_map(|expression| match expression.kind {
            ExprKind::Unary(Unary::Neg, value) => Some(value),
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    for (index, expression) in model.expressions.iter().enumerate() {
        let value = match &expression.kind {
            ExprKind::Literal(Literal::Int(value)) if !negated.contains(&ExprId(index)) => {
                decimal(value).ok()
            }
            ExprKind::Unary(Unary::Neg, value) => {
                let ExprKind::Literal(Literal::Int(value)) = &model.expression(*value).kind else {
                    continue;
                };
                decimal(value).ok().map(|value| negate_decimal(&value))
            }
            _ => None,
        };
        if let Some(value) = value
            && outside_tlc_decimal(&value)
        {
            return Some(outside_tlc_range_warning(expression.origin.clone(), value));
        }
    }

    fn scenario_integer(expression: &crate::ast::Expr) -> Option<(Span, String)> {
        match &expression.kind {
            AstExprKind::Int(value) => decimal(value).ok().and_then(|value| {
                outside_tlc_decimal(&value).then(|| (expression.span.clone(), value))
            }),
            AstExprKind::Unary(operator, value) if operator == "-" => {
                let AstExprKind::Int(value) = &value.kind else {
                    return None;
                };
                decimal(value).ok().and_then(|value| {
                    let value = negate_decimal(&value);
                    outside_tlc_decimal(&value).then(|| (expression.span.clone(), value))
                })
            }
            AstExprKind::Call(_, values) => values.iter().find_map(scenario_integer),
            AstExprKind::Record { copy, fields, .. } => {
                copy.as_deref().and_then(scenario_integer).or_else(|| {
                    fields
                        .iter()
                        .find_map(|(_, value, _)| scenario_integer(value))
                })
            }
            _ => None,
        }
    }
    let declaration = checked.declarations.iter().find(|declaration| {
        declaration.name == scenario && matches!(declaration.kind, DeclKind::Scenario { .. })
    });
    if let Some(declaration) = declaration {
        let DeclKind::Scenario { values, .. } = &declaration.kind else {
            unreachable!()
        };
        for (_, expression) in values {
            if let Some((source, value)) = scenario_integer(expression) {
                return Some(outside_tlc_range_warning(source, value));
            }
        }
    }
    None
}

pub(super) fn outside_tlc_range_warning(source: Span, value: String) -> trace::Warning {
    trace::Warning {
        kind: trace::WarningKind::OutsideTlcRange,
        message: "values exceed TLC's 32-bit range; TLC cannot cross-check this model".into(),
        source,
        value: Some(trace::Value::Int(value)),
        places: Vec::new(),
        trace: None,
    }
}
