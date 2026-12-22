use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_values(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Literal(Literal::Int(value)) => Term {
                text: decimal_to_smt(
                    &decimal(value).map_err(|message| located(&expression.origin, &message))?,
                ),
                ty,
            },
            ExprKind::Literal(Literal::Bool(value)) => Term {
                text: value.to_string(),
                ty,
            },
            ExprKind::Literal(Literal::Enum { owner, variant }) => Term {
                text: enum_value(*owner, variant),
                ty,
            },
            ExprKind::Literal(Literal::String(_)) => return self.unsupported(id, "strings"),
            ExprKind::Name(symbol) => {
                if let Some(index) = self.state_indices[symbol.0] {
                    let state = self.model.states[index];
                    Term {
                        text: state_name(state, depth),
                        ty,
                    }
                } else if let Some(value) = &environment[symbol.0] {
                    value.clone()
                } else {
                    let definition = self.definitions[symbol.0].ok_or_else(|| {
                        located(&expression.origin, "value has no symbolic binding")
                    })?;
                    match definition {
                        DefinitionKind::Value(value) | DefinitionKind::Reach(value) => {
                            self.expr(*value, depth, environment, active)?
                        }
                        DefinitionKind::Enum(variants) => {
                            let value = Constant::Set(
                                std::sync::Arc::new(ValueType::Enum(*symbol)),
                                variants
                                    .iter()
                                    .map(|variant| Constant::Enum(*symbol, variant.clone()))
                                    .collect(),
                            );
                            Term {
                                text: constant_term(&value, self.model)?,
                                ty,
                            }
                        }
                        _ => return self.unsupported(id, "this value definition"),
                    }
                }
            }
            ExprKind::Prime(symbol) => {
                let Some(index) = self.state_indices[symbol.0] else {
                    return self.unsupported(id, "a primed non-state value");
                };
                let state = self.model.states[index];
                Term {
                    text: state_name(state, depth + 1),
                    ty,
                }
            }
            ExprKind::After(value) => self.expr(*value, depth + 1, environment, active)?,
            ExprKind::Unary(operator, value) => {
                let observation_start = self.observations.len();
                let value_id = *value;
                let value = self.expr(value_id, depth, environment, active)?;
                if *operator == Unary::Neg
                    && matches!(
                        &self.model.expression(value_id).kind,
                        ExprKind::Literal(Literal::Int(_))
                    )
                {
                    self.observations.truncate(observation_start);
                }
                match operator {
                    Unary::Not => Term {
                        text: format!("(not {})", value.text),
                        ty,
                    },
                    Unary::Neg => Term {
                        text: format!("(- {})", value.text),
                        ty,
                    },
                    Unary::Always | Unary::Eventually => {
                        return self.unsupported(id, "temporal expressions");
                    }
                }
            }
            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }
}
