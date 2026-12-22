use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_binary(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Binary(Binary::And, _, _) => {
                self.boolean_chain(id, Binary::And, depth, environment, active)?
            }
            ExprKind::Binary(Binary::Or, _, _) => {
                self.boolean_chain(id, Binary::Or, depth, environment, active)?
            }
            ExprKind::Binary(operator, left, right) if *operator == Binary::Implies => {
                let left = self.expr(*left, depth, environment, active)?;
                let right_active = and(&[active.into(), left.text.clone()]);
                let right = self.expr(*right, depth, environment, &right_active)?;
                Term {
                    text: format!("(=> {} {})", left.text, right.text),
                    ty,
                }
            }
            ExprKind::Binary(Binary::Range, _, _) => {
                let items = self.domain(id, depth, environment, active)?;
                Term {
                    text: set_term(&ty, &items)?,
                    ty,
                }
            }
            ExprKind::Binary(Binary::Add, left, right)
                if matches!(
                    &self.model.expression(*right).kind,
                    ExprKind::Literal(Literal::Int(value)) if value == "0"
                ) =>
            {
                self.expr(*left, depth, environment, active)?
            }
            ExprKind::Binary(Binary::Add, left, right)
                if matches!(
                    &self.model.expression(*left).kind,
                    ExprKind::Literal(Literal::Int(value)) if value == "0"
                ) =>
            {
                self.expr(*right, depth, environment, active)?
            }
            ExprKind::Binary(operator, left, right) => {
                let (left_id, right_id) = (*left, *right);
                let left = self.expr(left_id, depth, environment, active)?;
                let right = self.expr(right_id, depth, environment, active)?;
                if matches!(operator, Binary::Equal | Binary::NotEqual) {
                    let keys = matches!(left.ty, ValueType::Map(..))
                        .then(|| {
                            self.known_map_keys(left_id)
                                .or_else(|| self.known_map_keys(right_id))
                        })
                        .flatten();
                    let exact = (self.finite_nested_keys && key_slots::nested_map(&left.ty))
                        .then(|| {
                            self.authored_map_keys(left_id, 32)
                                .or_else(|| self.authored_map_keys(right_id, 32))
                        })
                        .flatten();
                    let slots = self
                        .comparable_slots(&left.ty, &left.text)
                        .or_else(|| self.comparable_slots(&right.ty, &right.text));
                    let mut refinement = self.declared_refinement(left_id);
                    if matches!(refinement, core::Refinement::None) {
                        refinement = self.declared_refinement(right_id);
                    }
                    let (map_ty, l, r) = (&left.ty, &left.text, &right.text);
                    let equality = if let Some(slots) = slots {
                        self.compare_slots(map_ty, &refinement, l, r, slots)?
                    } else if let Some(exact) = exact {
                        self.equal_with_exact_keys(map_ty, &refinement, l, r, &exact)?
                    } else {
                        self.equal_with_keys(map_ty, &refinement, l, r, keys.as_deref())?
                    };
                    return Ok(Term {
                        text: if *operator == Binary::NotEqual {
                            format!("(not {equality})")
                        } else {
                            equality
                        },
                        ty,
                    });
                }
                if *operator == Binary::Pow {
                    let Some(exponent) = self.bound(right_id, environment, active)? else {
                        return Ok(Term {
                            text: "1".into(),
                            ty,
                        });
                    };
                    if exponent < 0 {
                        self.errors.push(ErrorSite {
                            condition: active.into(),
                            span: expression.origin.clone(),
                            message: "power requires a non-negative exponent".into(),
                        });
                        return Ok(Term {
                            text: "1".into(),
                            ty,
                        });
                    }
                    if exponent == 0 {
                        self.errors.push(ErrorSite {
                            condition: and(&[active.into(), format!("(= {} 0)", left.text)]),
                            span: expression.origin.clone(),
                            message: "0 ^ 0 is undefined".into(),
                        });
                    }
                    return Ok(Term {
                        text: smt_power(&left.text, exponent as u64),
                        ty,
                    });
                }
                let operator = match operator {
                    Binary::Add => "+",
                    Binary::Sub => "-",
                    Binary::Mul => "*",
                    Binary::Div => "div",
                    Binary::Mod => "mod",
                    Binary::Less => "<",
                    Binary::Greater => ">",
                    Binary::LessEqual => "<=",
                    Binary::GreaterEqual => ">=",
                    Binary::Equal | Binary::Equivalent => "=",
                    Binary::NotEqual => "distinct",
                    Binary::Pow | Binary::And | Binary::Or | Binary::Implies | Binary::Range => {
                        unreachable!()
                    }
                };
                if matches!(operator, "div" | "mod") {
                    self.errors.push(ErrorSite {
                        condition: and(&[active.into(), format!("(<= {} 0)", right.text)]),
                        span: expression.origin.clone(),
                        message: if operator == "div" {
                            "division requires a positive divisor"
                        } else {
                            "modulo requires a positive divisor"
                        }
                        .into(),
                    });
                }
                Term {
                    text: format!("({operator} {} {})", left.text, right.text),
                    ty,
                }
            }
            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }
}
