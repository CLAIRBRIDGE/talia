use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn expr_numbers(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        ty: ValueType,
    ) -> Result<Term, String> {
        let expression = self.model.expression(id);
        let term = match &expression.kind {
            ExprKind::Builtin(Builtin::Abs, arguments) => {
                let value = self.expr(arguments[0], depth, environment, active)?;
                Term {
                    text: format!(
                        "(ite (< {} 0) (- {}) {})",
                        value.text, value.text, value.text
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(builtin, arguments)
                if matches!(
                    builtin,
                    Builtin::Min | Builtin::Max | Builtin::Div | Builtin::Mod | Builtin::Pow
                ) =>
            {
                let left = self.expr(arguments[0], depth, environment, active)?;
                let right = self.expr(arguments[1], depth, environment, active)?;
                if *builtin == Builtin::Pow {
                    let Some(exponent) = self.bound(arguments[1], environment, active)? else {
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
                if matches!(builtin, Builtin::Div | Builtin::Mod) {
                    self.errors.push(ErrorSite {
                        condition: and(&[active.into(), format!("(<= {} 0)", right.text)]),
                        span: expression.origin.clone(),
                        message: if *builtin == Builtin::Div {
                            "division requires a positive divisor"
                        } else {
                            "modulo requires a positive divisor"
                        }
                        .into(),
                    });
                }
                let text = match builtin {
                    Builtin::Min => format!(
                        "(ite (<= {} {}) {} {})",
                        left.text, right.text, left.text, right.text
                    ),
                    Builtin::Max => format!(
                        "(ite (>= {} {}) {} {})",
                        left.text, right.text, left.text, right.text
                    ),
                    Builtin::Div => format!("(div {} {})", left.text, right.text),
                    Builtin::Mod => format!("(mod {} {})", left.text, right.text),
                    _ => unreachable!(),
                };
                Term { text, ty }
            }
            ExprKind::Builtin(builtin @ (Builtin::BitAnd | Builtin::BitXor), arguments) => {
                let left = self.expr(arguments[0], depth, environment, active)?;
                let right = self.expr(arguments[1], depth, environment, active)?;
                let operation = if *builtin == Builtin::BitAnd {
                    "bvand"
                } else {
                    "bvxor"
                };
                Term {
                    text: format!(
                        "(bv2int ({operation} ((_ int2bv 64) {}) ((_ int2bv 64) {})))",
                        left.text, right.text
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::IntDiv, arguments) => {
                let numerator = self.expr(arguments[0], depth, environment, active)?;
                let denominator = self.expr(arguments[1], depth, environment, active)?;
                Term {
                    text: format!("(div {} {})", numerator.text, denominator.text),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::CommonPowerOfTwo, arguments) => {
                let left = self.expr(arguments[0], depth, environment, active)?;
                let right = self.expr(arguments[1], depth, environment, active)?;
                let bits = format!(
                    "(bvor ((_ int2bv 64) {}) ((_ int2bv 64) {}))",
                    left.text, right.text
                );
                Term {
                    text: format!("(bv2int (bvand {bits} (bvneg {bits})))"),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::IsPowerOfTwo, arguments) => {
                let value = self.expr(arguments[0], depth, environment, active)?;
                let bits = format!("((_ int2bv 64) {})", value.text);
                Term {
                    text: format!(
                        "(and (> {} 0) (= (bvand {bits} (bvsub {bits} (_ bv1 64))) (_ bv0 64)))",
                        value.text
                    ),
                    ty,
                }
            }
            ExprKind::Builtin(Builtin::Range, _) => {
                let items = self.domain(id, depth, environment, active)?;
                Term {
                    text: set_term(&ty, &items)?,
                    ty,
                }
            }
            ExprKind::Builtin(_, _) => return self.unsupported(id, "this builtin"),
            _ => unreachable!("expression category dispatch"),
        };
        self.finish_expression(expression, term, active)
    }
}
