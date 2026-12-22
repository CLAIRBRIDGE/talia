use super::ast::Expr;
use super::infer::{IResult, Infer, Pending};
use super::types::Ty;
use super::{Place, Refusal};

impl<'m> Infer<'m> {
    pub(super) fn unary(&mut self, op: &str, a: &'m Expr, at: &Place) -> IResult<(Ty, u8)> {
        let (ty, level) = self.expr(a)?;
        Ok(match op {
            "~" => {
                self.unify(&ty, &Ty::Bool, at)?;
                (Ty::Bool, level)
            }
            "-" => {
                self.unify(&ty, &Ty::Int, at)?;
                (Ty::Int, level)
            }
            "SUBSET" => {
                let element = self.u.fresh();
                self.unify(&ty, &Ty::Set(Box::new(element.clone())), at)?;
                (Ty::Set(Box::new(Ty::Set(Box::new(element)))), level)
            }
            "UNION" => {
                let element = self.u.fresh();
                self.unify(
                    &ty,
                    &Ty::Set(Box::new(Ty::Set(Box::new(element.clone())))),
                    at,
                )?;
                (Ty::Set(Box::new(element)), level)
            }
            "DOMAIN" => {
                let result = self.u.fresh();
                self.pending.push(Pending::Domain {
                    f: ty,
                    result: result.clone(),
                    at: at.clone(),
                });
                (result, level)
            }
            _ => {
                return Err(Refusal::unsupported(
                    at.clone(),
                    &format!("the operator {op}"),
                ));
            }
        })
    }

    pub(super) fn binary(
        &mut self,
        op: &str,
        a: &'m Expr,
        b: &'m Expr,
        at: &Place,
    ) -> IResult<(Ty, u8)> {
        if op == "\\cup"
            && !self.model.tr2.is_empty()
            && let Some(result) = self.tr2_union(a, b, at)?
        {
            return Ok(result);
        }
        let (a_ty, l1) = self.expr(a)?;
        let (b_ty, l2) = self.expr(b)?;
        self.settle()?;
        let level = l1.max(l2);
        if op == "\\cup"
            && !self.nones.is_empty()
            && let Some(ty) = self.coerce_union(a, &a_ty, b, &b_ty)?
        {
            return Ok((ty, level));
        }
        let ty = match op {
            "=" | "#" if self.coerce_eq(a, &a_ty, b, &b_ty)? => Ty::Bool,
            "=" | "#" if self.coerce_sum_eq(a, &a_ty, b, &b_ty)? => Ty::Bool,
            "=" | "#" => {
                let heads = (self.u.head(&a_ty), self.u.head(&b_ty));
                if let (Ty::Map(..), Ty::Tuple(_) | Ty::Record(_))
                | (Ty::Tuple(_) | Ty::Record(_), Ty::Map(..)) = heads
                {
                    return Err(Refusal::unsupported(
                        at.clone(),
                        "a comparison of a function with a tuple or a record: Talia cannot compare a tuple, or a record, with a function; both sides must be the same kind",
                    ));
                }
                self.unify(&a_ty, &b_ty, at)?;
                Ty::Bool
            }
            "<" | ">" | "<=" | ">=" => {
                self.expect_int(a, &a_ty)?;
                self.expect_int(b, &b_ty)?;
                Ty::Bool
            }
            "+" | "-" | "*" | "\\div" | "%" | "^" => {
                self.expect_int(a, &a_ty)?;
                self.expect_int(b, &b_ty)?;
                Ty::Int
            }
            ".." => {
                self.expect_int(a, &a_ty)?;
                self.expect_int(b, &b_ty)?;
                Ty::Set(Box::new(Ty::Int))
            }
            "\\in" | "\\notin" if self.coerce_in(&a_ty, b, &b_ty)? => Ty::Bool,
            "\\in" | "\\notin" if self.coerce_in_deep(&a_ty, b)? => Ty::Bool,
            "\\in" | "\\notin" if self.coerce_sum_in(&a_ty, b, &b_ty) => Ty::Bool,
            "\\in" | "\\notin" => {
                let b_ty = self.read_as(b, &b_ty, "a set");
                self.unify(&b_ty, &Ty::Set(Box::new(a_ty)), at)?;
                Ty::Bool
            }
            "\\subseteq" | "\\subset" | "\\supseteq" | "\\supset" => {
                let a_ty = self.read_as(a, &a_ty, "a set");
                let b_ty = self.read_as(b, &b_ty, "a set");
                let element = self.u.fresh();
                self.unify(&a_ty, &Ty::Set(Box::new(element)), &a.at)?;
                self.unify(&a_ty, &b_ty, at)?;
                Ty::Bool
            }
            "\\cup" | "\\cap" | "\\" => {
                let a_ty = self.read_as(a, &a_ty, "a set");
                let b_ty = self.read_as(b, &b_ty, "a set");
                let element = self.u.fresh();
                self.unify(&a_ty, &Ty::Set(Box::new(element)), &a.at)?;
                self.unify(&a_ty, &b_ty, at)?;
                a_ty
            }
            "=>" | "<=>" => {
                self.unify(&a_ty, &Ty::Bool, &a.at)?;
                self.unify(&b_ty, &Ty::Bool, &b.at)?;
                Ty::Bool
            }
            "~>" => {
                self.unify(&a_ty, &Ty::Bool, &a.at)?;
                self.unify(&b_ty, &Ty::Bool, &b.at)?;
                return Ok((Ty::Bool, 3));
            }
            "\\o" => {
                if matches!(self.u.head(&a_ty), Ty::Str) || matches!(self.u.head(&b_ty), Ty::Str) {
                    return Err(Refusal::unsupported(
                        at.clone(),
                        "string concatenation (census STR2)",
                    ));
                }
                let element = self.u.fresh();
                self.unify(&a_ty, &Ty::Seq(Box::new(element)), &a.at)?;
                self.unify(&a_ty, &b_ty, at)?;
                a_ty
            }
            ":>" => Ty::Map(Box::new(a_ty), Box::new(b_ty)),
            "@@" => {
                let a_ty = self.read_as(a, &a_ty, "a function");
                let b_ty = self.read_as(b, &b_ty, "a function");
                let (key, value) = (self.u.fresh(), self.u.fresh());
                self.unify(&a_ty, &Ty::Map(Box::new(key), Box::new(value)), &a.at)?;
                self.unify(&a_ty, &b_ty, at)?;
                a_ty
            }
            other => {
                let construct = if self.model.defs.contains_key(other) {
                    "a user-defined operator symbol (census OP11)".to_string()
                } else {
                    format!("the operator {other}")
                };
                return Err(Refusal::unsupported(at.clone(), &construct));
            }
        };
        Ok((ty, level))
    }

    pub(super) fn builtin(
        &mut self,
        name: &str,
        args: &'m [Expr],
        at: &Place,
    ) -> IResult<(Ty, u8)> {
        if name == "SelectSeq" {
            return self.select_seq(args, at);
        }
        let mut tys = Vec::new();
        let mut level = 0;
        for arg in args {
            let (ty, arg_level) = self.expr(arg)?;
            tys.push(ty);
            level = level.max(arg_level);
        }
        let arity = |count: usize| -> IResult<()> {
            if args.len() == count {
                Ok(())
            } else {
                Err(Refusal::syntax(
                    at.clone(),
                    &format!("{name} takes {count} arguments"),
                ))
            }
        };
        let ty = match name {
            "Nat" | "Int" => {
                arity(0)?;
                Ty::Set(Box::new(Ty::Int))
            }
            "BOOLEAN" => {
                arity(0)?;
                Ty::Set(Box::new(Ty::Bool))
            }
            "STRING" => {
                arity(0)?;
                Ty::Set(Box::new(Ty::Str))
            }
            "Seq" => {
                arity(1)?;
                let element = self.u.fresh();
                self.unify(&tys[0], &Ty::Set(Box::new(element.clone())), at)?;
                Ty::Set(Box::new(Ty::Seq(Box::new(element))))
            }
            "Len" | "Head" | "Tail" => {
                arity(1)?;
                let element = self.u.fresh();
                self.unify(&tys[0], &Ty::Seq(Box::new(element.clone())), at)?;
                match name {
                    "Len" => Ty::Int,
                    "Head" => element,
                    _ => tys[0].clone(),
                }
            }
            "Append" => {
                arity(2)?;
                self.unify(&tys[0], &Ty::Seq(Box::new(tys[1].clone())), at)?;
                tys[0].clone()
            }
            "Cardinality" | "IsFiniteSet" => {
                arity(1)?;
                let element = self.u.fresh();
                self.unify(&tys[0], &Ty::Set(Box::new(element)), at)?;
                if name == "Cardinality" {
                    Ty::Int
                } else {
                    Ty::Bool
                }
            }
            "SubSeq" => {
                arity(3)?;
                let element = self.u.fresh();
                self.unify(&tys[0], &Ty::Seq(Box::new(element)), at)?;
                self.unify(&tys[1], &Ty::Int, at)?;
                self.unify(&tys[2], &Ty::Int, at)?;
                tys[0].clone()
            }
            "Permutations" => {
                return Err(Refusal::unsupported(
                    at.clone(),
                    "Permutations outside SYMMETRY",
                ));
            }
            "Print" => {
                arity(2)?;
                tys[1].clone()
            }
            "PrintT" => {
                arity(1)?;
                Ty::Bool
            }
            "Assert" => {
                return Err(Refusal::unsupported(
                    at.clone(),
                    "Assert (census TLC2, TLC3)",
                ));
            }
            "TLCGet" | "TLCSet" => {
                return Err(Refusal::unsupported(
                    at.clone(),
                    "TLCGet or TLCSet (census TLC4)",
                ));
            }
            "RandomElement" | "Any" => {
                return Err(Refusal::unsupported(
                    at.clone(),
                    "RandomElement (census TLC5)",
                ));
            }
            native if native.starts_with('§') => self.community(native, &tys, at)?,
            other => {
                return Err(Refusal::unsupported(
                    at.clone(),
                    &format!("the TLC operator {other} (census TLC8)"),
                ));
            }
        };
        Ok((ty, level))
    }

    pub(super) fn solve_known(&mut self) -> IResult<()> {
        loop {
            let mut progress = false;
            let pending = std::mem::take(&mut self.pending);
            for item in pending {
                if self.try_solve(&item)? {
                    progress = true;
                } else {
                    self.pending.push(item);
                }
            }
            if !progress {
                return Ok(());
            }
        }
    }

    fn try_solve(&mut self, pending: &Pending) -> IResult<bool> {
        match pending {
            Pending::Apply {
                f,
                args,
                literal,
                result,
                at,
                key: node,
            } => match self.u.head(f) {
                Ty::Var(_) => Ok(false),
                Ty::Map(key, value) => {
                    if let (Some((node, _)), [arg]) = (node, args.as_slice()) {
                        match self.sum_key(*node, &key, arg, self.force_keys) {
                            Some(false) => return Ok(false),
                            Some(true) => {
                                self.unify(&value, result, at)?;
                                return Ok(true);
                            }
                            None => {}
                        }
                    }
                    let argument = if let (Some((node, except)), [arg]) = (node, args.as_slice()) {
                        self.key_of(*node, *except, &key, arg)
                    } else if args.len() == 1 {
                        args[0].clone()
                    } else {
                        Ty::Tuple(args.clone())
                    };
                    self.unify(&key, &argument, at)?;
                    self.unify(&value, result, at)?;
                    Ok(true)
                }
                Ty::Seq(element) => {
                    if args.len() != 1 {
                        return Err(Refusal::syntax(at.clone(), "a sequence takes one index"));
                    }
                    self.unify(&args[0], &Ty::Int, at)?;
                    self.unify(&element, result, at)?;
                    Ok(true)
                }
                Ty::Tuple(items) => match literal {
                    Some(index) if *index >= 1 && (*index as usize) <= items.len() => {
                        self.unify(&items[*index as usize - 1], result, at)?;
                        Ok(true)
                    }
                    _ => Err(Refusal::unsupported(
                        at.clone(),
                        "a tuple read at a computed position (census TY5)",
                    )),
                },
                Ty::Record(_) => Err(Refusal::unsupported(
                    at.clone(),
                    "a record read with r[f] (census REC5)",
                )),
                other => Err(Refusal::unsupported(
                    at.clone(),
                    &format!(
                        "f[x] where f is {} (typing class T2)",
                        self.u.describe(&other)
                    ),
                )),
            },
            Pending::Field {
                record,
                field,
                result,
                at,
            } => match self.u.head(record) {
                Ty::Var(_) => Ok(false),
                Ty::Record(fields) => match fields.get(field) {
                    Some(ty) => {
                        self.unify(ty, result, at)?;
                        Ok(true)
                    }
                    None if !self.force_keys => Ok(false),
                    None => Err(Refusal::unsupported(
                        at.clone(),
                        &format!("the field {field} of a record without it (census REC4)"),
                    )),
                },
                other => Err(Refusal::unsupported(
                    at.clone(),
                    &format!(
                        "the field {field} of {} (typing class T2)",
                        self.u.describe(&other)
                    ),
                )),
            },
            Pending::Tuple { var, items, at } => match self.u.head(var) {
                Ty::Var(_) => Ok(false),
                Ty::Seq(element) => {
                    for item in items {
                        self.unify(&element, item, at)?;
                    }
                    Ok(true)
                }
                Ty::Tuple(types) if types.len() == items.len() => {
                    for (ty, item) in types.iter().zip(items) {
                        self.unify(ty, item, at)?;
                    }
                    Ok(true)
                }
                other => Err(Refusal::unsupported(
                    at.clone(),
                    &format!(
                        "<<...>> used as {} (typing class T2)",
                        self.u.describe(&other)
                    ),
                )),
            },
            Pending::Flow {
                node,
                value,
                field,
                set,
                at,
            } => self.flow(*node, value, field, *set, at, false),
            Pending::Domain { f, result, at } => match self.u.head(f) {
                Ty::Var(_) => Ok(false),
                Ty::Map(key, _) => {
                    self.unify(result, &Ty::Set(key), at)?;
                    Ok(true)
                }
                Ty::Seq(_) | Ty::Tuple(_) => {
                    self.unify(result, &Ty::Set(Box::new(Ty::Int)), at)?;
                    Ok(true)
                }
                Ty::Record(_) => Err(Refusal::unsupported(
                    at.clone(),
                    "DOMAIN of a record (census REC5)",
                )),
                other => Err(Refusal::unsupported(
                    at.clone(),
                    &format!("DOMAIN of {} (typing class T2)", self.u.describe(&other)),
                )),
            },
        }
    }
}
