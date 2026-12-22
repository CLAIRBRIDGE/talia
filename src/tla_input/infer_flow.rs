use super::ast::Expr;
use super::infer::{IResult, Infer, Pending};
use super::infer_opt::Coerce;
use super::types::Ty;
use super::{Place, Refusal};

impl<'m> Infer<'m> {
    pub fn field_flow(&mut self, value: &'m Expr, ty: Ty, set: bool) -> Ty {
        if self.plan.is_some() {
            return ty;
        }
        if self.nones.is_empty() {
            return ty;
        }
        if !set && self.is_none(value) {
            self.coerce.insert(value as *const Expr, Coerce::None);
            return Ty::Opt(Box::new(self.u.fresh()));
        }
        if matches!(self.u.head(&ty), Ty::Opt(_)) {
            return ty;
        }
        let field = self.u.fresh();
        self.pending.push(Pending::Flow {
            node: value as *const Expr,
            value: ty,
            field: field.clone(),
            set,
            at: value.at.clone(),
        });
        field
    }

    pub(super) fn flow(
        &mut self,
        node: *const Expr,
        value: &Ty,
        field: &Ty,
        set: bool,
        at: &Place,
        force: bool,
    ) -> IResult<bool> {
        let (field_head, value_head) = (self.u.head(field), self.u.head(value));
        match (&field_head, &value_head) {
            (Ty::Var(_), _) | (Ty::Opt(_), Ty::Var(_)) if !force => Ok(false),
            (Ty::Opt(payload), other)
                if !matches!(other, Ty::Opt(_) | Ty::Var(_))
                    && !self.coerce.contains_key(&node) =>
            {
                self.unify(payload, value, at)?;
                let coerce = if set { Coerce::SomeSet } else { Coerce::Some };
                self.coerce.insert(node, coerce);
                Ok(true)
            }
            _ => {
                self.unify(field, value, at)?;
                Ok(true)
            }
        }
    }

    fn force_flow(&mut self) -> IResult<bool> {
        let Some(index) = self
            .pending
            .iter()
            .position(|pending| matches!(pending, Pending::Flow { .. }))
        else {
            return Ok(false);
        };
        let Pending::Flow {
            node,
            value,
            field,
            set,
            at,
        } = self.pending.remove(index)
        else {
            unreachable!("a flow")
        };
        self.flow(node, &value, &field, set, &at, true)
    }

    pub fn solve(&mut self) -> IResult<()> {
        loop {
            self.solve_known()?;
            if !self.force_keys {
                self.force_keys = true;
                continue;
            }
            let undecided = self.pending.iter().position(|pending| {
                matches!(pending, Pending::Tuple { var, .. } if matches!(self.u.head(var), Ty::Var(_)))
            });
            let Some(index) = undecided else {
                if self.force_flow()? {
                    continue;
                }
                break;
            };
            let Pending::Tuple { var, items, at } = self.pending.remove(index) else {
                unreachable!()
            };
            if items.len() >= 2 {
                self.unify(&var, &Ty::Tuple(items), &at)?;
            } else {
                let element = self.u.fresh();
                for item in &items {
                    self.unify(&element, item, &at)?;
                }
                self.unify(&var, &Ty::Seq(Box::new(element)), &at)?;
            }
        }
        if let Some(pending) = self.pending.first() {
            let at = match pending {
                Pending::Apply { at, .. }
                | Pending::Field { at, .. }
                | Pending::Tuple { at, .. }
                | Pending::Flow { at, .. }
                | Pending::Domain { at, .. } => at,
            };
            return Err(Refusal::unsupported(
                at.clone(),
                "a value whose kind inference cannot tell (typing class T1 or T2)",
            ));
        }
        self.finish_casts()
    }
}
