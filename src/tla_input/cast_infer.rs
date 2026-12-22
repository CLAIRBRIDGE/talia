use super::annot::{AType, Annotation, Target};
use super::ast::{Def, DefBody, Expr, Kind};
use super::infer::{IResult, Infer};
use super::types::Ty;
use std::collections::BTreeMap;

impl<'m> Infer<'m> {
    pub(super) fn cast_expr(&mut self, e: &'m Expr) -> IResult<(Ty, u8)> {
        if self.plan.is_some() {
            return self.expr_inner(e);
        }
        let Some(first) = e.casts.first() else {
            return self.expr_inner(e).map_err(|why| {
                for value in super::emit::stmt::children(e) {
                    if let Some(cast) = value.casts.first() {
                        return self.cast_error(value, cast, why);
                    }
                }
                why
            });
        };
        let expected = self.declared_ty(first, &BTreeMap::new())?;
        let result = self
            .cast_expected(e, &expected, first)
            .map_err(|why| self.cast_error(e, first, why))?;
        if let Some(coerce) = self.coerce.remove(&(e as *const Expr)) {
            self.cast_coerce.insert(e as *const Expr, coerce);
        }
        for cast in e.casts.iter().skip(1) {
            let ty = self.declared_ty(cast, &BTreeMap::new())?;
            self.unify(&expected, &ty, &cast.at)
                .map_err(|why| self.cast_error(e, cast, why))?;
        }
        Ok(result)
    }

    fn cast_expected(&mut self, e: &'m Expr, expected: &Ty, cast: &'m AType) -> IResult<(Ty, u8)> {
        let level = match &e.kind {
            Kind::If(c, a, b) => {
                let (condition, lc) = self.expr(c)?;
                self.unify(&condition, &Ty::Bool, &c.at)?;
                let (_, la) = self.cast_branch(a, expected, cast)?;
                let (_, lb) = self.cast_branch(b, expected, cast)?;
                lc.max(la).max(lb)
            }
            Kind::Case(arms, other) => {
                let mut level = 0;
                for (guard, value) in arms {
                    let (ty, lg) = self.expr(guard)?;
                    self.unify(&ty, &Ty::Bool, &guard.at)?;
                    let (_, lv) = self.cast_branch(value, expected, cast)?;
                    level = level.max(lg).max(lv);
                }
                if let Some(other) = other {
                    level = level.max(self.cast_branch(other, expected, cast)?.1);
                }
                level
            }
            _ => {
                let (actual, level) = self.expr_inner(e)?;
                self.cast_input.insert(e as *const Expr, actual.clone());
                self.pending_casts.push((e, cast, expected.clone(), actual));
                level
            }
        };
        Ok((expected.clone(), level))
    }

    fn cast_branch(&mut self, e: &'m Expr, expected: &Ty, cast: &'m AType) -> IResult<(Ty, u8)> {
        let result = if e.casts.is_empty() {
            self.cast_expected(e, expected, cast)?
        } else {
            let (actual, level) = self.expr(e)?;
            self.unify(expected, &actual, &e.at)?;
            (expected.clone(), level)
        };
        let node = e as *const Expr;
        let input = self
            .coerce
            .get(&node)
            .and_then(|_| self.cast_input.get(&node));
        let emitted = input.cloned().unwrap_or_else(|| result.0.clone());
        self.node.insert(node, emitted);
        self.level.insert(node, result.1);
        Ok(result)
    }

    fn cast_value_type(&mut self, e: &'m Expr, expected: &Ty, actual: Ty) -> IResult<()> {
        let same_sum = matches!(
            (self.u.head(expected), self.u.head(&actual)),
            (Ty::Sum(a), Ty::Sum(b)) if a == b
        );
        if same_sum || !self.coerce_sum_value(expected, e, &actual)? {
            let actual = self.written_value(e, actual, Some(expected))?;
            self.unify(expected, &actual, &e.at)?;
        }
        Ok(())
    }

    pub(super) fn finish_casts(&mut self) -> IResult<()> {
        let mut casts = std::mem::take(&mut self.pending_casts);
        for (e, cast, _, actual) in &mut casts {
            *actual = self.u.resolve(actual);
            if !self.u.complete(actual) {
                let why = super::annot::error(
                    &e.at,
                    "the value's type is not known independently of its cast; annotate the VARIABLE declaration or the operator's declaration",
                );
                return Err(self.cast_error(e, cast, why));
            }
        }
        for (e, cast, expected, actual) in casts {
            let node = e as *const Expr;
            let consumer = self.coerce.remove(&node);
            self.cast_value_type(e, &expected, actual.clone())
                .map_err(|why| self.cast_error(e, cast, why))?;
            if !e.casts.is_empty() {
                if let Some(construction) = self.coerce.remove(&node) {
                    self.cast_coerce.insert(node, construction);
                }
                if let Some(consumer) = consumer {
                    self.coerce.insert(node, consumer);
                }
            } else if self.coerce.contains_key(&node) {
                self.node.insert(node, actual);
            }
        }
        Ok(())
    }

    fn cast_error(&self, e: &Expr, cast: &AType, why: super::Refusal) -> super::Refusal {
        let mut declarations = String::new();
        if let Kind::Name(name, _) = &e.kind {
            for item in &self.model.declared {
                if matches!(&item.target, Target::Variable(n) | Target::Constant(n) | Target::Operator(n) if n == name)
                    && matches!(
                        item.annotation,
                        Annotation::Type(_) | Annotation::Signature(_)
                    )
                {
                    declarations.push_str(&format!(
                        " {name} has annotation {} at {}.",
                        item.annotation, item.at
                    ));
                    let input = match &item.annotation {
                        Annotation::Type(ty) => Some(ty),
                        Annotation::Signature(signature) => signature.result.as_ref(),
                        _ => None,
                    };
                    if let Some(input) = input {
                        declarations.push_str(&format!(" Input type {input} at {}:", input.at));
                    }
                }
            }
        }
        for other in &e.casts {
            if other.at != cast.at {
                declarations.push_str(&format!(" Another cast {other} is at {}.", other.at));
            }
        }
        super::annot::error(
            &cast.at,
            format!(
                "the value at {} does not fit the cast {cast}: {why}.{declarations}",
                e.at
            ),
        )
    }

    pub(super) fn check_unused_cast_def(
        &mut self,
        def: &'m Def,
        defs: &'m [Def],
        body: &'m Expr,
    ) -> IResult<bool> {
        if def.params.is_empty()
            || def.params.iter().any(|(_, arity)| *arity > 0)
            || !super::cast::has_cast_def(def)
            || super::infer::mentions(body, &def.name)
            || defs.iter().any(|other| match &other.body {
                DefBody::Expr(e) | DefBody::Function(_, e) => super::infer::mentions(e, &def.name),
                _ => false,
            })
        {
            return Ok(false);
        }
        let DefBody::Expr(value) = &def.body else {
            return Ok(false);
        };
        let mark = self.locals.len();
        for (name, _) in &def.params {
            let ty = self.u.fresh();
            self.locals.push((name.clone(), ty, 0));
        }
        let result = self.expr(value);
        self.locals.truncate(mark);
        result?;
        Ok(true)
    }
}
