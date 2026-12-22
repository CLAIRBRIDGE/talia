use super::super::ast::{DefBody, Expr, Kind, PathStep};
use super::super::scope::Global;
use super::super::types::Ty;
use super::Emitter;
use super::domains::{Locals, Shape};

impl<'m> Emitter<'m> {
    pub(super) fn shape_of(
        &self,
        e: &'m Expr,
        olds: &[Shape<'m>],
        bound: &Locals<'m>,
        at: Option<&Shape<'m>>,
        depth: usize,
    ) -> Shape<'m> {
        if depth > 16 {
            return Shape::Any;
        }
        if matches!(&e.kind, Kind::SetEnum(items) if items.is_empty()) {
            return Shape::Elems(None);
        }
        if self.closed(e) && matches!(self.ty_of(e), Ty::Set(_)) {
            return Shape::Elems(Some(e));
        }
        let next = depth + 1;
        match &e.kind {
            Kind::FnCons(binders, body) => {
                let mut sets = Vec::new();
                for binder in binders {
                    match &binder.domain {
                        Some(set) if self.closed(set) => sets.push(set),
                        _ => return Shape::Any,
                    }
                }
                Shape::Fn(sets, Box::new(self.shape_of(body, olds, bound, None, next)))
            }
            Kind::Record(fields) => Shape::Rec(
                fields
                    .iter()
                    .map(|(field, value)| {
                        (field.clone(), self.shape_of(value, olds, bound, None, next))
                    })
                    .collect(),
            ),
            Kind::Except(base, updates) => {
                let mut shape = self.shape_of(base, olds, bound, at, next);
                for (path, value) in updates {
                    shape = self.update_shape(&shape, path, value, olds, bound, next);
                }
                shape
            }
            Kind::At => at.cloned().unwrap_or(Shape::Any),
            Kind::If(_, a, b) => self.meet(
                &self.shape_of(a, olds, bound, at, next),
                &self.shape_of(b, olds, bound, at, next),
            ),
            Kind::Case(arms, other) => {
                let mut values = arms.iter().map(|(_, value)| value).chain(other.as_deref());
                let Some(first) = values.next() else {
                    return Shape::Any;
                };
                let mut shape = self.shape_of(first, olds, bound, at, next);
                for value in values {
                    shape = self.meet(&shape, &self.shape_of(value, olds, bound, at, next));
                }
                shape
            }
            Kind::Apply(f, _) => match self.shape_of(f, olds, bound, at, next) {
                Shape::Fn(_, inner) => *inner,
                _ => Shape::Any,
            },
            Kind::Field(record, field) => match self.shape_of(record, olds, bound, at, next) {
                Shape::Rec(fields) => fields.get(field).cloned().unwrap_or(Shape::Any),
                _ => Shape::Any,
            },
            Kind::SetEnum(items) if items.is_empty() => Shape::Elems(None),
            Kind::SetEnum(items) => {
                let mut shape = self.shape_of(&items[0], olds, bound, None, next);
                for item in &items[1..] {
                    shape = self.meet(&shape, &self.shape_of(item, olds, bound, None, next));
                }
                Shape::Set(Box::new(shape))
            }
            Kind::SetFilter(binder, _) => match &binder.domain {
                Some(set) => self.elements(self.shape_of(set, olds, bound, None, next)),
                None => Shape::Any,
            },
            Kind::Binary(op, a, b) => match op.as_str() {
                "\\" => self.elements(self.shape_of(a, olds, bound, at, next)),
                "\\cap" => match self.elements(self.shape_of(a, olds, bound, at, next)) {
                    Shape::Any => self.elements(self.shape_of(b, olds, bound, at, next)),
                    shape => shape,
                },
                "\\cup" => {
                    let (x, y) = (
                        self.shape_of(a, olds, bound, at, next),
                        self.shape_of(b, olds, bound, at, next),
                    );
                    match (&x, &y) {
                        (Shape::Elems(_) | Shape::Set(_), Shape::Elems(_) | Shape::Set(_)) => {
                            self.meet(&x, &y)
                        }
                        _ => Shape::Any,
                    }
                }
                _ => Shape::Any,
            },
            Kind::Choose(binder, _) => match &binder.domain {
                Some(set) => match self.shape_of(set, olds, bound, None, next) {
                    Shape::Elems(Some(within)) => Shape::In(within),
                    _ => Shape::Any,
                },
                None => Shape::Any,
            },
            Kind::Name(name, args)
                if args.is_empty() && bound.iter().any(|(known, _)| *known == name) =>
            {
                match bound.iter().rev().find(|(known, _)| *known == name) {
                    Some((_, sets)) if sets.len() == 1 && self.closed(sets[0]) => {
                        Shape::In(sets[0])
                    }
                    Some((_, sets)) if sets.len() == 1 => {
                        match self.shape_of(sets[0], olds, bound, None, next) {
                            Shape::Elems(Some(within)) => Shape::In(within),
                            _ => Shape::Any,
                        }
                    }
                    _ => Shape::Any,
                }
            }
            Kind::Name(_, args) if args.is_empty() => {
                if let Some(variable) = self.var_of(e, &None) {
                    return olds.get(variable).cloned().unwrap_or(Shape::Any);
                }
                match self.zero_def(e) {
                    Some(body) => self.shape_of(body, olds, bound, at, next),
                    None => Shape::Any,
                }
            }
            Kind::Name(name, args) => match self.model.global(name, &e.at) {
                Ok(Global::Def(def)) => match &def.body {
                    DefBody::Expr(body) => {
                        let mut inner: Locals<'m> = Vec::new();
                        for ((param, _), arg) in def.params.iter().zip(args) {
                            if let Kind::Name(arg_name, none) = &arg.kind
                                && none.is_empty()
                                && let Some((_, sets)) = bound
                                    .iter()
                                    .rev()
                                    .find(|(known, _)| *known == arg_name.as_str())
                            {
                                inner.push((param.as_str(), sets.clone()));
                            }
                        }
                        self.shape_of(body, olds, &inner, None, next)
                    }
                    _ => Shape::Any,
                },
                _ => Shape::Any,
            },
            _ => Shape::Any,
        }
    }

    fn elements(&self, shape: Shape<'m>) -> Shape<'m> {
        match shape {
            Shape::Elems(_) | Shape::Set(_) => shape,
            _ => Shape::Any,
        }
    }

    fn update_shape(
        &self,
        shape: &Shape<'m>,
        path: &'m [PathStep],
        value: &'m Expr,
        olds: &[Shape<'m>],
        bound: &Locals<'m>,
        depth: usize,
    ) -> Shape<'m> {
        let Some((step, rest)) = path.split_first() else {
            return self.shape_of(value, olds, bound, Some(shape), depth + 1);
        };
        match (shape, step) {
            (Shape::Fn(sets, inner), PathStep::Index(_)) => {
                let changed = self.update_shape(inner, rest, value, olds, bound, depth + 1);
                Shape::Fn(sets.clone(), Box::new(self.meet(inner, &changed)))
            }
            (Shape::Rec(fields), PathStep::Field(field)) => {
                let mut fields = fields.clone();
                if let Some(before) = fields.get(field) {
                    let changed = self.update_shape(before, rest, value, olds, bound, depth + 1);
                    fields.insert(field.clone(), changed);
                }
                Shape::Rec(fields)
            }
            _ => Shape::Any,
        }
    }

    pub(super) fn element_shape(
        &self,
        e: &'m Expr,
        olds: &[Shape<'m>],
        bound: &Locals<'m>,
        depth: usize,
    ) -> Shape<'m> {
        if depth > 16 {
            return Shape::Any;
        }
        match &e.kind {
            Kind::FnSet(set, values) if self.closed(set) => Shape::Fn(
                vec![set],
                Box::new(self.element_shape(values, olds, bound, depth + 1)),
            ),
            Kind::RecordSet(fields) => Shape::Rec(
                fields
                    .iter()
                    .map(|(field, set)| {
                        (
                            field.clone(),
                            self.element_shape(set, olds, bound, depth + 1),
                        )
                    })
                    .collect(),
            ),
            Kind::Unary(op, set) if op == "SUBSET" && self.closed(set) => Shape::Elems(Some(set)),
            _ if self.closed(e) => Shape::In(e),
            Kind::Name(_, args) if args.is_empty() => match self.zero_def(e) {
                Some(body) => self.element_shape(body, olds, bound, depth + 1),
                None => match self.shape_of(e, olds, bound, None, depth + 1) {
                    Shape::Elems(Some(within)) => Shape::In(within),
                    _ => Shape::Any,
                },
            },
            _ => match self.shape_of(e, olds, bound, None, depth + 1) {
                Shape::Elems(Some(within)) => Shape::In(within),
                _ => Shape::Any,
            },
        }
    }

    pub(super) fn meet(&self, a: &Shape<'m>, b: &Shape<'m>) -> Shape<'m> {
        match (a, b) {
            (Shape::Fn(sets, x), Shape::Fn(others, y))
                if sets.len() == others.len()
                    && sets.iter().zip(others).all(|(s, t)| self.same(s, t)) =>
            {
                Shape::Fn(sets.clone(), Box::new(self.meet(x, y)))
            }
            (Shape::Rec(fields), Shape::Rec(others)) => Shape::Rec(
                fields
                    .iter()
                    .filter_map(|(field, x)| {
                        others.get(field).map(|y| (field.clone(), self.meet(x, y)))
                    })
                    .collect(),
            ),
            (Shape::Elems(None), Shape::Elems(other))
            | (Shape::Elems(other), Shape::Elems(None)) => Shape::Elems(*other),
            (Shape::Set(x), Shape::Set(y)) => Shape::Set(Box::new(self.meet(x, y))),
            (Shape::Set(x), Shape::Elems(None)) | (Shape::Elems(None), Shape::Set(x)) => {
                Shape::Set(x.clone())
            }
            (Shape::Elems(Some(x)), Shape::Elems(Some(y))) if self.same(x, y) => {
                Shape::Elems(Some(x))
            }
            (Shape::In(x), Shape::In(y)) if self.same(x, y) => Shape::In(x),
            _ => Shape::Any,
        }
    }

    pub(super) fn shape_eq(&self, a: &Shape<'m>, b: &Shape<'m>) -> bool {
        match (a, b) {
            (Shape::Any, Shape::Any) | (Shape::Elems(None), Shape::Elems(None)) => true,
            (Shape::Fn(sets, x), Shape::Fn(others, y)) => {
                sets.len() == others.len()
                    && sets.iter().zip(others).all(|(s, t)| self.same(s, t))
                    && self.shape_eq(x, y)
            }
            (Shape::Rec(fields), Shape::Rec(others)) => {
                fields.len() == others.len()
                    && fields
                        .iter()
                        .all(|(field, x)| others.get(field).is_some_and(|y| self.shape_eq(x, y)))
            }
            (Shape::Elems(Some(x)), Shape::Elems(Some(y))) | (Shape::In(x), Shape::In(y)) => {
                self.same(x, y)
            }
            (Shape::Set(x), Shape::Set(y)) => self.shape_eq(x, y),
            _ => false,
        }
    }
}
