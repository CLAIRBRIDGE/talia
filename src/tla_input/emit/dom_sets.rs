use super::super::ast::{DefBody, Expr, Kind, Pattern};
use super::super::cfg::Value;
use super::super::scope::Global;
use super::super::types::Ty;
use super::domains::Shape;
use super::stmt::children;
use super::{Bind, Emitter, Env, lookup};

impl<'m> Emitter<'m> {
    pub(super) fn supersets(
        &self,
        set: &'m Expr,
        local: &dyn Fn(&str) -> bool,
        depth: usize,
    ) -> Vec<&'m Expr> {
        if depth > 16 {
            return Vec::new();
        }
        if !mentions(set, local) && self.closed(set) {
            return vec![set];
        }
        match &set.kind {
            _ if self.var_path(set, local) => vec![set],
            Kind::Unary(op, inner) if op == "DOMAIN" && self.var_path(inner, local) => vec![set],
            Kind::Binary(op, a, _) if op == "\\" => self.supersets(a, local, depth + 1),
            Kind::Binary(op, a, b) if op == "\\cap" => {
                let left = self.supersets(a, local, depth + 1);
                if left.is_empty() {
                    self.supersets(b, local, depth + 1)
                } else {
                    left
                }
            }
            Kind::SetFilter(binder, _) => match &binder.domain {
                Some(domain) => self.supersets(domain, local, depth + 1),
                None => Vec::new(),
            },
            Kind::Name(name, args) if args.is_empty() && !local(name) => match self.zero_def(set) {
                Some(body) => self.supersets(body, &|_| false, depth + 1),
                None => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    pub(super) fn closed_sets(&self, set: &'m Expr, env: &Env<'m>) -> Vec<&'m Expr> {
        if let Kind::Name(name, args) = &set.kind
            && args.is_empty()
        {
            match lookup(env, name) {
                Some(Bind::Macro(value, defined)) => return self.closed_sets(value, defined),
                Some(_) => return Vec::new(),
                None => {}
            }
        }
        self.supersets(set, &|name| lookup(env, name).is_some(), 0)
    }

    pub(super) fn closed(&self, e: &'m Expr) -> bool {
        if !self.free_names_global(e, &mut Vec::new(), 0) {
            return false;
        }
        let mut found = Vec::new();
        self.vars_in(e, &None, &mut found, 0);
        found.is_empty()
    }

    fn free_names_global(&self, e: &'m Expr, bound: &mut Vec<&'m str>, depth: usize) -> bool {
        if depth > 64 {
            return false;
        }
        match &e.kind {
            Kind::Name(name, args) => {
                (bound.contains(&name.as_str())
                    || name == "\\X"
                    || matches!(
                        self.model.global(name, &e.at),
                        Ok(Global::Const(..) | Global::Def(_) | Global::Builtin(_))
                    ))
                    && args
                        .iter()
                        .all(|arg| self.free_names_global(arg, bound, depth + 1))
            }
            Kind::Prime(_)
            | Kind::At
            | Kind::Let(..)
            | Kind::Lambda(..)
            | Kind::Through(..)
            | Kind::Unsupported(_) => false,
            Kind::Quant(_, binders, body)
            | Kind::FnCons(binders, body)
            | Kind::SetMap(body, binders) => {
                let before = bound.len();
                let mut ok = true;
                for binder in binders {
                    ok &= binder
                        .domain
                        .as_ref()
                        .is_some_and(|set| self.free_names_global(set, bound, depth + 1));
                    names_of(&binder.pattern, bound);
                }
                ok &= self.free_names_global(body, bound, depth + 1);
                bound.truncate(before);
                ok
            }
            Kind::Choose(binder, body) | Kind::SetFilter(binder, body) => {
                let before = bound.len();
                let mut ok = binder
                    .domain
                    .as_ref()
                    .is_some_and(|set| self.free_names_global(set, bound, depth + 1));
                names_of(&binder.pattern, bound);
                ok &= self.free_names_global(body, bound, depth + 1);
                bound.truncate(before);
                ok
            }
            _ => children(e)
                .into_iter()
                .all(|child| self.free_names_global(child, bound, depth + 1)),
        }
    }

    pub(super) fn zero_def(&self, e: &'m Expr) -> Option<&'m Expr> {
        let Kind::Name(name, args) = &e.kind else {
            return None;
        };
        if !args.is_empty() {
            return None;
        }
        match self.model.global(name, &e.at) {
            Ok(Global::Def(def)) if def.params.is_empty() => match &def.body {
                DefBody::Expr(body) => Some(body),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn expand(&self, mut e: &'m Expr) -> &'m Expr {
        for _ in 0..16 {
            match self.zero_def(e) {
                Some(body) => e = body,
                None => break,
            }
        }
        e
    }

    pub(super) fn same(&self, a: &'m Expr, b: &'m Expr) -> bool {
        self.same_at(a, b, 0)
    }

    fn same_at(&self, a: &'m Expr, b: &'m Expr, depth: usize) -> bool {
        if depth > 32 {
            return false;
        }
        if let (Kind::Name(x, xs), Kind::Name(y, ys)) = (&a.kind, &b.kind)
            && x == y
            && xs.is_empty()
            && ys.is_empty()
            && matches!(
                self.model.global(x, &a.at),
                Ok(Global::Def(_) | Global::Const(..))
            )
        {
            return true;
        }
        let (a, b) = (self.expand(a), self.expand(b));
        let pair = |x: &'m [Expr], y: &'m [Expr]| {
            x.len() == y.len() && x.iter().zip(y).all(|(x, y)| self.same_at(x, y, depth + 1))
        };
        match (&a.kind, &b.kind) {
            (Kind::Num(x), Kind::Num(y)) => x == y,
            (Kind::Str(x), Kind::Str(y)) => x == y,
            (Kind::Bool(x), Kind::Bool(y)) => x == y,
            (Kind::Name(x, xs), Kind::Name(y, ys)) => {
                match (self.model.global(x, &a.at), self.model.global(y, &b.at)) {
                    (Ok(Global::Const(i, v)), Ok(Global::Const(j, w))) => {
                        i == j || same_value(v, w)
                    }
                    (Ok(Global::Const(..)), _) | (_, Ok(Global::Const(..))) => false,
                    _ => x == y && pair(xs, ys),
                }
            }
            (Kind::Unary(x, p), Kind::Unary(y, q)) => x == y && self.same_at(p, q, depth + 1),
            (Kind::Binary(x, p, r), Kind::Binary(y, q, s)) => {
                x == y && self.same_at(p, q, depth + 1) && self.same_at(r, s, depth + 1)
            }
            (Kind::SetEnum(xs), Kind::SetEnum(ys)) | (Kind::Tuple(xs), Kind::Tuple(ys)) => {
                pair(xs, ys)
            }
            _ => false,
        }
    }

    pub(super) fn within(&self, set: &'m Expr, of: &'m Expr, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        if self.same(set, of) {
            return true;
        }
        if let Kind::Binary(op, a, b) = &self.expand(of).kind
            && op == "\\cup"
            && (self.within(set, a, depth + 1) || self.within(set, b, depth + 1))
        {
            return true;
        }
        match &set.kind {
            Kind::Unary(op, inner) if op == "DOMAIN" => match self.path_shape(inner, 0) {
                Shape::Fn(sets, _) if sets.len() == 1 => self.within(sets[0], of, depth + 1),
                _ => false,
            },
            _ if self.var_path(set, &|_| false) => match self.path_shape(set, 0) {
                Shape::Elems(None) => true,
                Shape::Elems(Some(elements)) => self.within(elements, of, depth + 1),
                _ => false,
            },
            Kind::Binary(op, a, _) if op == "\\" => self.within(a, of, depth + 1),
            Kind::Binary(op, a, b) if op == "\\cap" => {
                self.within(a, of, depth + 1) || self.within(b, of, depth + 1)
            }
            Kind::SetFilter(binder, _) => binder
                .domain
                .as_ref()
                .is_some_and(|d| self.within(d, of, depth + 1)),
            Kind::Name(..) => self
                .zero_def(set)
                .is_some_and(|body| self.within(body, of, depth + 1)),
            _ => false,
        }
    }

    pub(super) fn literal_in(&self, key: &'m Expr, set: &'m Expr, depth: usize) -> bool {
        if depth > 16 || !matches!(key.kind, Kind::Num(_) | Kind::Str(_)) {
            return false;
        }
        match &self.expand(set).kind {
            Kind::Binary(op, a, b) if op == "\\cup" => {
                self.literal_in(key, a, depth + 1) || self.literal_in(key, b, depth + 1)
            }
            Kind::SetEnum(items) => items.iter().any(|item| self.same(item, key)),
            _ => false,
        }
    }

    pub(super) fn var_path(&self, e: &'m Expr, local: &dyn Fn(&str) -> bool) -> bool {
        match &e.kind {
            Kind::Name(name, args) => {
                args.is_empty() && !local(name) && self.var_of(e, &None).is_some()
            }
            Kind::Prime(inner) | Kind::Apply(inner, _) | Kind::Field(inner, _) => {
                self.var_path(inner, local)
            }
            _ => false,
        }
    }

    pub(super) fn path_shape(&self, e: &'m Expr, depth: usize) -> Shape<'m> {
        if depth > 16 {
            return Shape::Any;
        }
        match &e.kind {
            Kind::Name(..) => match self.var_of(e, &None) {
                Some(variable) => self.var_shape(variable),
                None => Shape::Any,
            },
            Kind::Prime(inner) => self.path_shape(inner, depth + 1),
            Kind::Apply(inner, _) => match self.path_shape(inner, depth + 1) {
                Shape::Fn(_, values) => *values,
                _ => Shape::Any,
            },
            Kind::Field(inner, field) => match self.path_shape(inner, depth + 1) {
                Shape::Rec(fields) => fields.get(field).cloned().unwrap_or(Shape::Any),
                _ => Shape::Any,
            },
            _ => Shape::Any,
        }
    }

    pub(super) fn model_values(&self, e: &'m Expr, depth: usize) -> Option<Vec<String>> {
        if depth > 16 {
            return None;
        }
        let e = self.expand(e);
        match &e.kind {
            Kind::Name(name, args) if args.is_empty() => match self.model.global(name, &e.at) {
                Ok(Global::Const(_, Value::Set(items))) => items
                    .iter()
                    .map(|item| match item {
                        Value::Model(name) => Some(name.clone()),
                        _ => None,
                    })
                    .collect(),
                _ => None,
            },
            Kind::SetEnum(items) => items
                .iter()
                .map(|item| match &item.kind {
                    Kind::Name(name, args) if args.is_empty() => {
                        match self.model.global(name, &item.at) {
                            Ok(Global::Const(_, Value::Model(value))) => Some(value.clone()),
                            _ => None,
                        }
                    }
                    _ => None,
                })
                .collect(),
            Kind::Binary(op, a, b) if op == "\\cup" => {
                let mut values = self.model_values(a, depth + 1)?;
                values.extend(self.model_values(b, depth + 1)?);
                Some(values)
            }
            _ => None,
        }
    }

    pub(super) fn typed_in(&self, key: &'m Expr, set: &'m Expr) -> bool {
        if !self.inf.node.contains_key(&(key as *const Expr)) {
            return false;
        }
        let Ty::Enum(index) = self.ty_of(key) else {
            return false;
        };
        let Some(values) = self.model_values(set, 0) else {
            return false;
        };
        self.inf.enums[self.inf.u.enum_root(index)]
            .members
            .iter()
            .all(|member| values.contains(member))
    }

    pub(super) fn nonempty_value(&self, set: &'m Expr) -> bool {
        if self.nonempty_set(set) {
            return true;
        }
        let set = self.expand(set);
        let int = |e: &Expr| match &e.kind {
            Kind::Num(n) => Some(*n),
            Kind::Name(name, args) if args.is_empty() => match self.model.global(name, &e.at) {
                Ok(Global::Const(_, Value::Int(n))) => Some(*n),
                _ => None,
            },
            _ => None,
        };
        match &set.kind {
            Kind::Binary(op, low, high) if op == ".." => {
                matches!((int(low), int(high)), (Some(low), Some(high)) if low <= high)
            }
            Kind::Name(name, args) if args.is_empty() => matches!(
                self.model.global(name, &set.at),
                Ok(Global::Const(_, Value::Set(items))) if !items.is_empty()
            ),
            _ => false,
        }
    }

    pub(super) fn product_parts(&self, set: &'m Expr) -> Option<&'m [Expr]> {
        match &self.expand(set).kind {
            Kind::Name(name, parts) if name == "\\X" => Some(parts),
            _ => None,
        }
    }
}

fn names_of<'m>(pattern: &'m Pattern, bound: &mut Vec<&'m str>) {
    match pattern {
        Pattern::Name(name) => bound.push(name),
        Pattern::Tuple(names) => bound.extend(names.iter().map(String::as_str)),
    }
}

pub(super) fn mentions(e: &Expr, local: &dyn Fn(&str) -> bool) -> bool {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if let Kind::Name(name, _) = &e.kind
            && local(name)
        {
            return true;
        }
        stack.extend(children(e));
    }
    false
}

fn same_value(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Set(xs), Value::Set(ys)) => {
            xs.iter().all(|x| ys.iter().any(|y| same_value(x, y)))
                && ys.iter().all(|y| xs.iter().any(|x| same_value(x, y)))
        }
        _ => a == b,
    }
}
