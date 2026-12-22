use super::super::ast::{Binder, Def, DefBody, Expr, Kind, Pattern};
use super::super::scope::Global;
use super::super::types::Ty;
use super::domains::Shape;
use super::stmt::children;
use super::stops::{Let, Walk};
use super::{Bind, Emitter, Env, lookup};

mod seq_index;

struct Cx<'a, 'm> {
    lets: &'a [Let<'m>],
    env: &'a Env<'m>,
    def: Option<&'m Def>,
    falses: &'a [(&'m Expr, usize)],
}

impl<'m> Emitter<'m> {
    pub(super) fn fails(&self, e: &'m Expr, w: &Walk<'m>) -> bool {
        let shadowed = |name: &str| {
            w.lets.iter().any(|known| known.0 == name) || lookup(&w.env, name).is_some()
        };
        let domain = |name: &str| match w.lets.iter().rev().find(|known| known.0 == name) {
            Some(known) => known.2,
            None => None,
        };
        let cx = Cx {
            lets: &w.lets,
            env: &w.env,
            def: w.def,
            falses: &w.falses,
        };
        match &e.kind {
            Kind::Apply(f, args) => {
                let ty = if self.inf.node.contains_key(&(&**f as *const Expr)) {
                    self.ty_read(f)
                } else {
                    Ty::Var(usize::MAX)
                };
                match ty {
                    Ty::Seq(_) if matches!(args.as_slice(), [index] if self.index_in_range(f, index, &domain, w)) => {
                        false
                    }
                    Ty::Map(..) | Ty::Seq(_) | Ty::Var(_) => !self.read_proven(f, args, &cx),
                    _ => false,
                }
            }
            Kind::Binary(op, _, divisor) if op == "\\div" || op == "%" => {
                !self.positive(divisor, &shadowed)
            }
            Kind::Name(name, args) => {
                args.len() == 1
                    && !shadowed(name)
                    && matches!(self.model.table_op(name, &e.at), Some("Head" | "Tail"))
            }
            Kind::Choose(binder, body) => !self.witness(binder, body, w),
            _ => false,
        }
    }

    fn read_proven(&self, f: &'m Expr, args: &'m [Expr], cx: &Cx<'_, 'm>) -> bool {
        if let [key] = args
            && let Some((def, function, set)) = self.param_key(f, key, cx)
        {
            return self.param_read(def, function, set);
        }
        if let ([key], Some(domain)) = (args, self.param_fn(f, cx.def, cx.lets, cx.env)) {
            return self.key_in(key, domain, cx);
        }
        let Shape::Fn(sets, _) = self.shape_at(f, cx, 0) else {
            return false;
        };
        if sets.len() == args.len() {
            return args
                .iter()
                .zip(&sets)
                .all(|(key, set)| self.key_in(key, set, cx));
        }
        match (sets.as_slice(), self.product_parts(sets[0])) {
            ([_], Some(parts)) if parts.len() == args.len() => args
                .iter()
                .zip(parts)
                .all(|(key, set)| self.key_in(key, set, cx)),
            _ => false,
        }
    }

    fn key_in(&self, key: &'m Expr, set: &'m Expr, cx: &Cx<'_, 'm>) -> bool {
        let found = self.key_sets(key, cx, 0);
        if !found.is_empty() && found.iter().all(|known| self.within(known, set, 0)) {
            return true;
        }
        if self.typed_in(key, set)
            || self.literal_in(key, set, 0)
            || self.int_in_range(key, set, 0)
            || self.range_in(key, set, cx.lets, cx.def, cx.falses)
            || self.mod_in_range(key, set, cx.lets)
        {
            return true;
        }
        if let (Kind::Tuple(items), Some(parts)) = (&key.kind, self.map_product(set))
            && items.len() == parts.len()
        {
            return items
                .iter()
                .zip(parts)
                .all(|(item, part)| self.key_in(item, part, cx));
        }
        if let Shape::In(within) = self.shape_at(key, cx, 0)
            && self.within(within, set, 0)
        {
            return true;
        }
        match (&key.kind, self.product_parts(set)) {
            (Kind::Tuple(items), Some(parts)) if items.len() == parts.len() => items
                .iter()
                .zip(parts)
                .all(|(item, part)| self.key_in(item, part, cx)),
            _ => false,
        }
    }

    fn key_sets(&self, key: &'m Expr, cx: &Cx<'_, 'm>, depth: usize) -> Vec<&'m Expr> {
        let Kind::Name(name, args) = &key.kind else {
            return Vec::new();
        };
        if !args.is_empty() || depth > 16 {
            return Vec::new();
        }
        if let Some(known) = cx.lets.iter().rev().find(|known| known.0 == name) {
            return known.3.clone();
        }
        match lookup(cx.env, name) {
            Some(Bind::Name(_, sets)) => sets.clone(),
            Some(Bind::Macro(value, defined)) => {
                let inner = Cx {
                    lets: &[],
                    env: defined,
                    def: None,
                    falses: &[],
                };
                self.key_sets(value, &inner, depth + 1)
            }
            Some(_) => Vec::new(),
            None => match cx.def.and_then(|def| {
                def.params
                    .iter()
                    .position(|(param, _)| param == name)
                    .map(|index| (def, index))
            }) {
                Some((def, index)) => self.param_sets(&def.name, index),
                None => match cx.def.and_then(|def| self.fn_binder_set(def, name)) {
                    Some(set) if self.closed(set) => vec![set],
                    _ => Vec::new(),
                },
            },
        }
    }

    fn param_key(
        &self,
        f: &'m Expr,
        key: &'m Expr,
        cx: &Cx<'_, 'm>,
    ) -> Option<(&'m Def, usize, usize)> {
        let def = cx.def?;
        let free = |name: &str| {
            !cx.lets.iter().any(|known| known.0 == name) && lookup(cx.env, name).is_none()
        };
        let param = |e: &Expr| match &e.kind {
            Kind::Name(name, args) if args.is_empty() && free(name) => {
                def.params.iter().position(|(param, _)| param == name)
            }
            _ => None,
        };
        let function = param(f)?;
        let Kind::Name(name, args) = &key.kind else {
            return None;
        };
        if !args.is_empty() {
            return None;
        }
        let known = cx.lets.iter().rev().find(|known| known.0 == name)?;
        let set = match (known.2, known.1.map(|value| &value.kind)) {
            (Some(set), _) => set,
            (None, Some(Kind::Choose(binder, _))) => binder.domain.as_ref()?,
            _ => return None,
        };
        let set = param(set)?;
        (set != function).then_some((def, function, set))
    }

    fn shape_at(&self, f: &'m Expr, cx: &Cx<'_, 'm>, depth: usize) -> Shape<'m> {
        if depth > 16 {
            return Shape::Any;
        }
        match &f.kind {
            Kind::Name(name, args) if args.is_empty() => {
                if let Some(known) = cx.lets.iter().rev().find(|known| known.0 == name) {
                    return match (known.1, known.2) {
                        (Some(value), _) => self.shape_at(value, cx, depth + 1),
                        (None, Some(set)) => self.set_elements(set, cx, depth + 1),
                        (None, None) => Shape::Any,
                    };
                }
                match lookup(cx.env, name) {
                    Some(Bind::Macro(value, defined)) => {
                        let inner = Cx {
                            lets: &[],
                            env: defined,
                            def: None,
                            falses: &[],
                        };
                        return self.shape_at(value, &inner, depth + 1);
                    }
                    Some(Bind::Function(def, _)) => return self.function_shape(def),
                    Some(_) => return Shape::Any,
                    None => {}
                }
                if cx
                    .def
                    .is_some_and(|def| def.params.iter().any(|(param, _)| param == name))
                {
                    return Shape::Any;
                }
                match self.model.global(name, &f.at) {
                    Ok(Global::Var(variable)) => self.var_facts(variable, cx.env),
                    Ok(Global::Def(def)) if def.params.is_empty() => match &def.body {
                        DefBody::Expr(body) => self.shape_of(body, &[], &Vec::new(), None, 0),
                        DefBody::Function(..) => self.function_shape(def),
                        DefBody::Instance(_) => Shape::Any,
                    },
                    _ => Shape::Any,
                }
            }
            Kind::Prime(inner) => match self.var_of(inner, cx.env) {
                Some(variable) => self.var_shape(variable),
                None => Shape::Any,
            },
            Kind::Apply(g, _) => match self.shape_at(g, cx, depth + 1) {
                Shape::Fn(_, inner) => *inner,
                _ => Shape::Any,
            },
            Kind::Field(g, field) => match self.shape_at(g, cx, depth + 1) {
                Shape::Rec(fields) => fields.get(field).cloned().unwrap_or(Shape::Any),
                _ => Shape::Any,
            },
            _ => Shape::Any,
        }
    }

    fn set_elements(&self, set: &'m Expr, cx: &Cx<'_, 'm>, depth: usize) -> Shape<'m> {
        if self.closed(set) {
            return self.elements_of(set, 0);
        }
        match self.shape_at(set, cx, depth) {
            Shape::Elems(Some(within)) => self.elements_of(within, 0),
            Shape::Set(inner) => *inner,
            _ => Shape::Any,
        }
    }

    fn function_shape(&self, def: &'m Def) -> Shape<'m> {
        let DefBody::Function(binders, _) = &def.body else {
            return Shape::Any;
        };
        let mut sets = Vec::new();
        for binder in binders {
            match &binder.domain {
                Some(set) if self.closed(set) => sets.push(set),
                _ => return Shape::Any,
            }
        }
        Shape::Fn(sets, Box::new(Shape::Any))
    }

    pub(super) fn walk_sets(&self, set: &'m Expr, w: &Walk<'m>, depth: usize) -> Vec<&'m Expr> {
        if depth > 16 {
            return Vec::new();
        }
        if let Kind::Name(name, args) = &set.kind
            && args.is_empty()
        {
            if let Some(known) = w.lets.iter().rev().find(|known| known.0 == name) {
                return match known.1 {
                    Some(value) => self.walk_sets(value, w, depth + 1),
                    None => Vec::new(),
                };
            }
            if lookup(&w.env, name).is_some() {
                return self.closed_sets(set, &w.env);
            }
        }
        let local = |name: &str| {
            w.lets.iter().any(|known| known.0 == name)
                || lookup(&w.env, name).is_some()
                || w.def
                    .is_some_and(|def| def.params.iter().any(|(param, _)| param == name))
        };
        self.supersets(set, &local, 0)
    }

    fn witness(&self, binder: &'m Binder, body: &'m Expr, w: &Walk<'m>) -> bool {
        if self.extreme_witness(binder, body, &w.env) {
            return true;
        }
        if matches!(body.kind, Kind::Bool(true))
            && binder.domain.as_ref().is_some_and(|set| {
                self.nonempty_value(set)
                    || w.guards
                        .iter()
                        .chain(&env_guards(&w.env))
                        .any(|guard| not_empty(guard, set))
            })
        {
            return true;
        }
        let around = env_guards(&w.env);
        w.guards
            .iter()
            .chain(&around)
            .any(|guard| match &guard.kind {
                Kind::Quant(false, binders, inner) => {
                    binders.len() == 1 && same_binder(&binders[0], binder) && same_text(inner, body)
                }
                _ => false,
            })
    }
}

fn not_empty(guard: &Expr, set: &Expr) -> bool {
    let empty_test = |e: &Expr, op: &str| match &e.kind {
        Kind::Binary(found, x, y) if found == op => {
            let empty = |e: &Expr| matches!(&e.kind, Kind::SetEnum(items) if items.is_empty());
            (empty(y) && same_text(x, set)) || (empty(x) && same_text(y, set))
        }
        _ => false,
    };
    match &guard.kind {
        Kind::Binary(..) => empty_test(guard, "#"),
        Kind::Unary(op, inner) => op == "~" && empty_test(inner, "="),
        Kind::If(c, _, _) => empty_test(c, "="),
        _ => false,
    }
}

pub(super) fn env_guards<'m>(env: &Env<'m>) -> Vec<&'m Expr> {
    let mut out = Vec::new();
    let mut bound: Vec<&str> = Vec::new();
    let mut frame = env.as_ref();
    while let Some(current) = frame {
        match &current.bind {
            Bind::Guard(guard) => {
                let mut stack = vec![*guard];
                let mut rebound = false;
                while let Some(e) = stack.pop() {
                    if let Kind::Name(name, _) = &e.kind {
                        rebound |= bound.contains(&name.as_str());
                    }
                    stack.extend(children(e));
                }
                if !rebound {
                    out.push(*guard);
                }
            }
            _ => bound.push(&current.name),
        }
        frame = current.parent.as_ref();
    }
    out
}

fn same_binder(a: &Binder, b: &Binder) -> bool {
    let names = |binder: &Binder| match &binder.pattern {
        Pattern::Name(name) => vec![name.clone()],
        Pattern::Tuple(names) => names.clone(),
    };
    names(a) == names(b)
        && match (&a.domain, &b.domain) {
            (Some(x), Some(y)) => same_text(x, y),
            _ => false,
        }
}

pub(super) fn same_text(a: &Expr, b: &Expr) -> bool {
    let (x, y) = (children(a), children(b));
    label(a) == label(b) && x.len() == y.len() && x.iter().zip(&y).all(|(p, q)| same_text(p, q))
}

fn label(e: &Expr) -> String {
    let names = |binders: &[Binder]| {
        binders
            .iter()
            .map(|binder| match &binder.pattern {
                Pattern::Name(name) => name.clone(),
                Pattern::Tuple(names) => format!("<<{}>>", names.join(",")),
            })
            .collect::<Vec<_>>()
            .join(",")
    };
    match &e.kind {
        Kind::Num(n) => format!("num {n}"),
        Kind::Str(s) => format!("str {s:?}"),
        Kind::Bool(b) => format!("bool {b}"),
        Kind::Name(name, args) => format!("name {name} {}", args.len()),
        Kind::Unary(op, _) => format!("unary {op}"),
        Kind::Binary(op, _, _) => format!("binary {op}"),
        Kind::Junction(and, items) => format!("junction {and} {}", items.len()),
        Kind::Quant(all, binders, _) => format!("quant {all} {}", names(binders)),
        Kind::Choose(binder, _) => format!("choose {}", names(std::slice::from_ref(binder))),
        Kind::SetFilter(binder, _) => format!("filter {}", names(std::slice::from_ref(binder))),
        Kind::SetMap(_, binders) => format!("map {}", names(binders)),
        Kind::FnCons(binders, _) => format!("fncons {}", names(binders)),
        Kind::Field(_, field) => format!("field {field}"),
        Kind::Record(fields) | Kind::RecordSet(fields) => format!(
            "record {} {}",
            matches!(e.kind, Kind::Record(_)),
            fields
                .iter()
                .map(|(field, _)| field.as_str())
                .collect::<Vec<_>>()
                .join(",")
        ),
        Kind::SetEnum(items) | Kind::Tuple(items) => {
            format!("items {} {}", matches!(e.kind, Kind::Tuple(_)), items.len())
        }
        Kind::Let(..) | Kind::Except(..) | Kind::Lambda(..) | Kind::Through(..) => {
            format!("{:p}", e)
        }
        other => format!("{:?}", std::mem::discriminant(other)),
    }
}
