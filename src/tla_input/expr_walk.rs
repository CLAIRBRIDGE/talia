use super::Place;
use super::ast::{DefBody, Expr, Kind, PathStep};

pub(super) fn children(e: &Expr) -> Vec<&Expr> {
    let mut out: Vec<&Expr> = Vec::new();
    match &e.kind {
        Kind::Name(_, args) | Kind::Through(_, args) => out.extend(args),
        Kind::Unary(_, a)
        | Kind::Prime(a)
        | Kind::Field(a, _)
        | Kind::Unchanged(a)
        | Kind::Enabled(a)
        | Kind::Always(a)
        | Kind::Eventually(a)
        | Kind::Lambda(_, a) => out.push(a),
        Kind::Binary(_, a, b) | Kind::FnSet(a, b) | Kind::Action(_, a, b) | Kind::Fair(_, a, b) => {
            out.push(a);
            out.push(b);
        }
        Kind::Junction(_, items) | Kind::SetEnum(items) | Kind::Tuple(items) => out.extend(items),
        Kind::Apply(f, args) => {
            out.push(f);
            out.extend(args);
        }
        Kind::SetFilter(binder, body) | Kind::Choose(binder, body) => {
            out.extend(binder.domain.as_ref());
            out.push(body);
        }
        Kind::SetMap(body, binders)
        | Kind::FnCons(binders, body)
        | Kind::Quant(_, binders, body) => {
            out.extend(binders.iter().filter_map(|b| b.domain.as_ref()));
            out.push(body);
        }
        Kind::Record(fields) | Kind::RecordSet(fields) => out.extend(fields.iter().map(|(_, v)| v)),
        Kind::Except(base, updates) => {
            out.push(base);
            for (path, value) in updates {
                for step in path {
                    if let PathStep::Index(keys) = step {
                        out.extend(keys);
                    }
                }
                out.push(value);
            }
        }
        Kind::If(c, a, b) => {
            out.push(c);
            out.push(a);
            out.push(b);
        }
        Kind::Case(arms, other) => {
            for (guard, value) in arms {
                out.push(guard);
                out.push(value);
            }
            out.extend(other.as_deref());
        }
        Kind::Let(defs, body) => {
            for def in defs {
                match &def.body {
                    DefBody::Expr(v) => out.push(v),
                    DefBody::Function(binders, v) => {
                        out.extend(binders.iter().filter_map(|b| b.domain.as_ref()));
                        out.push(v);
                    }
                    DefBody::Instance(_) => {}
                }
            }
            out.push(body);
        }
        Kind::Num(_)
        | Kind::Str(_)
        | Kind::Bool(_)
        | Kind::At
        | Kind::Unsupported(_)
        | Kind::OpArg(_) => {}
    }
    out
}

pub(super) fn children_mut(e: &mut Expr) -> Vec<&mut Expr> {
    let mut out: Vec<&mut Expr> = Vec::new();
    match &mut e.kind {
        Kind::Name(_, args) | Kind::Through(_, args) => out.extend(args.iter_mut()),
        Kind::Unary(_, a)
        | Kind::Prime(a)
        | Kind::Field(a, _)
        | Kind::Unchanged(a)
        | Kind::Enabled(a)
        | Kind::Always(a)
        | Kind::Eventually(a)
        | Kind::Lambda(_, a) => out.push(a),
        Kind::Binary(_, a, b) | Kind::FnSet(a, b) | Kind::Action(_, a, b) | Kind::Fair(_, a, b) => {
            out.push(a);
            out.push(b);
        }
        Kind::Junction(_, items) | Kind::SetEnum(items) | Kind::Tuple(items) => {
            out.extend(items.iter_mut())
        }
        Kind::Apply(f, args) => {
            out.push(f);
            out.extend(args.iter_mut());
        }
        Kind::SetFilter(binder, body) | Kind::Choose(binder, body) => {
            out.extend(binder.domain.as_mut());
            out.push(body);
        }
        Kind::SetMap(body, binders)
        | Kind::FnCons(binders, body)
        | Kind::Quant(_, binders, body) => {
            out.extend(binders.iter_mut().filter_map(|b| b.domain.as_mut()));
            out.push(body);
        }
        Kind::Record(fields) | Kind::RecordSet(fields) => {
            out.extend(fields.iter_mut().map(|(_, v)| v))
        }
        Kind::Except(base, updates) => {
            out.push(base);
            for (path, value) in updates.iter_mut() {
                for step in path.iter_mut() {
                    if let PathStep::Index(keys) = step {
                        out.extend(keys.iter_mut());
                    }
                }
                out.push(value);
            }
        }
        Kind::If(c, a, b) => {
            out.push(c);
            out.push(a);
            out.push(b);
        }
        Kind::Case(arms, other) => {
            for (guard, value) in arms.iter_mut() {
                out.push(guard);
                out.push(value);
            }
            out.extend(other.as_deref_mut());
        }
        Kind::Let(defs, body) => {
            for def in defs.iter_mut() {
                match &mut def.body {
                    DefBody::Expr(v) => out.push(v),
                    DefBody::Function(binders, v) => {
                        out.extend(binders.iter_mut().filter_map(|b| b.domain.as_mut()));
                        out.push(v);
                    }
                    DefBody::Instance(_) => {}
                }
            }
            out.push(body);
        }
        Kind::Num(_)
        | Kind::Str(_)
        | Kind::Bool(_)
        | Kind::At
        | Kind::Unsupported(_)
        | Kind::OpArg(_) => {}
    }
    out
}

pub(super) fn first_temporal_expr(e: &Expr) -> Option<Place> {
    match &e.kind {
        Kind::Prime(_)
        | Kind::Unchanged(_)
        | Kind::Enabled(_)
        | Kind::Action(..)
        | Kind::Fair(..)
        | Kind::Always(_)
        | Kind::Eventually(_) => Some(e.at.clone()),
        _ => children(e).into_iter().find_map(first_temporal_expr),
    }
}

pub(super) fn names_in(e: &Expr, f: &mut dyn FnMut(&str)) {
    match &e.kind {
        Kind::Name(name, _) => f(name),
        Kind::Through(path, _) => f(&path[0]),
        _ => {}
    }
    for child in children(e) {
        names_in(child, f);
    }
}
