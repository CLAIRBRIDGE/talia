use super::ast::{Def, DefBody, Expr, Kind};
use super::emit::stmt::children;

pub(super) fn shrinks(def: &Def, args: &[Expr]) -> bool {
    let DefBody::Expr(body) = &def.body else {
        return false;
    };
    def.params
        .iter()
        .zip(args)
        .any(|((param, _), arg)| shrinks_param(param, arg, body))
}

fn is_name(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, Kind::Name(found, args) if found == name && args.is_empty())
}

fn shrinks_param(param: &str, arg: &Expr, body: &Expr) -> bool {
    match &arg.kind {
        Kind::Binary(op, left, right) if op == "-" && is_name(left, param) => {
            matches!(right.kind, Kind::Num(k) if k > 0)
        }
        Kind::Name(name, items) if super::table_keys::spells(name, "Tail") && items.len() == 1 => {
            is_name(&items[0], param)
        }
        Kind::Binary(op, left, right) if op == "\\" && is_name(left, param) => match &right.kind {
            Kind::SetEnum(items) if items.len() == 1 => match &items[0].kind {
                Kind::Choose(binder, _) => {
                    binder.domain.as_ref().is_some_and(|d| is_name(d, param))
                }
                Kind::Name(chosen, none) if none.is_empty() => chosen_from(body, chosen, param),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }
}

fn chosen_from(body: &Expr, name: &str, param: &str) -> bool {
    if let Kind::Let(defs, _) = &body.kind {
        let found = defs.iter().any(|def| {
            def.name == name
                && def.params.is_empty()
                && matches!(&def.body, DefBody::Expr(value)
                    if matches!(&value.kind, Kind::Choose(binder, _)
                        if binder.domain.as_ref().is_some_and(|d| is_name(d, param))))
        });
        if found {
            return true;
        }
    }
    children(body)
        .into_iter()
        .any(|child| chosen_from(child, name, param))
}

pub(super) fn proven_measure(def: &Def) -> Option<String> {
    let DefBody::Expr(body) = &def.body else {
        return None;
    };
    def.params
        .iter()
        .enumerate()
        .find_map(|(index, (param, _))| {
            let call = Call {
                f: &def.name,
                param,
                index,
                arity: def.params.len(),
            };
            let mut divides = false;
            (call.all_decrease(body, false, &mut divides) && divides).then(|| param.clone())
        })
}

struct Call<'a> {
    f: &'a str,
    param: &'a str,
    index: usize,
    arity: usize,
}

impl Call<'_> {
    fn base(&self, c: &Expr) -> Option<bool> {
        let Kind::Binary(op, a, b) = &c.kind else {
            return None;
        };
        let num = |e: &Expr| match e.kind {
            Kind::Num(n) => Some(n),
            _ => None,
        };
        if is_name(a, self.param) {
            match (op.as_str(), num(b)?) {
                ("=", 0) | ("<=" | "=<" | "\\leq", 0) | ("<", 1) => Some(true),
                ("#" | "/=", 0) | (">", 0) | (">=" | "\\geq", 1) => Some(false),
                _ => None,
            }
        } else if is_name(b, self.param) {
            match (op.as_str(), num(a)?) {
                ("=", 0) => Some(true),
                ("#" | "/=", 0) | ("<", 0) => Some(false),
                _ => None,
            }
        } else {
            None
        }
    }

    fn all_decrease(&self, e: &Expr, guarded: bool, divides: &mut bool) -> bool {
        match &e.kind {
            Kind::If(c, a, b) => {
                let (then_guard, else_guard) = match self.base(c) {
                    Some(true) => (guarded, true),
                    Some(false) => (true, guarded),
                    None => (guarded, guarded),
                };
                self.all_decrease(c, guarded, divides)
                    && self.all_decrease(a, then_guard, divides)
                    && self.all_decrease(b, else_guard, divides)
            }
            Kind::Name(name, args) if name == self.f && args.len() == self.arity => {
                let ok = match &args[self.index].kind {
                    Kind::Binary(op, left, right) if is_name(left, self.param) => {
                        match (op.as_str(), &right.kind) {
                            ("\\div", Kind::Num(k)) if *k >= 2 && guarded => {
                                *divides = true;
                                true
                            }
                            ("-", Kind::Num(k)) => *k >= 1,
                            _ => false,
                        }
                    }
                    _ => false,
                };
                ok && args
                    .iter()
                    .all(|arg| self.all_decrease(arg, guarded, divides))
            }
            _ => children(e)
                .into_iter()
                .all(|child| self.all_decrease(child, guarded, divides)),
        }
    }
}
