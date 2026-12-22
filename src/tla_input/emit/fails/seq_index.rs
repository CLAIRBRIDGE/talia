use super::super::super::ast::{Expr, Kind};
use super::super::super::table_keys::spells;
use super::super::stops::Walk;
use super::super::{Bind, Emitter, lookup};

impl<'m> Emitter<'m> {
    pub(super) fn index_in_range(
        &self,
        s: &'m Expr,
        index: &'m Expr,
        domain: &dyn Fn(&str) -> Option<&'m Expr>,
        w: &Walk<'m>,
    ) -> bool {
        if in_range(s, index, domain) {
            return true;
        }
        if !self.fixed_name(s, w) {
            return false;
        }
        offset_in_range(s, index, domain) || self.after_length_test(s, index, w)
    }

    fn after_length_test(&self, s: &'m Expr, index: &'m Expr, w: &Walk<'m>) -> bool {
        let first = matches!(index.kind, Kind::Num(1));
        if !first && !is_len(index, s) {
            return false;
        }
        let around = super::env_guards(&w.env);
        w.guards
            .iter()
            .chain(&around)
            .any(|guard| non_empty_test(guard, s))
    }

    fn fixed_name(&self, s: &'m Expr, w: &Walk<'m>) -> bool {
        let Kind::Name(name, none) = &s.kind else {
            return false;
        };
        if !none.is_empty() {
            return false;
        }
        if let Some(known) = w.lets.iter().rev().find(|known| known.0 == name) {
            return known.1.is_none() && known.2.is_some();
        }
        if let Some(bind) = lookup(&w.env, name) {
            return matches!(bind, Bind::Name(..));
        }
        w.def.is_some_and(|def| {
            def.params
                .iter()
                .position(|(param, _)| param == name)
                .is_some_and(|index| self.param_bound(def, index, 0))
        })
    }
}

pub(super) fn in_range<'m>(
    s: &Expr,
    index: &Expr,
    domain: &dyn Fn(&str) -> Option<&'m Expr>,
) -> bool {
    let (Kind::Name(list, none), Kind::Name(bound, no_args)) = (&s.kind, &index.kind) else {
        return false;
    };
    if !none.is_empty() || !no_args.is_empty() {
        return false;
    }
    let same =
        |e: &Expr| matches!(&e.kind, Kind::Name(name, args) if name == list && args.is_empty());
    match domain(bound).map(|d| &d.kind) {
        Some(Kind::Unary(op, of)) => op == "DOMAIN" && same(of),
        Some(Kind::Binary(op, low, high)) if op == ".." => {
            matches!(low.kind, Kind::Num(1))
                && matches!(&high.kind, Kind::Name(len, args) if spells(len, "Len") && args.len() == 1 && same(&args[0]))
        }
        _ => false,
    }
}

fn offset_in_range<'m>(s: &Expr, index: &Expr, domain: &dyn Fn(&str) -> Option<&'m Expr>) -> bool {
    let name = |e: &Expr| match &e.kind {
        Kind::Name(name, none) if none.is_empty() => Some(name.clone()),
        _ => None,
    };
    let (bound, d) = match &index.kind {
        Kind::Binary(op, i, k) if op == "+" || op == "-" => match (name(i), &k.kind) {
            (Some(bound), Kind::Num(k)) => (bound, if op == "+" { *k } else { -*k }),
            _ => return false,
        },
        _ => match name(index) {
            Some(bound) => (bound, 0),
            None => return false,
        },
    };
    let Some(Kind::Binary(op, low, high)) = domain(&bound).map(|set| &set.kind) else {
        return false;
    };
    let Kind::Num(a) = low.kind else {
        return false;
    };
    let c = match &high.kind {
        _ if is_len(high, s) => 0,
        Kind::Binary(sign, len, c) if (sign == "-" || sign == "+") && is_len(len, s) => {
            match c.kind {
                Kind::Num(c) if sign == "-" => c,
                Kind::Num(c) => -c,
                _ => return false,
            }
        }
        _ => return false,
    };
    op == ".." && a + d >= 1 && d <= c
}

fn is_len(e: &Expr, s: &Expr) -> bool {
    let Kind::Name(list, _) = &s.kind else {
        return false;
    };
    matches!(&e.kind, Kind::Name(len, args) if spells(len, "Len") && matches!(args.as_slice(),
        [arg] if matches!(&arg.kind, Kind::Name(name, none) if name == list && none.is_empty())))
}

fn non_empty_test(guard: &Expr, s: &Expr) -> bool {
    let Kind::Binary(op, a, b) = &guard.kind else {
        return false;
    };
    let num = |e: &Expr, n: i64| matches!(e.kind, Kind::Num(k) if k == n);
    let empty = |e: &Expr| matches!(&e.kind, Kind::Tuple(items) if items.is_empty());
    let same = |e: &Expr| matches!((&e.kind, &s.kind), (Kind::Name(x, p), Kind::Name(y, q)) if x == y && p.is_empty() && q.is_empty());
    match op.as_str() {
        ">" => is_len(a, s) && num(b, 0),
        ">=" | "\\geq" => is_len(a, s) && num(b, 1),
        "<" => num(a, 0) && is_len(b, s),
        "<=" | "\\leq" | "=<" => num(a, 1) && is_len(b, s),
        "#" | "/=" => (is_len(a, s) && num(b, 0)) || (same(a) && empty(b)),
        _ => false,
    }
}
