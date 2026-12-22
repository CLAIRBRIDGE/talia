use super::super::ast::{Binder, Def, DefBody, Expr, Kind, Pattern};
use super::super::cfg::Value;
use super::super::scope::Global;
use super::domains::Shape;
use super::stops::Let;
use super::{Bind, Emitter, Env};

pub(super) const FACT: &str = "\u{1}fact";

impl<'m> Emitter<'m> {
    pub(super) fn map_product(&self, set: &'m Expr) -> Option<Vec<&'m Expr>> {
        let Kind::SetMap(value, binders) = &self.expand(set).kind else {
            return None;
        };
        let Kind::Tuple(items) = &value.kind else {
            return None;
        };
        let mut bound: Vec<(&str, &'m Expr)> = Vec::new();
        for binder in binders {
            let (Pattern::Name(name), Some(domain)) = (&binder.pattern, &binder.domain) else {
                return None;
            };
            bound.push((name, domain));
        }
        if items.len() != bound.len() {
            return None;
        }
        let names: Vec<&str> = bound.iter().map(|(name, _)| *name).collect();
        let mut parts = Vec::new();
        for item in items {
            let Kind::Name(name, args) = &item.kind else {
                return None;
            };
            let position = names.iter().position(|known| known == name)?;
            if !args.is_empty() || names.iter().filter(|known| *known == name).count() != 1 {
                return None;
            }
            parts.push(bound[position].1);
        }
        let mut sorted = names.clone();
        sorted.sort_unstable();
        sorted.dedup();
        let reads_bound = parts
            .iter()
            .any(|part| super::dom_sets::mentions(part, &|name| names.contains(&name)));
        (sorted.len() == names.len() && !reads_bound).then_some(parts)
    }

    pub(super) fn fn_binder_set(&self, def: &'m Def, name: &str) -> Option<&'m Expr> {
        let DefBody::Function(binders, _) = &def.body else {
            return None;
        };
        for binder in binders {
            let domain = binder.domain.as_ref()?;
            match &binder.pattern {
                Pattern::Name(known) if known == name => return Some(domain),
                Pattern::Tuple(names) => {
                    if let Some(index) = names.iter().position(|known| known == name) {
                        let parts = self.product_parts(domain)?;
                        return (parts.len() == names.len()).then(|| &parts[index]);
                    }
                }
                _ => {}
            }
        }
        None
    }

    pub(super) fn range_in(
        &self,
        key: &'m Expr,
        set: &'m Expr,
        lets: &[Let<'m>],
        def: Option<&'m Def>,
        falses: &[(&'m Expr, usize)],
    ) -> bool {
        let Kind::Name(name, args) = &key.kind else {
            return false;
        };
        let Some((low, high)) = self.const_range(set) else {
            return false;
        };
        if !args.is_empty() {
            return false;
        }
        let bound = match lets.iter().rposition(|known| known.0 == name) {
            Some(index) => lets[index].2,
            None => def.and_then(|def| self.fn_binder_set(def, name)),
        };
        let Some((mut lo, mut hi)) = bound.and_then(|bound| self.const_range(bound)) else {
            return false;
        };
        for (part, depth) in falses {
            if lets[(*depth).min(lets.len())..]
                .iter()
                .any(|known| known.0 == name)
            {
                continue;
            }
            let Kind::Binary(op, a, b) = &part.kind else {
                continue;
            };
            let is_key =
                |e: &Expr| matches!(&e.kind, Kind::Name(n, none) if n == name && none.is_empty());
            let (op, c) = if is_key(a) {
                (op.as_str(), self.int_const(b, 0))
            } else if is_key(b) {
                let flipped = match op.as_str() {
                    "<" => ">",
                    ">" => "<",
                    "<=" | "=<" => ">=",
                    ">=" => "<=",
                    other => other,
                };
                (flipped, self.int_const(a, 0))
            } else {
                continue;
            };
            let Some(c) = c else { continue };
            match op {
                "=" if c == lo => lo += 1,
                "=" if c == hi => hi -= 1,
                ">" => hi = hi.min(c),
                ">=" => hi = hi.min(c - 1),
                "<" => lo = lo.max(c),
                "<=" | "=<" => lo = lo.max(c + 1),
                "#" | "/=" => {
                    lo = lo.max(c);
                    hi = hi.min(c);
                }
                _ => {}
            }
        }
        lo > hi || (low <= lo && hi <= high)
    }

    pub(super) fn positive(&self, e: &Expr, shadowed: &dyn Fn(&str) -> bool) -> bool {
        match &e.kind {
            Kind::Num(n) => *n > 0,
            Kind::Name(name, args) if args.is_empty() && !shadowed(name) => {
                matches!(
                    self.model.global(name, &e.at),
                    Ok(Global::Const(_, Value::Int(n))) if *n > 0
                )
            }
            _ => false,
        }
    }

    pub(super) fn int_in_range(&self, key: &'m Expr, set: &'m Expr, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        let Some(k) = self.int_const(key, 0) else {
            return false;
        };
        match &self.expand(set).kind {
            Kind::Binary(op, a, b) if op == "\\cup" => {
                self.int_in_range(key, a, depth + 1) || self.int_in_range(key, b, depth + 1)
            }
            _ => self
                .const_range(set)
                .is_some_and(|(low, high)| low <= k && k <= high),
        }
    }

    pub(super) fn mod_in_range(&self, key: &'m Expr, set: &'m Expr, lets: &[Let<'m>]) -> bool {
        let Some((low, high)) = self.const_range(set) else {
            return false;
        };
        let mut e = key;
        let mut lets = lets;
        for _ in 0..16 {
            match &e.kind {
                Kind::Binary(op, _, divisor) if op == "%" => {
                    return self
                        .int_const(divisor, 0)
                        .is_some_and(|n| n > 0 && low <= 0 && n - 1 <= high);
                }
                Kind::Name(name, args) => {
                    if let Some(index) = lets.iter().rposition(|known| known.0 == name) {
                        match lets[index].1 {
                            Some(value) if args.is_empty() => {
                                e = value;
                                lets = &lets[..index];
                                continue;
                            }
                            _ => return false,
                        }
                    }
                    match self.model.global(name, &e.at) {
                        Ok(Global::Def(def)) if def.params.len() == args.len() => match &def.body {
                            DefBody::Expr(body) => {
                                e = body;
                                lets = &[];
                                if let Kind::Binary(op, _, divisor) = &body.kind
                                    && op == "%"
                                    && def.params.iter().any(|(param, _)| {
                                        super::dom_sets::mentions(divisor, &|name| {
                                            name == param.as_str()
                                        })
                                    })
                                {
                                    return false;
                                }
                            }
                            _ => return false,
                        },
                        _ => return false,
                    }
                }
                _ => return false,
            }
        }
        false
    }

    pub(super) fn extreme_witness(
        &self,
        binder: &'m Binder,
        body: &'m Expr,
        env: &Env<'m>,
    ) -> bool {
        let (Pattern::Name(x), Some(set)) = (&binder.pattern, &binder.domain) else {
            return false;
        };
        let Kind::Quant(true, binders, inner) = &body.kind else {
            return false;
        };
        let [other] = binders.as_slice() else {
            return false;
        };
        let (Pattern::Name(y), Some(again)) = (&other.pattern, &other.domain) else {
            return false;
        };
        if x == y || !super::fails::same_text(set, again) {
            return false;
        }
        let Kind::Binary(op, a, b) = &inner.kind else {
            return false;
        };
        let names = |e: &Expr| match &e.kind {
            Kind::Name(name, args) if args.is_empty() => Some(name.clone()),
            _ => None,
        };
        let pair = (names(a), names(b));
        if !["<=", ">=", "\\leq", "\\geq", "=<"].contains(&op.as_str())
            || !(pair == (Some(x.clone()), Some(y.clone()))
                || pair == (Some(y.clone()), Some(x.clone())))
        {
            return false;
        }
        let value = match &set.kind {
            Kind::Name(name, args) if args.is_empty() => match super::lookup(env, name) {
                Some(Bind::Macro(value, _)) => *value,
                Some(_) => return false,
                None => set,
            },
            _ => set,
        };
        self.closed(value)
            && self.nonempty_value(value)
            && matches!(self.ty_of(value), super::super::types::Ty::Set(item) if *item == super::super::types::Ty::Int)
    }

    fn const_range(&self, set: &'m Expr) -> Option<(i64, i64)> {
        match &self.expand(set).kind {
            Kind::Binary(op, low, high) if op == ".." => {
                Some((self.int_const(low, 0)?, self.int_const(high, 0)?))
            }
            _ => None,
        }
    }

    pub(super) fn int_const(&self, e: &'m Expr, depth: usize) -> Option<i64> {
        if depth > 16 {
            return None;
        }
        match &e.kind {
            Kind::Num(n) => Some(*n),
            Kind::Name(name, args) if args.is_empty() => match self.model.global(name, &e.at) {
                Ok(Global::Const(_, Value::Int(n))) => Some(*n),
                Ok(Global::Def(_)) => self.int_const(self.zero_def(e)?, depth + 1),
                _ => None,
            },
            Kind::Binary(op, a, b) if op == "+" || op == "-" => {
                let (a, b) = (self.int_const(a, depth + 1)?, self.int_const(b, depth + 1)?);
                if op == "+" {
                    a.checked_add(b)
                } else {
                    a.checked_sub(b)
                }
            }
            Kind::Unary(op, a) if op == "-" => self.int_const(a, depth + 1)?.checked_neg(),
            _ => None,
        }
    }

    pub(super) fn elements_of(&self, set: &'m Expr, depth: usize) -> Shape<'m> {
        if depth > 16 {
            return Shape::Any;
        }
        match &self.expand(set).kind {
            Kind::FnSet(domain, _) if self.closed(domain) => {
                Shape::Fn(vec![domain], Box::new(Shape::Any))
            }
            Kind::RecordSet(fields) => Shape::Rec(
                fields
                    .iter()
                    .map(|(field, within)| (field.clone(), self.elements_of(within, depth + 1)))
                    .collect(),
            ),
            Kind::Unary(op, within) if op == "SUBSET" && self.closed(within) => {
                Shape::Elems(Some(within))
            }
            Kind::Binary(op, a, b) if op == "\\cup" => self.meet(
                &self.elements_of(a, depth + 1),
                &self.elements_of(b, depth + 1),
            ),
            _ if self.closed(set) => Shape::In(set),
            _ => Shape::Any,
        }
    }

    pub(super) fn var_facts(&self, variable: usize, env: &Env<'m>) -> Shape<'m> {
        match self.var_shape(variable) {
            Shape::Any => self.fact_shape(variable, env),
            Shape::Set(inner) => match self.fact_shape(variable, env) {
                Shape::Elems(Some(within)) => {
                    Shape::Set(Box::new(both(*inner, self.elements_of(within, 0))))
                }
                _ => Shape::Set(inner),
            },
            shape => shape,
        }
    }

    pub(super) fn fact_shape(&self, variable: usize, env: &Env<'m>) -> Shape<'m> {
        let mut facts = Vec::new();
        let mut frame = env.as_ref();
        while let Some(current) = frame {
            if let (FACT, Bind::Guard(guard)) = (current.name.as_str(), &current.bind) {
                self.member_facts(guard, &mut facts, 0);
            }
            frame = current.parent.as_ref();
        }
        facts
            .into_iter()
            .filter(|(known, _)| *known == variable)
            .map(|(_, set)| self.elements_of(set, 0))
            .find(|shape| !matches!(shape, Shape::Any))
            .unwrap_or(Shape::Any)
    }

    fn member_facts(&self, e: &'m Expr, out: &mut Vec<(usize, &'m Expr)>, depth: usize) {
        if depth > 8 {
            return;
        }
        match &e.kind {
            Kind::Junction(true, items) => {
                for item in items {
                    self.member_facts(item, out, depth + 1);
                }
            }
            Kind::Binary(op, lhs, set) if op == "\\in" && self.closed(set) => {
                if let Some(variable) = self.var_of(lhs, &None) {
                    out.push((variable, set));
                }
            }
            Kind::Name(..) => {
                if let Some(body) = self.zero_def(e) {
                    self.member_facts(body, out, depth + 1);
                }
            }
            _ => {}
        }
    }
}

fn both<'m>(a: Shape<'m>, b: Shape<'m>) -> Shape<'m> {
    match (a, b) {
        (Shape::Any, b) => b,
        (Shape::Rec(mut fields), Shape::Rec(other)) => {
            for (name, shape) in other {
                let known = fields.remove(&name).unwrap_or(Shape::Any);
                fields.insert(name, both(known, shape));
            }
            Shape::Rec(fields)
        }
        (Shape::Set(a), Shape::Set(b)) => Shape::Set(Box::new(both(*a, *b))),
        (a, _) => a,
    }
}
