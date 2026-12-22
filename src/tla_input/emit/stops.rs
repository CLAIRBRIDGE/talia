use super::super::ast::{Binder, Def, DefBody, Expr, Kind, Pattern};
use super::records::{Fact, Literals};
use super::stmt::children;
use super::{Bind, Emitter, Env, lookup};

pub(super) type Let<'m> = (&'m str, Option<&'m Expr>, Option<&'m Expr>, Vec<&'m Expr>);

pub(super) struct Walk<'m> {
    pub(super) seen: Vec<String>,
    pub(super) literals: Option<Literals>,
    pub(super) lets: Vec<Let<'m>>,
    pub(super) env: Env<'m>,
    pub(super) def: Option<&'m Def>,
    pub(super) guards: Vec<&'m Expr>,
    pub(super) falses: Vec<(&'m Expr, usize)>,
}

thread_local! {
    static STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(in crate::tla_input) fn walk_steps() -> u64 {
    STEPS.with(std::cell::Cell::get)
}

impl<'m> Emitter<'m> {
    pub(super) fn stops(&self, e: &'m Expr, facts: &[Fact], w: &mut Walk<'m>) -> bool {
        STEPS.with(|steps| steps.set(steps.get() + 1));
        if self.fails(e, w) || self.checked_read(e) {
            return true;
        }
        let with = |extra: Vec<Fact>| {
            let mut all = facts.to_vec();
            all.extend(extra);
            all
        };
        match &e.kind {
            Kind::Case(_, None) => return true,
            Kind::Case(arms, Some(other)) => {
                for (guard, value) in arms {
                    if self.guard_stops(guard, facts, w) || self.stops(value, facts, w) {
                        return true;
                    }
                }
                return self.stops(other, facts, w);
            }
            Kind::Field(record, field)
                if self.inf.node.contains_key(&(&**record as *const Expr))
                    && !matches!(
                        self.field_read(&self.ty_read(record), field, &e.at),
                        Ok(None)
                    ) =>
            {
                if !self.read_is_safe(record, field, facts, &mut w.literals) {
                    return true;
                }
            }
            Kind::Junction(true, items) => {
                let mut extra = Vec::new();
                let guards = w.guards.len();
                let mut stops = false;
                for item in items {
                    if self.stops(item, &with(extra.clone()), w) {
                        stops = true;
                        break;
                    }
                    extra.extend(self.facts_of(item));
                    w.guards.push(item);
                }
                w.guards.truncate(guards);
                return stops;
            }
            Kind::Binary(op, a, b) if op == "=>" => {
                if self.stops(a, facts, w) {
                    return true;
                }
                w.guards.push(a);
                let stops = self.stops(b, &with(self.facts_of(a)), w);
                w.guards.pop();
                return stops;
            }
            Kind::If(c, a, b) => {
                if self.guard_stops(c, facts, w) {
                    return true;
                }
                w.guards.push(c);
                let stops = self.stops(a, &with(self.facts_of(c)), w);
                w.guards.pop();
                if stops {
                    return true;
                }
                w.guards.push(e);
                let stops = self.stops(b, facts, w);
                w.guards.pop();
                return stops;
            }
            Kind::Quant(_, binders, body) | Kind::FnCons(binders, body) => {
                return self.in_scope(binders, body, facts, w);
            }
            Kind::Choose(binder, body) => {
                return self.in_scope(std::slice::from_ref(&**binder), body, facts, w);
            }
            Kind::SetMap(value, binders) => return self.in_scope(binders, value, facts, w),
            Kind::SetFilter(binder, predicate) => {
                return self.in_scope(std::slice::from_ref(&**binder), predicate, facts, w);
            }
            Kind::Let(defs, body) => {
                let depth = w.lets.len();
                for def in defs {
                    if def.name.starts_with("§annotation") {
                        continue;
                    }
                    let value = match &def.body {
                        DefBody::Expr(value) | DefBody::Function(_, value) => value,
                        DefBody::Instance(_) => continue,
                    };
                    let stops = self.stops(value, facts, w);
                    let plain = def.params.is_empty() && matches!(def.body, DefBody::Expr(_));
                    w.lets.push((
                        def.name.as_str(),
                        if plain { Some(value) } else { None },
                        None,
                        Vec::new(),
                    ));
                    if stops {
                        w.lets.truncate(depth);
                        return true;
                    }
                }
                let stops = self.stops(body, facts, w);
                w.lets.truncate(depth);
                return stops;
            }
            Kind::Name(name, _)
                if !w.lets.iter().any(|known| known.0 == name)
                    && matches!(
                        lookup(&w.env, name),
                        Some(Bind::Macro(..) | Bind::Function(..))
                    ) =>
            {
                let (value, defined) = match lookup(&w.env, name).cloned() {
                    Some(Bind::Macro(value, defined)) => (Ok(value), defined),
                    Some(Bind::Function(def, defined)) => (Err(def), defined),
                    _ => unreachable!("a LET definition"),
                };
                let outer_lets = std::mem::take(&mut w.lets);
                let outer_env = std::mem::replace(&mut w.env, defined);
                let outer_def = w.def.take();
                let outer_guards = std::mem::take(&mut w.guards);
                let outer_falses = std::mem::take(&mut w.falses);
                let stops = match value {
                    Ok(value) => self.stops(value, &[], w),
                    Err(def) => match &def.body {
                        DefBody::Function(binders, body) => self.in_scope(binders, body, &[], w),
                        _ => false,
                    },
                };
                w.lets = outer_lets;
                w.env = outer_env;
                w.def = outer_def;
                w.guards = outer_guards;
                w.falses = outer_falses;
                if stops {
                    return true;
                }
            }
            Kind::Name(name, args)
                if !w.lets.iter().any(|known| known.0 == name)
                    && lookup(&w.env, name).is_none() =>
            {
                let constant = self.model.def_named(name).is_some_and(|def| {
                    !args.is_empty()
                        && args.len() == def.params.len()
                        && args.iter().all(|arg| self.closed(arg))
                });
                let key = if constant {
                    format!("{name}\u{1}{}", e as *const Expr as usize)
                } else {
                    name.clone()
                };
                if let Some(def) = self.model.def_named(name)
                    && !w.seen.contains(&key)
                {
                    w.seen.push(key);
                    let mut bound: Env<'m> = None;
                    if constant {
                        for ((param, _), arg) in def.params.iter().zip(args) {
                            bound = super::bind(&bound, param, Bind::Macro(arg, None));
                        }
                    }
                    let body = match &def.body {
                        DefBody::Expr(body) | DefBody::Function(_, body) => Some(body),
                        DefBody::Instance(_) => None,
                    };
                    if let Some(body) = body {
                        let outer = std::mem::take(&mut w.lets);
                        let outer_env = std::mem::replace(&mut w.env, bound);
                        let outer_def = w.def.replace(def);
                        let outer_guards = std::mem::take(&mut w.guards);
                        let outer_falses = std::mem::take(&mut w.falses);
                        let stops = self.stops(body, &[], w);
                        w.lets = outer;
                        w.env = outer_env;
                        w.def = outer_def;
                        w.guards = outer_guards;
                        w.falses = outer_falses;
                        if stops {
                            return true;
                        }
                    }
                }
            }
            _ => {}
        }
        children(e)
            .into_iter()
            .any(|child| self.stops(child, facts, w))
    }

    fn guard_stops(&self, guard: &'m Expr, facts: &[Fact], w: &mut Walk<'m>) -> bool {
        let Kind::Junction(false, parts) = &guard.kind else {
            return self.stops(guard, facts, w);
        };
        let before = w.falses.len();
        let mut stops = false;
        for part in parts {
            if self.stops(part, facts, w) {
                stops = true;
                break;
            }
            push_false(part, w.lets.len(), &mut w.falses);
        }
        w.falses.truncate(before);
        stops
    }

    pub(super) fn in_scope(
        &self,
        binders: &'m [Binder],
        body: &'m Expr,
        facts: &[Fact],
        w: &mut Walk<'m>,
    ) -> bool {
        let (inner, domains_stop) = self.bound_facts(binders, facts, w);
        if domains_stop {
            return true;
        }
        let depth = w.lets.len();
        for binder in binders {
            match &binder.pattern {
                Pattern::Name(name) => {
                    let sets = match &binder.domain {
                        Some(set) => self.walk_sets(set, w, 0),
                        None => Vec::new(),
                    };
                    w.lets
                        .push((name.as_str(), None, binder.domain.as_ref(), sets));
                }
                Pattern::Tuple(names) => {
                    w.lets.extend(
                        names
                            .iter()
                            .map(|name| (name.as_str(), None, None, Vec::new())),
                    );
                }
            }
        }
        let stops = self.stops(body, &inner, w);
        w.lets.truncate(depth);
        stops
    }

    pub(super) fn bound_facts(
        &self,
        binders: &'m [Binder],
        facts: &[Fact],
        w: &mut Walk<'m>,
    ) -> (Vec<Fact>, bool) {
        let mut inner: Vec<Fact> = facts.to_vec();
        let mut stops = false;
        for binder in binders {
            let names: Vec<&String> = match &binder.pattern {
                Pattern::Name(name) => vec![name],
                Pattern::Tuple(names) => names.iter().collect(),
            };
            inner.retain(|fact| !names.contains(&&fact.name));
            if let Some(domain) = &binder.domain {
                stops = stops || self.stops(domain, facts, w);
                if let Pattern::Name(name) = &binder.pattern {
                    for (field, tags) in self.element_facts(domain, &w.lets, &w.env, 0) {
                        inner.push(Fact {
                            name: name.clone(),
                            field,
                            tags,
                        });
                    }
                }
            }
        }
        (inner, stops)
    }

    fn element_facts(
        &self,
        e: &'m Expr,
        lets: &[Let<'m>],
        env: &Env<'m>,
        depth: usize,
    ) -> Vec<(String, Vec<String>)> {
        if depth > 16 {
            return Vec::new();
        }
        match &e.kind {
            Kind::SetFilter(binder, predicate) => {
                let mut out: Vec<(String, Vec<String>)> = Vec::new();
                if let Pattern::Name(element) = &binder.pattern {
                    out.extend(
                        self.facts_of(predicate)
                            .into_iter()
                            .filter(|fact| fact.name == *element)
                            .map(|fact| (fact.field, fact.tags)),
                    );
                }
                if let Some(domain) = &binder.domain {
                    out.extend(self.element_facts(domain, lets, env, depth + 1));
                }
                out
            }
            Kind::Name(name, args)
                if !args.is_empty()
                    && !lets.iter().any(|known| known.0 == name)
                    && lookup(env, name).is_none() =>
            {
                match self.model.def_named(name) {
                    Some(def) if def.params.len() == args.len() => match &def.body {
                        DefBody::Expr(body) => self.element_facts(body, &[], &None, depth + 1),
                        _ => Vec::new(),
                    },
                    _ => Vec::new(),
                }
            }
            Kind::Name(name, args) if args.is_empty() => {
                if let Some((_, bound, _, _)) = lets.iter().rev().find(|known| known.0 == name) {
                    return match bound {
                        Some(value) => self.element_facts(value, lets, env, depth + 1),
                        None => Vec::new(),
                    };
                }
                match lookup(env, name) {
                    Some(Bind::Macro(value, defined)) => {
                        return self.element_facts(value, &[], defined, depth + 1);
                    }
                    Some(_) => return Vec::new(),
                    None => {}
                }
                match self.model.def_named(name) {
                    Some(def) if def.params.is_empty() => match &def.body {
                        DefBody::Expr(body) => self.element_facts(body, &[], &None, depth + 1),
                        _ => Vec::new(),
                    },
                    _ => Vec::new(),
                }
            }
            _ => Vec::new(),
        }
    }

    fn read_is_safe(
        &self,
        record: &Expr,
        field: &str,
        facts: &[Fact],
        literals: &mut Option<Literals>,
    ) -> bool {
        let Kind::Name(name, args) = &record.kind else {
            return false;
        };
        if !args.is_empty() {
            return false;
        }
        let literals = literals.get_or_insert_with(|| self.record_literals());
        facts.iter().filter(|fact| fact.name == *name).any(|fact| {
            !literals.changed.contains(&fact.field)
                && literals
                    .shapes
                    .iter()
                    .all(|shape| match shape.get(&fact.field) {
                        None => true,
                        Some(Some(values)) if fact.tags.iter().all(|tag| !values.contains(tag)) => {
                            true
                        }
                        Some(_) => shape.contains_key(field),
                    })
        })
    }
}

fn push_false<'m>(part: &'m Expr, depth: usize, falses: &mut Vec<(&'m Expr, usize)>) {
    match &part.kind {
        Kind::Junction(false, inner) => {
            for item in inner {
                push_false(item, depth, falses);
            }
        }
        _ => falses.push((part, depth)),
    }
}
