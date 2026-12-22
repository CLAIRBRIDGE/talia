use super::{checked::CheckedGraph, shadow_graph::Pass};
use crate::tla_input::{
    Place,
    ast::{Binder, Def, DefBody, Expr, Kind, Pattern},
};
use std::collections::{BTreeMap, BTreeSet};

pub type Key = (String, usize, usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Class {
    Name,
    Operator,
}

#[derive(Debug, Default)]
pub struct OldHooks {
    pub substitutions: BTreeSet<Key>,
    pub recognized: BTreeMap<Key, Key>,
    pub lifted: BTreeMap<Key, Vec<String>>,
    pub renamed: BTreeSet<(String, String)>,
    pub cfg_replacements: BTreeSet<(String, String)>,
}

pub struct OldTables<'a> {
    pub defs: &'a BTreeMap<String, Def>,
    pub constants: &'a [(String, usize, Place)],
    pub variables: &'a [(String, Place)],
    pub assumes: &'a [(Option<String>, Expr)],
}

#[derive(Debug)]
pub struct Difference {
    pub name: String,
    pub place: Key,
    pub pass: BTreeSet<String>,
    pub old: String,
}

#[derive(Debug, Default)]
pub struct Report {
    pub compared: usize,
    pub agreed: usize,
    pub unmatched: Vec<(String, Key, String)>,
    pub synthetic: Vec<(String, Key, String)>,
    pub retained: Vec<(String, Key, String)>,
    pub cfg: Vec<(String, Key, String)>,
    pub differences: Vec<Difference>,
}

pub(super) const OUTSIDE: &str = "outside the model (standard table or language operator)";
pub(super) const ACTUAL: &str = "explicit INSTANCE actual";

pub(super) fn file_name(file: &str) -> String {
    file.rsplit('/').next().unwrap_or(file).to_string()
}

fn key(place: &Place) -> Key {
    (file_name(&place.file), place.line, place.col)
}

pub(super) fn show(key: &Key) -> String {
    format!("{}:{}:{}", key.0, key.1, key.2)
}

#[derive(Clone)]
enum Binding {
    Bound,
    Let(Key),
    Captured,
}

struct Old<'m> {
    model: &'m OldTables<'m>,
    hooks: &'m OldHooks,
    scope: Vec<(String, Binding)>,
    current: String,
    out: BTreeMap<(Key, Class), (String, String)>,
}

impl Old<'_> {
    fn resolve(&self, name: &str) -> String {
        if let Some((_, binding)) = self.scope.iter().rev().find(|(n, _)| n == name) {
            return match binding {
                Binding::Bound => "bound".into(),
                Binding::Let(place) => show(place),
                Binding::Captured => format!("local {name}"),
            };
        }
        self.global(name, 0)
    }

    fn global(&self, name: &str, depth: usize) -> String {
        if let Some(def) = self.model.defs.get(name) {
            let place = key(&def.at);
            if name.contains('!') && self.hooks.substitutions.contains(&place) {
                if let (DefBody::Expr(body), true) = (&def.body, def.params.is_empty())
                    && let Kind::Name(actual, args) = &body.kind
                    && args.is_empty()
                    && depth < 8
                {
                    return self.global(actual, depth + 1);
                }
                return ACTUAL.into();
            }
            return show(&place);
        }
        if let Some((_, _, at)) = self.model.constants.iter().find(|(n, _, _)| n == name) {
            return show(&key(at));
        }
        if let Some((_, at)) = self.model.variables.iter().find(|(n, _)| n == name) {
            return show(&key(at));
        }
        OUTSIDE.into()
    }

    fn record(&mut self, name: &str, at: &Place, class: Class) {
        let identity = if name.starts_with('§') {
            self.hooks
                .recognized
                .get(&key(at))
                .map_or("unobserved native form".into(), show)
        } else {
            self.resolve(name)
        };
        let name = format!("{name} (in old {})", self.current);
        self.out
            .entry((key(at), class))
            .or_insert_with(|| (name, identity));
    }

    fn bind(&mut self, binders: &[Binder]) -> usize {
        for binder in binders {
            if let Some(domain) = &binder.domain {
                self.walk(domain);
            }
        }
        let before = self.scope.len();
        for binder in binders {
            match &binder.pattern {
                Pattern::Name(n) => self.scope.push((n.clone(), Binding::Bound)),
                Pattern::Tuple(names) => self
                    .scope
                    .extend(names.iter().map(|n| (n.clone(), Binding::Bound))),
            }
        }
        self.scope.len() - before
    }

    fn body(&mut self, params: &[(String, usize)], body: &DefBody) {
        self.body_with(params, &[], body)
    }

    fn body_with(&mut self, params: &[(String, usize)], captured: &[String], body: &DefBody) {
        let before = self.scope.len();
        self.scope.extend(params.iter().map(|(n, _)| {
            let binding = if captured.contains(n) {
                Binding::Captured
            } else {
                Binding::Bound
            };
            (n.clone(), binding)
        }));
        match body {
            DefBody::Expr(e) => self.walk(e),
            DefBody::Function(binders, e) => {
                self.bind(binders);
                self.walk(e);
            }
            DefBody::Instance(instance) => {
                for (_, e) in &instance.with {
                    self.walk(e);
                }
            }
        }
        self.scope.truncate(before);
    }

    fn walk(&mut self, e: &Expr) {
        crate::stack::maybe_grow(|| self.walk_inner(e))
    }

    fn walk_inner(&mut self, e: &Expr) {
        let before = self.scope.len();
        match &e.kind {
            Kind::Name(name, args) => {
                self.record(name, &e.at, Class::Name);
                args.iter().for_each(|a| self.walk(a));
            }
            Kind::OpArg(name) => self.record(name, &e.at, Class::Name),
            Kind::Unary(op, a) => {
                self.record(if op == "-" { "-." } else { op }, &e.at, Class::Operator);
                self.walk(a);
            }
            Kind::Binary(op, a, b) => {
                self.record(op, &e.at, Class::Operator);
                self.walk(a);
                self.walk(b);
            }
            Kind::Quant(_, binders, body) | Kind::FnCons(binders, body) => {
                self.bind(binders);
                self.walk(body);
            }
            Kind::SetMap(body, binders) => {
                self.bind(binders);
                self.walk(body);
            }
            Kind::SetFilter(binder, body) | Kind::Choose(binder, body) => {
                self.bind(std::slice::from_ref(binder.as_ref()));
                self.walk(body);
            }
            Kind::Lambda(names, body) => {
                self.scope
                    .extend(names.iter().map(|n| (n.clone(), Binding::Bound)));
                self.walk(body);
            }
            Kind::Let(defs, body) => {
                for def in defs {
                    self.scope
                        .push((def.name.clone(), Binding::Let(key(&def.at))));
                    self.body(&def.params, &def.body);
                }
                self.walk(body);
            }
            _ => {
                for child in crate::tla_input::emit::stmt::children(e) {
                    self.walk(child);
                }
            }
        }
        self.scope.truncate(before);
    }
}

fn spells(token: &str, name: &str, class: Class) -> bool {
    if class == Class::Operator {
        let token = super::syntax::canonical(token);
        return token == super::syntax::canonical(name) || (token == "-" && name == "-.");
    }
    name.starts_with('§')
        || name.split('!').any(|part| {
            super::syntax::canonical(token) == super::syntax::canonical(part)
                || part
                    .strip_prefix(token)
                    .and_then(|rest| rest.strip_prefix('_'))
                    .is_some_and(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()))
        })
}

pub fn compare(checked: &CheckedGraph, model: &OldTables, hooks: &OldHooks) -> Report {
    let mut old = Old {
        model,
        hooks,
        scope: Vec::new(),
        current: String::new(),
        out: BTreeMap::new(),
    };
    for (name, def) in model.defs {
        old.current = name.clone();
        let captured = hooks.lifted.get(&key(&def.at)).cloned().unwrap_or_default();
        old.body_with(&def.params, &captured, &def.body);
    }
    old.current = "ASSUME".into();
    for (_, e) in model.assumes {
        old.walk(e);
    }
    let pass = Pass::new(checked);
    let index = pass.index();
    let mut report = Report::default();
    let definitions = pass.definition_keys();
    let all_expressions: BTreeSet<Key> = pass
        .g
        .scope
        .expressions
        .iter()
        .filter_map(|e| pass.columns[&e.written_module].place_key(&e.syntax.as_ref()?.at))
        .collect();
    for (name, def) in model.defs {
        let place = key(&def.at);
        if name.contains('!') && hooks.substitutions.contains(&place) {
            continue;
        }
        report.compared += 1;
        let part = name
            .rsplit('!')
            .next()
            .is_some_and(|last| last == ":" || last.chars().all(|c| c.is_ascii_digit()));
        if definitions.contains(&show(&place)) || (part && all_expressions.contains(&place)) {
            report.agreed += 1;
        } else if let Some(gap) = pass.gap_at(&place) {
            report.retained.push((name.clone(), place, gap));
        } else {
            report
                .unmatched
                .push((name.clone(), place, "no graph definition".into()));
        }
    }
    for ((place, class), (name, identity)) in old.out {
        report.compared += 1;
        let spelled = name.split(" (in old").next().unwrap_or(&name).to_string();
        let ids = index.get(&(place.clone(), class)).map(|entries| {
            let spelling: Vec<_> = entries
                .iter()
                .filter(|(s, _)| spells(s, &spelled, class))
                .collect();
            let chosen: Vec<_> = if spelling.is_empty() {
                entries.iter().collect()
            } else {
                spelling
            };
            chosen
                .into_iter()
                .flat_map(|(_, ids)| ids.iter().cloned())
                .collect::<BTreeSet<String>>()
        });
        if ids.as_ref().is_some_and(|ids| ids.contains(&identity)) {
            report.agreed += 1;
            continue;
        }
        let token = pass.tokens.get(&place).cloned().unwrap_or_default();
        let renamed = |set: &BTreeSet<(String, String)>| {
            set.iter()
                .any(|(from, to)| *from == token && spelled.split('!').any(|p| p == to))
        };
        if renamed(&hooks.cfg_replacements) {
            report.cfg.push((
                name,
                place,
                format!("source token {token:?}, cfg replacement"),
            ));
            continue;
        }
        if !spells(&token, &spelled, class) && !renamed(&hooks.renamed) {
            report
                .synthetic
                .push((name, place, format!("source token: {token:?}")));
            continue;
        }
        match ids {
            None if pass.gap_at(&place).is_some() => {
                let gap = pass.gap_at(&place).unwrap();
                report.retained.push((name, place, gap));
            }
            None => {
                let near: Vec<String> = index
                    .keys()
                    .filter(|(k, _)| k.0 == place.0 && k.1 == place.1)
                    .map(|(k, c)| format!("{}{:?}", k.2, c))
                    .collect();
                report.unmatched.push((
                    name,
                    place,
                    format!("{class:?}: no graph expression; graph on this line: {near:?}"),
                ))
            }
            Some(ids) => report.differences.push(Difference {
                name,
                place,
                pass: ids,
                old: identity,
            }),
        }
    }
    report
}
