use super::ast::{Binder, Def, DefBody, Expr, Kind, PathStep, Pattern};
use super::load::Model;
use super::scope::BUILTINS;
use std::collections::HashSet;

pub(super) fn rename(model: &mut Model) {
    let mut globals: HashSet<String> = model.defs.keys().cloned().collect();
    globals.extend(model.constants.iter().map(|(name, _, _)| name.clone()));
    globals.extend(model.variables.iter().map(|(name, _)| name.clone()));
    let mut used = globals.clone();
    for def in model.defs.values() {
        names_of_def(def, &mut used);
    }
    for (_, e) in &model.assumes {
        names_in(e, &mut used);
    }
    for e in model.measures.values() {
        names_in(e, &mut used);
    }
    let mut cx = Cx { globals, used };
    let Model {
        defs,
        measures,
        assumes,
        ..
    } = model;
    for (name, def) in defs.iter_mut() {
        let renamed = cx.in_def(def);
        if let Some(measure) = measures.get_mut(name) {
            for (from, to) in &renamed {
                subst(measure, from, to);
            }
        }
    }
    for (_, e) in assumes.iter_mut() {
        cx.walk(e);
    }
}

struct Cx {
    globals: HashSet<String>,
    used: HashSet<String>,
}

impl Cx {
    fn clashes(&self, name: &str) -> bool {
        self.globals.contains(name)
            || BUILTINS.contains(&name)
            || super::community::native(name).is_some()
    }

    fn fresh(&mut self, name: &str) -> String {
        let mut n = 1;
        loop {
            let candidate = format!("{name}_{n}");
            if self.used.insert(candidate.clone()) {
                return candidate;
            }
            n += 1;
        }
    }

    fn in_def(&mut self, def: &mut Def) -> Vec<(String, String)> {
        let mut renamed = Vec::new();
        for (param, _) in def.params.iter_mut() {
            if self.clashes(param) {
                let to = self.fresh(param);
                renamed.push((std::mem::replace(param, to.clone()), to));
            }
        }
        match &mut def.body {
            DefBody::Expr(body) => {
                for (from, to) in &renamed {
                    subst(body, from, to);
                }
                self.walk(body);
            }
            DefBody::Function(binders, body) => {
                for (from, to) in &renamed {
                    for binder in binders.iter_mut() {
                        if let Some(domain) = &mut binder.domain {
                            subst(domain, from, to);
                        }
                    }
                    subst(body, from, to);
                }
                self.binders(binders, &mut [&mut *body]);
                self.walk(body);
            }
            DefBody::Instance(_) => {}
        }
        renamed
    }

    fn binders(&mut self, binders: &mut [Binder], scope: &mut [&mut Expr]) {
        for index in 0..binders.len() {
            if let Some(domain) = &mut binders[index].domain {
                self.walk(domain);
            }
            let names: Vec<&mut String> = match &mut binders[index].pattern {
                Pattern::Name(name) => vec![name],
                Pattern::Tuple(names) => names.iter_mut().collect(),
            };
            let mut renamed = Vec::new();
            for name in names {
                if self.clashes(name) {
                    let to = self.fresh(name);
                    renamed.push((std::mem::replace(name, to.clone()), to));
                }
            }
            for (from, to) in &renamed {
                for later in binders[index + 1..].iter_mut() {
                    if let Some(domain) = &mut later.domain {
                        subst(domain, from, to);
                    }
                }
                for e in scope.iter_mut() {
                    subst(e, from, to);
                }
            }
        }
    }

    fn walk(&mut self, e: &mut Expr) {
        match &mut e.kind {
            Kind::Quant(_, binders, body) | Kind::FnCons(binders, body) => {
                self.binders(binders, &mut [&mut **body]);
                self.walk(body);
            }
            Kind::SetMap(value, binders) => {
                self.binders(binders, &mut [&mut **value]);
                self.walk(value);
            }
            Kind::SetFilter(binder, body) | Kind::Choose(binder, body) => {
                self.binders(std::slice::from_mut(&mut **binder), &mut [&mut **body]);
                self.walk(body);
            }
            Kind::Let(defs, body) => {
                for index in 0..defs.len() {
                    if self.clashes(&defs[index].name) {
                        let to = self.fresh(&defs[index].name);
                        let from = std::mem::replace(&mut defs[index].name, to.clone());
                        for def in defs[index..].iter_mut() {
                            subst_def(def, &from, &to);
                        }
                        subst(body, &from, &to);
                    }
                    self.in_def(&mut defs[index]);
                }
                self.walk(body);
            }
            Kind::Lambda(names, body) => {
                for name in names.iter_mut() {
                    if self.clashes(name) {
                        let to = self.fresh(name);
                        let from = std::mem::replace(name, to.clone());
                        subst(body, &from, &to);
                    }
                }
                self.walk(body);
            }
            _ => children_mut(e)
                .into_iter()
                .for_each(|child| self.walk(child)),
        }
    }
}

fn subst(e: &mut Expr, from: &str, to: &str) {
    let binds = |binder: &Binder| match &binder.pattern {
        Pattern::Name(name) => name == from,
        Pattern::Tuple(names) => names.iter().any(|name| name == from),
    };
    match &mut e.kind {
        Kind::Name(name, args) => {
            if name == from {
                *name = to.to_string();
            }
            args.iter_mut().for_each(|arg| subst(arg, from, to));
        }
        Kind::Quant(_, binders, body) | Kind::FnCons(binders, body) => {
            let mut shadowed = false;
            for binder in binders.iter_mut() {
                if let Some(domain) = &mut binder.domain
                    && !shadowed
                {
                    subst(domain, from, to);
                }
                shadowed |= binds(binder);
            }
            if !shadowed {
                subst(body, from, to);
            }
        }
        Kind::SetMap(value, binders) => {
            let mut shadowed = false;
            for binder in binders.iter_mut() {
                if let Some(domain) = &mut binder.domain
                    && !shadowed
                {
                    subst(domain, from, to);
                }
                shadowed |= binds(binder);
            }
            if !shadowed {
                subst(value, from, to);
            }
        }
        Kind::SetFilter(binder, body) | Kind::Choose(binder, body) => {
            if let Some(domain) = &mut binder.domain {
                subst(domain, from, to);
            }
            if !binds(binder) {
                subst(body, from, to);
            }
        }
        Kind::Let(defs, body) => {
            for def in defs.iter_mut() {
                if def.name == from {
                    return;
                }
                subst_def(def, from, to);
            }
            subst(body, from, to);
        }
        Kind::Lambda(names, body) => {
            if !names.iter().any(|name| name == from) {
                subst(body, from, to);
            }
        }
        _ => children_mut(e)
            .into_iter()
            .for_each(|child| subst(child, from, to)),
    }
}

fn subst_def(def: &mut Def, from: &str, to: &str) {
    if def.params.iter().any(|(param, _)| param == from) {
        return;
    }
    match &mut def.body {
        DefBody::Expr(value) => subst(value, from, to),
        DefBody::Function(binders, value) => {
            let mut shadowed = false;
            for binder in binders.iter_mut() {
                if let Some(domain) = &mut binder.domain
                    && !shadowed
                {
                    subst(domain, from, to);
                }
                shadowed |= match &binder.pattern {
                    Pattern::Name(name) => name == from,
                    Pattern::Tuple(names) => names.iter().any(|name| name == from),
                };
            }
            if !shadowed {
                subst(value, from, to);
            }
        }
        DefBody::Instance(_) => {}
    }
}

pub(super) fn children_mut(e: &mut Expr) -> Vec<&mut Expr> {
    let mut items: Vec<&mut Expr> = Vec::new();
    match &mut e.kind {
        Kind::Name(_, args) | Kind::Through(_, args) => items.extend(args.iter_mut()),
        Kind::Unary(_, a)
        | Kind::Prime(a)
        | Kind::Unchanged(a)
        | Kind::Enabled(a)
        | Kind::Always(a)
        | Kind::Eventually(a)
        | Kind::Lambda(_, a) => items.push(a),
        Kind::Binary(_, a, b) | Kind::FnSet(a, b) | Kind::Action(_, a, b) | Kind::Fair(_, a, b) => {
            items.push(a);
            items.push(b);
        }
        Kind::Junction(_, list) | Kind::SetEnum(list) | Kind::Tuple(list) => {
            items.extend(list.iter_mut())
        }
        Kind::Apply(f, args) => {
            items.push(f);
            items.extend(args.iter_mut());
        }
        Kind::Field(a, _) => items.push(a),
        Kind::SetFilter(binder, p) | Kind::Choose(binder, p) => {
            items.extend(binder.domain.as_mut());
            items.push(p);
        }
        Kind::SetMap(value, binders) => {
            items.push(value);
            items.extend(
                binders
                    .iter_mut()
                    .filter_map(|binder| binder.domain.as_mut()),
            );
        }
        Kind::FnCons(binders, body) | Kind::Quant(_, binders, body) => {
            items.extend(
                binders
                    .iter_mut()
                    .filter_map(|binder| binder.domain.as_mut()),
            );
            items.push(body);
        }
        Kind::Record(fields) | Kind::RecordSet(fields) => {
            items.extend(fields.iter_mut().map(|(_, value)| value))
        }
        Kind::Except(f, updates) => {
            items.push(f);
            for (path, value) in updates.iter_mut() {
                for step in path.iter_mut() {
                    if let PathStep::Index(args) = step {
                        items.extend(args.iter_mut());
                    }
                }
                items.push(value);
            }
        }
        Kind::If(c, a, b) => {
            items.push(c);
            items.push(a);
            items.push(b);
        }
        Kind::Case(arms, other) => {
            for (guard, value) in arms.iter_mut() {
                items.push(guard);
                items.push(value);
            }
            items.extend(other.as_deref_mut());
        }
        Kind::Let(defs, body) => {
            for def in defs.iter_mut() {
                match &mut def.body {
                    DefBody::Expr(value) => items.push(value),
                    DefBody::Function(binders, value) => {
                        items.extend(
                            binders
                                .iter_mut()
                                .filter_map(|binder| binder.domain.as_mut()),
                        );
                        items.push(value);
                    }
                    DefBody::Instance(_) => {}
                }
            }
            items.push(body);
        }
        Kind::Num(_)
        | Kind::Str(_)
        | Kind::Bool(_)
        | Kind::At
        | Kind::Unsupported(_)
        | Kind::OpArg(_) => {}
    }
    items
}

fn names_of_def(def: &Def, out: &mut HashSet<String>) {
    out.insert(def.name.clone());
    out.extend(def.params.iter().map(|(name, _)| name.clone()));
    match &def.body {
        DefBody::Expr(body) => names_in(body, out),
        DefBody::Function(binders, body) => {
            for binder in binders {
                pattern_names(&binder.pattern, out);
                if let Some(domain) = &binder.domain {
                    names_in(domain, out);
                }
            }
            names_in(body, out);
        }
        DefBody::Instance(_) => {}
    }
}

fn pattern_names(pattern: &Pattern, out: &mut HashSet<String>) {
    match pattern {
        Pattern::Name(name) => {
            out.insert(name.clone());
        }
        Pattern::Tuple(names) => out.extend(names.iter().cloned()),
    }
}

fn names_in(e: &Expr, out: &mut HashSet<String>) {
    match &e.kind {
        Kind::Name(name, _) => {
            out.insert(name.clone());
        }
        Kind::Quant(_, binders, _) | Kind::FnCons(binders, _) | Kind::SetMap(_, binders) => {
            binders.iter().for_each(|b| pattern_names(&b.pattern, out))
        }
        Kind::SetFilter(binder, _) | Kind::Choose(binder, _) => pattern_names(&binder.pattern, out),
        Kind::Let(defs, _) => defs.iter().for_each(|def| names_of_def(def, out)),
        Kind::Lambda(names, _) => out.extend(names.iter().cloned()),
        _ => {}
    }
    for child in super::emit::stmt::children(e) {
        names_in(child, out);
    }
}
