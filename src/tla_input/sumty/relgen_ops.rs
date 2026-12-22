use super::super::ast::{DefBody, Expr, Kind, PathStep};
use super::super::scope::Global;
use super::graph::{Cls, CompareKind, Expect, React};
use super::relgen::{Gen, R, id, refuse};
use super::ty::{Head, STy};
use std::collections::BTreeSet;

impl<'m> Gen<'m> {
    pub(super) fn unary(&mut self, e: &'m Expr, op: &str, a: &'m Expr) -> R<Cls> {
        self.expr(a)?;
        let at = &e.at;
        Ok(match op {
            "~" => self.seed(&STy::Bool, at),
            _ => {
                return refuse(
                    at,
                    &format!(
                        "the operator {op} (not supported yet for a model that declares a sum)"
                    ),
                );
            }
        })
    }

    fn read_part(&mut self, e: &'m Expr, c: Cls, head: Head) -> Cls {
        let comps = self.need(e, c, head.clone());
        let part = self.g.with_head(head, comps, &e.at);
        self.read_parts.insert(id(e), part);
        part
    }

    fn written(&self, e: &'m Expr, left: &'m Expr) -> Option<Cls> {
        let var = |name: &str| self.model.variables.iter().position(|(v, _)| v == name);
        match &left.kind {
            Kind::Prime(inner) => match &inner.kind {
                Kind::Name(name, args) if args.is_empty() && self.local(name).is_none() => {
                    var(name).map(|i| self.vars[i])
                }
                _ => None,
            },
            Kind::Name(name, args) if args.is_empty() => {
                if let Some(local) = self.local(name) {
                    let (def, index) = self.param_index(name)?;
                    let param = self
                        .started
                        .get(&def)
                        .or_else(|| self.defs.get(&def))?
                        .params[index];
                    return (param == local && self.primed_params.contains(&(def, index)))
                        .then_some(param);
                }
                let index = var(name)?;
                self.init_writes.contains(&id(e)).then(|| self.vars[index])
            }
            _ => None,
        }
    }

    pub(super) fn binary(&mut self, e: &'m Expr, op: &str, a: &'m Expr, b: &'m Expr) -> R<Cls> {
        let at = &e.at;
        let (ac, bc) = if matches!(op, "~>" | "-+->") {
            (self.shifted(a)?, self.shifted(b)?)
        } else {
            (self.expr(a)?, self.expr(b)?)
        };
        Ok(match op {
            "=" | "#" => {
                match (op, self.written(e, a)) {
                    ("=", Some(target)) => self.g.flow(bc, target, &b.at, Some(id(b))),
                    _ => self.compare((a, ac), (b, bc), CompareKind::Eq, at),
                }
                self.seed(&STy::Bool, at)
            }
            "\\in" | "\\notin" => {
                self.need(b, bc, Head::Set);
                match (op, self.written(e, a)) {
                    ("\\in", Some(target)) => {
                        self.g.reacts.push(React::Elements {
                            set: bc,
                            into: target,
                            at: at.clone(),
                        });
                        self.g.expects.push((id(b), target, Expect::Elements));
                    }
                    _ => self.compare((a, ac), (b, bc), CompareKind::In, at),
                }
                self.seed(&STy::Bool, at)
            }
            "\\cup" | "\\cap" | "\\" => {
                let slot = self.g.fresh();
                self.g.ensure(slot, Head::Set, at);
                for (side, (x, xc)) in [(0, (a, ac)), (1, (b, bc))] {
                    let part = self.read_part(x, xc, Head::Set);
                    self.g.flow(part, slot, &x.at, Some(id(x)));
                    let lazy = match (op, side) {
                        ("\\", 0) => Some("the left side of \\"),
                        ("\\", _) => Some("the right side of \\"),
                        ("\\cup", _) => Some("a side of \\cup"),
                        _ => Some("a side of \\cap"),
                    };
                    if let Some(position) = lazy {
                        self.lazy_reads.insert(id(x), position);
                    }
                }
                slot
            }
            "+" | "-" | "*" | "\\div" | "%" | "^" => {
                self.need(a, ac, Head::Int);
                self.need(b, bc, Head::Int);
                self.seed(&STy::Int, at)
            }
            "<" | ">" | "<=" | ">=" => {
                self.need(a, ac, Head::Int);
                self.need(b, bc, Head::Int);
                self.seed(&STy::Bool, at)
            }
            ".." => {
                self.need(a, ac, Head::Int);
                self.need(b, bc, Head::Int);
                self.seed(&STy::Set(Box::new(STy::Int)), at)
            }
            "=>" | "<=>" | "~>" | "-+->" | "/\\" | "\\/" => self.seed(&STy::Bool, at),
            _ => {
                return refuse(
                    at,
                    &format!(
                        "the operator {op} (not supported yet for a model that declares a sum)"
                    ),
                );
            }
        })
    }

    pub(super) fn builtin(&mut self, e: &'m Expr, builtin: &str, args: &'m [Expr]) -> R<Cls> {
        let at = &e.at;
        let mut classes = Vec::new();
        for arg in args {
            classes.push(self.expr(arg)?);
        }
        let arg = |index: usize| (&args[index], classes[index]);
        Ok(match (builtin, args.len()) {
            ("Append", 2) => {
                let ((s, sc), (v, vc)) = (arg(0), arg(1));
                let part = self.read_part(s, sc, Head::Seq);
                let slot = self.g.fresh();
                let elem = self.g.ensure(slot, Head::Seq, at)[0];
                self.g.flow(part, slot, &s.at, Some(id(s)));
                self.g.flow(vc, elem, &v.at, Some(id(v)));
                slot
            }
            ("Nat" | "Int", 0) => {
                self.infinite.insert(id(e));
                self.seed(&STy::Set(Box::new(STy::Int)), at)
            }
            ("STRING", 0) => {
                self.infinite.insert(id(e));
                self.seed(&STy::Set(Box::new(STy::Str)), at)
            }
            ("BOOLEAN", 0) => self.seed(&STy::Set(Box::new(STy::Bool)), at),
            _ => {
                return refuse(
                    at,
                    &format!(
                        "{builtin} with {} arguments (not supported yet for a model that declares a sum)",
                        args.len()
                    ),
                );
            }
        })
    }

    pub fn roots(&self) -> R<Vec<&'m Expr>> {
        let model = self.model;
        let mut roots: Vec<&'m Expr> = Vec::new();
        let def0 = |name: &str, at: &super::super::Place| -> R<&'m Expr> {
            match model.global(name, at)? {
                Global::Def(def) if def.params.is_empty() => match &def.body {
                    DefBody::Expr(body) => Ok(body),
                    _ => refuse(at, "a root that is not an expression"),
                },
                _ => refuse(at, &format!("{name} is not a definition with no parameter")),
            }
        };
        if let Some((name, at)) = &model.cfg.specification {
            roots.push(def0(name, at)?);
        }
        for entry in [&model.cfg.init, &model.cfg.next].into_iter().flatten() {
            roots.push(def0(&entry.0, &entry.1)?);
        }
        let lists = [
            &model.cfg.invariants,
            &model.cfg.properties,
            &model.cfg.constraints,
            &model.cfg.action_constraints,
        ];
        for list in lists {
            for (name, at) in list.iter() {
                roots.push(def0(name, at)?);
            }
        }
        for (_, assume) in &model.assumes {
            roots.push(assume);
        }
        for (_, check) in &model.computed {
            roots.push(check);
        }
        Ok(roots)
    }

    pub fn init_root(&self) -> R<Option<&'m Expr>> {
        let model = self.model;
        let def_body = |name: &str| match model.def_named(name).map(|def| &def.body) {
            Some(DefBody::Expr(body)) => Some(body),
            _ => None,
        };
        if let Some((name, _)) = &model.cfg.init {
            return Ok(def_body(name));
        }
        let Some((name, _)) = &model.cfg.specification else {
            return Ok(None);
        };
        let mut parts: Vec<&'m Expr> = def_body(name).into_iter().collect();
        while let Some(part) = parts.pop() {
            match &part.kind {
                Kind::Junction(true, items) => parts.extend(items.iter().rev()),
                Kind::Name(name, args) if args.is_empty() => match def_body(name) {
                    Some(body) if !temporal(body) => return Ok(Some(body)),
                    Some(body) => parts.push(body),
                    None => {}
                },
                _ if !temporal(part) => return Ok(Some(part)),
                _ => {}
            }
        }
        Ok(None)
    }

    pub fn mark_init_writes(&mut self, init: &'m Expr) {
        let model = self.model;
        let mut stack = vec![init];
        let mut seen: BTreeSet<String> = BTreeSet::new();
        while let Some(e) = stack.pop() {
            match &e.kind {
                Kind::Junction(_, items) => stack.extend(items.iter()),
                Kind::Quant(false, _, body) => stack.push(body),
                Kind::Let(_, body) => stack.push(body),
                Kind::If(_, a, b) => stack.extend([&**a, &**b]),
                Kind::Case(arms, other) => {
                    stack.extend(arms.iter().map(|(_, value)| value));
                    stack.extend(other.iter().map(|o| &**o));
                }
                Kind::Binary(op, left, _) if op == "=" || op == "\\in" => {
                    if matches!(&left.kind, Kind::Name(n, a) if a.is_empty() && model.variables.iter().any(|(v, _)| v == n))
                    {
                        self.init_writes.insert(id(e));
                    }
                }
                Kind::Name(name, _) => {
                    if let Some(def) = model.def_named(name)
                        && let (DefBody::Expr(body), true) =
                            (&def.body, seen.insert(def.name.clone()))
                    {
                        stack.push(body);
                    }
                }
                _ => {}
            }
        }
    }

    pub fn mark_primed_params(&mut self) {
        let model = self.model;
        let mut stack: Vec<&'m Expr> = model
            .defs
            .values()
            .filter_map(|def| match &def.body {
                DefBody::Expr(body) | DefBody::Function(_, body) => Some(body),
                DefBody::Instance(_) => None,
            })
            .collect();
        while let Some(e) = stack.pop() {
            if let Kind::Name(name, args) = &e.kind
                && let Some(def) = model.def_named(name)
            {
                for (index, arg) in args.iter().enumerate() {
                    let primed = matches!(&arg.kind, Kind::Prime(inner) if matches!(&inner.kind, Kind::Name(n, a) if a.is_empty() && model.variables.iter().any(|(v, _)| v == n)));
                    if primed {
                        self.primed_params.insert((def.name.clone(), index));
                    }
                }
            }
            stack.extend(children(e));
        }
    }

    pub fn reachable_defs(&self, roots: &[&'m Expr]) -> Vec<String> {
        let model = self.model;
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut stack: Vec<&'m Expr> = roots.to_vec();
        while let Some(e) = stack.pop() {
            if let Kind::Name(name, _) = &e.kind
                && let Some(def) = model.def_named(name)
                && seen.insert(def.name.clone())
                && let DefBody::Expr(body) | DefBody::Function(_, body) = &def.body
            {
                stack.push(body);
            }
            stack.extend(children(e));
        }
        model
            .def_order
            .iter()
            .filter(|name| seen.contains(*name))
            .cloned()
            .collect()
    }
}

fn temporal(e: &Expr) -> bool {
    matches!(
        e.kind,
        Kind::Always(_) | Kind::Eventually(_) | Kind::Fair(..)
    )
}

pub fn children(e: &Expr) -> Vec<&Expr> {
    fn binders<'a>(out: &mut Vec<&'a Expr>, list: &'a [super::super::ast::Binder]) {
        for binder in list {
            out.extend(binder.domain.iter());
        }
    }
    let mut out: Vec<&Expr> = Vec::new();
    match &e.kind {
        Kind::Num(_)
        | Kind::Str(_)
        | Kind::Bool(_)
        | Kind::At
        | Kind::Unsupported(_)
        | Kind::OpArg(_) => {}
        Kind::Name(_, args) | Kind::Through(_, args) => out.extend(args.iter()),
        Kind::Unary(_, a)
        | Kind::Prime(a)
        | Kind::Field(a, _)
        | Kind::Unchanged(a)
        | Kind::Enabled(a)
        | Kind::Always(a)
        | Kind::Eventually(a)
        | Kind::Lambda(_, a) => out.push(a),
        Kind::Binary(_, a, b) | Kind::FnSet(a, b) | Kind::Action(_, a, b) | Kind::Fair(_, a, b) => {
            out.extend([&**a, &**b])
        }
        Kind::Junction(_, items) | Kind::SetEnum(items) | Kind::Tuple(items) => {
            out.extend(items.iter())
        }
        Kind::Apply(f, args) => {
            out.push(f);
            out.extend(args.iter());
        }
        Kind::SetFilter(binder, p) => {
            binders(&mut out, std::slice::from_ref(&**binder));
            out.push(p);
        }
        Kind::SetMap(v, list) => {
            binders(&mut out, list);
            out.push(v);
        }
        Kind::FnCons(list, body) | Kind::Quant(_, list, body) => {
            binders(&mut out, list);
            out.push(body);
        }
        Kind::Choose(binder, body) => {
            binders(&mut out, std::slice::from_ref(&**binder));
            out.push(body);
        }
        Kind::Record(fields) | Kind::RecordSet(fields) => out.extend(fields.iter().map(|(_, v)| v)),
        Kind::Except(f, updates) => {
            out.push(f);
            for (path, value) in updates {
                for step in path {
                    if let PathStep::Index(args) = step {
                        out.extend(args.iter());
                    }
                }
                out.push(value);
            }
        }
        Kind::If(c, a, b) => out.extend([&**c, &**a, &**b]),
        Kind::Case(arms, other) => {
            for (guard, value) in arms {
                out.extend([guard, value]);
            }
            out.extend(other.iter().map(|o| &**o));
        }
        Kind::Let(defs, body) => {
            for def in defs {
                if let DefBody::Expr(value) | DefBody::Function(_, value) = &def.body {
                    out.push(value);
                }
            }
            out.push(body);
        }
    }
    out
}
