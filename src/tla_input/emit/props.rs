use super::super::ast::{Binder, DefBody, Expr, Kind};
use super::super::scope::Global;
use super::super::{Place, Refusal};
use super::expr::{ATOM, Mode, Text, wrap};
use super::{Bind, Emitter, Env, R, bind, lookup};

#[path = "roots.rs"]
mod roots;

pub struct Parts<'m> {
    pub init: &'m Expr,
    pub next: &'m Expr,
    pub fairness: Vec<(Vec<&'m Binder>, &'m Expr)>,
    pub fair_roots: Vec<&'m Expr>,
}

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

fn has_fair(e: &Expr) -> bool {
    match &e.kind {
        Kind::Fair(..) => true,
        Kind::Quant(true, _, body) => has_fair(body),
        Kind::Junction(true, items) => items.iter().any(has_fair),
        _ => false,
    }
}

fn temporal(e: &Expr) -> bool {
    match &e.kind {
        Kind::Always(_) | Kind::Eventually(_) | Kind::Fair(..) | Kind::Action(..) => true,
        Kind::Binary(op, _, _) if op == "~>" => true,
        _ => super::stmt::children(e).into_iter().any(temporal),
    }
}

impl<'m> Emitter<'m> {
    fn def0(&self, name: &str, at: &Place) -> R<&'m Expr> {
        match self.model.global(name, at)? {
            Global::Def(def) if def.params.is_empty() => match &def.body {
                DefBody::Expr(body) => Ok(body),
                _ => refuse(at, &format!("{name} is not an ordinary definition")),
            },
            _ => Err(Refusal::syntax(
                at.clone(),
                &format!("{name} is not a definition without parameters"),
            )),
        }
    }

    fn spec_temporal(&self, e: &Expr, depth: usize) -> bool {
        if temporal(e) {
            return true;
        }
        match &e.kind {
            Kind::Junction(true, items) => items.iter().any(|item| self.spec_temporal(item, depth)),
            Kind::Name(name, args) if args.is_empty() && depth < 16 => {
                match self.model.global(name, &e.at) {
                    Ok(Global::Def(def)) if def.params.is_empty() => {
                        matches!(&def.body, DefBody::Expr(body) if self.spec_temporal(body, depth + 1))
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    pub(super) fn spec_parts(&self) -> R<Parts<'m>> {
        let cfg = &self.model.cfg;
        if let Some((name, at)) = &cfg.specification {
            let body = self.def0(name, at)?;
            let mut conjuncts = Vec::new();
            self.spec_conjuncts(body, &mut conjuncts)?;
            let mut init = None;
            let mut next = None;
            let mut fairness = Vec::new();
            let mut fair_roots = Vec::new();
            for conjunct in conjuncts {
                match &conjunct.kind {
                    Kind::Always(inner) => match &inner.kind {
                        Kind::Action(true, action, _) if next.is_none() => next = Some(&**action),
                        _ => {
                            return refuse(
                                &conjunct.at,
                                "a conjunct of the spec that is not [][Next]_v (census TMP14)",
                            );
                        }
                    },
                    Kind::Fair(..) => {
                        fair_roots.push(conjunct);
                        fairness.push((Vec::new(), conjunct))
                    }
                    Kind::Quant(true, _, body) if has_fair(body) => {
                        fair_roots.push(conjunct);
                        self.fair_items(conjunct, Vec::new(), &mut fairness)?
                    }
                    _ if !temporal(conjunct) && init.is_none() => init = Some(conjunct),
                    _ => {
                        return refuse(
                            &conjunct.at,
                            "a conjunct of the spec of this shape (census TMP4, TMP14)",
                        );
                    }
                }
            }
            let (Some(init), Some(next)) = (init, next) else {
                return refuse(at, "a spec without Init and [][Next]_v");
            };
            return Ok(Parts {
                init,
                next,
                fairness,
                fair_roots,
            });
        }
        match (&self.model.init_call, &self.model.next_call) {
            (Some(init), Some(next)) => Ok(Parts {
                init,
                next,
                fairness: Vec::new(),
                fair_roots: Vec::new(),
            }),
            _ => Err(Refusal::syntax(
                Place::new(&self.model.cfg.file, 1, 1),
                "the cfg has neither SPECIFICATION nor INIT and NEXT",
            )),
        }
    }

    fn fair_items(
        &self,
        e: &'m Expr,
        binders: Vec<&'m Binder>,
        out: &mut Vec<(Vec<&'m Binder>, &'m Expr)>,
    ) -> R<()> {
        match &e.kind {
            Kind::Fair(..) => out.push((binders, e)),
            Kind::Quant(true, inner, body) => {
                let mut all = binders;
                all.extend(inner.iter());
                self.fair_items(body, all, out)?;
            }
            Kind::Junction(true, items) => {
                for item in items {
                    self.fair_items(item, binders.clone(), out)?;
                }
            }
            _ => {
                return refuse(
                    &e.at,
                    "a conjunct of the spec of this shape (census TMP4, TMP14)",
                );
            }
        }
        Ok(())
    }

    fn spec_conjuncts(&self, e: &'m Expr, out: &mut Vec<&'m Expr>) -> R<()> {
        match &e.kind {
            Kind::Junction(true, items) => {
                for item in items {
                    self.spec_conjuncts(item, out)?;
                }
                Ok(())
            }
            Kind::Name(name, args) if args.is_empty() => {
                if let Ok(Global::Def(def)) = self.model.global(name, &e.at)
                    && let DefBody::Expr(body) = &def.body
                    && def.params.is_empty()
                    && self.spec_temporal(body, 0)
                {
                    return self.spec_conjuncts(body, out);
                }
                out.push(e);
                Ok(())
            }
            _ => {
                out.push(e);
                Ok(())
            }
        }
    }

    pub(super) fn property_name(&mut self, tla: &str) -> String {
        if self.needed.contains(tla) || self.force_derived.contains(tla) {
            return self.names.global(&format!("{tla}_property"));
        }
        self.global[tla].clone()
    }

    pub(super) fn properties(&mut self) -> R<()> {
        let cfg = self.model.cfg.clone();
        for (name, at) in &cfg.invariants {
            let body = self.def0(name, at)?;
            if self.level_of(body) >= 2 {
                return refuse(at, "an INVARIANT that is not a state predicate");
            }
            let text = self.ex(body, &None, Mode::Prop)?;
            self.out
                .properties
                .push((name.clone(), "invariant", text.0));
        }
        for (name, at) in &cfg.properties {
            let body = self.def0(name, at)?;
            for (keyword, text) in self.property(name, body, at)? {
                self.out.properties.push((name.clone(), keyword, text));
            }
        }
        self.premise_notes();
        Ok(())
    }

    fn property(
        &mut self,
        name: &str,
        body: &'m Expr,
        at: &Place,
    ) -> R<Vec<(&'static str, String)>> {
        let mut items = Vec::new();
        let place = self.model.def_named(name).map_or(at, |def| &def.at);
        self.property_conjuncts(body, &[(name.to_string(), place.clone())], &mut items)?;
        let (initial, rest): (Vec<_>, Vec<_>) = items
            .into_iter()
            .partition(|(item, _)| self.level_of(item) <= 1);
        let mut parts = Vec::new();
        if !initial.is_empty() {
            let mut texts = Vec::new();
            for (item, _) in initial {
                texts.push(wrap(self.ex(item, &None, Mode::Prop)?, 5));
            }
            parts.push(("temporal", texts.join(" && ")));
        }
        for (item, chain) in rest {
            self.fair_path(name, chain);
            let part = self.property_part(item, at);
            self.pfair.path = None;
            parts.push(part?);
        }
        Ok(parts)
    }

    fn property_conjuncts(
        &self,
        e: &'m Expr,
        chain: &[(String, Place)],
        out: &mut Vec<(&'m Expr, Vec<(String, Place)>)>,
    ) -> R<()> {
        match &e.kind {
            Kind::Junction(true, items) => {
                for item in items {
                    self.property_conjuncts(item, chain, out)?;
                }
            }
            Kind::Name(name, args) if args.is_empty() && self.level_of(e) >= 2 => {
                match self.model.global(name, &e.at)? {
                    Global::Def(def) if def.params.is_empty() => match &def.body {
                        DefBody::Expr(body) => {
                            let mut inner = chain.to_vec();
                            inner.push((name.clone(), def.at.clone()));
                            self.property_conjuncts(body, &inner, out)?
                        }
                        _ => out.push((e, chain.to_vec())),
                    },
                    _ => out.push((e, chain.to_vec())),
                }
            }
            _ => out.push((e, chain.to_vec())),
        }
        Ok(())
    }

    fn property_part(&mut self, body: &'m Expr, _at: &Place) -> R<(&'static str, String)> {
        if let Kind::Always(inner) = &body.kind {
            if self.level_of(inner) <= 1 {
                return Ok(("invariant", self.ex(inner, &None, Mode::Prop)?.0));
            }
            if let Kind::Action(true, action, subscript) = &inner.kind {
                return Ok(("invariant", self.boxed(action, subscript, &None)?.0));
            }
        }
        self.plain_live = self.plain_live(body, 0);
        let text = self.tex(body, &None);
        self.plain_live = false;
        Ok(("temporal", self.with_premise(text?)?.0))
    }

    pub(super) fn tex_node(&mut self, e: &'m Expr, env: &Env<'m>) -> R<Text> {
        let at = &e.at;
        if self.level_of(e) <= 1 {
            return self.ex(e, env, Mode::Prop);
        }
        Ok(match &e.kind {
            Kind::Always(inner) => match &inner.kind {
                Kind::Eventually(step) if matches!(step.kind, Kind::Action(false, ..)) => {
                    let Kind::Action(false, action, subscript) = &step.kind else {
                        unreachable!()
                    };
                    (
                        format!(
                            "always {{ eventually {{ {} }} }}",
                            self.angled(action, subscript, env)?.0
                        ),
                        ATOM,
                    )
                }
                _ => (format!("always {{ {} }}", self.tex(inner, env)?.0), ATOM),
            },
            Kind::Eventually(inner) => match &inner.kind {
                Kind::Always(step) if matches!(step.kind, Kind::Action(true, ..)) => {
                    let Kind::Action(true, action, subscript) = &step.kind else {
                        unreachable!()
                    };
                    (
                        format!(
                            "eventually {{ always {{ {} }} }}",
                            self.boxed(action, subscript, env)?.0
                        ),
                        ATOM,
                    )
                }
                _ => (
                    format!("eventually {{ {} }}", self.tex(inner, env)?.0),
                    ATOM,
                ),
            },
            Kind::Binary(op, p, q) if op == "~>" => {
                let p = self.tex(p, env)?;
                let q = self.tex(q, env)?;
                (
                    format!("always {{ {} => eventually {{ {} }} }}", wrap(p, 3), q.0),
                    ATOM,
                )
            }
            Kind::Binary(op, p, q) if op == "=>" || op == "<=>" => {
                let level = if op == "=>" { 2 } else { 1 };
                let talia = if op == "=>" { "=>" } else { "<=>" };
                let p = self.tex(p, env)?;
                let q = self.tex(q, env)?;
                (
                    format!("{} {talia} {}", wrap(p, level + 1), wrap(q, level + 1)),
                    level,
                )
            }
            Kind::Junction(and, items) => {
                let (op, level) = if *and { ("&&", 4) } else { ("||", 3) };
                let mut parts = Vec::new();
                for item in items {
                    parts.push(wrap(self.tex(item, env)?, level + 1));
                }
                (parts.join(&format!(" {op} ")), level)
            }
            Kind::Unary(op, inner) if op == "~" => {
                (format!("!{}", wrap(self.tex(inner, env)?, 10)), 10)
            }
            Kind::Quant(all, binders, body) => {
                self.family_gate(*all, binders, body, env)?;
                let mark = if self.level_of(body) >= 3 && self.plain_live {
                    self.proven.len()
                } else {
                    self.check_quantifier_order(binders, body, &e.at, env)?
                };
                return self.proving(mark, |this| {
                    let (binders, inner, pushed) = this.binders(binders, env, Mode::Plain)?;
                    let body = this.tex(body, &inner);
                    this.scope.truncate(this.scope.len() - pushed);
                    let all = if *all { "all" } else { "any" };
                    Ok((format!("{all} {binders} {{ {} }}", body?.0), 0))
                });
            }
            Kind::Let(defs, body) => {
                let mut inner = env.clone();
                for def in defs {
                    match &def.body {
                        DefBody::Expr(value) => {
                            inner = bind(&inner, &def.name, Bind::Macro(value, inner.clone()))
                        }
                        _ => {
                            return refuse(
                                &def.at,
                                "a LET function definition in a temporal formula",
                            );
                        }
                    }
                }
                return self.tex(body, &inner);
            }
            Kind::Name(name, args) => {
                if let Some(Bind::Macro(value, defined)) = lookup(env, name).cloned() {
                    return self.tex(value, &defined);
                }
                match self.model.global(name, at)? {
                    Global::Def(def) => {
                        let DefBody::Expr(body) = &def.body else {
                            return refuse(at, "this definition here");
                        };
                        let mut inner: Env<'m> = None;
                        for ((param, _), arg) in def.params.iter().zip(args) {
                            inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
                        }
                        return self.tex(body, &inner);
                    }
                    _ => return refuse(at, "this name in a temporal formula"),
                }
            }
            Kind::If(condition, then, otherwise) => {
                let condition = self.tex(condition, env)?;
                let then = self.tex(then, env)?;
                let otherwise = self.tex(otherwise, env)?;
                (
                    format!(
                        "({} => {}) && (!{} => {})",
                        wrap(condition.clone(), 3),
                        wrap(then, 3),
                        wrap(condition, 10),
                        wrap(otherwise, 3)
                    ),
                    4,
                )
            }
            Kind::Fair(..) => return self.property_fair(e, env),
            _ => return refuse(at, "a temporal formula of this shape"),
        })
    }
}
