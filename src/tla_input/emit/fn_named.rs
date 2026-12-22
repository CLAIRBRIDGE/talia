use super::super::ast::{Expr, Kind, Pattern};
use super::expr::{ATOM, Mode, Text, wrap};
use super::fn_points::Fun;
use super::{Bind, Emitter, Env, R, bind};
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicBool, Ordering};

static CHOOSE_POINTS_OFF: AtomicBool = AtomicBool::new(false);

pub fn disable_choose_points() {
    CHOOSE_POINTS_OFF.store(true, Ordering::Relaxed);
}

impl<'m> Emitter<'m> {
    pub(super) fn fn_named_call(
        &mut self,
        fun: &Fun<'m>,
        args: &'m [Expr],
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Option<Text>> {
        let plain = fun.env.is_none()
            && fun.steps.is_empty()
            && fun.binders.len() == args.len()
            && fun
                .name
                .chars()
                .all(|c| c.is_alphanumeric() || c == '_' || c == '!')
            && fun.binders.iter().all(|binder| {
                matches!(binder.pattern, Pattern::Name(_))
                    && binder
                        .domain
                        .as_ref()
                        .is_some_and(|domain| self.level_of(domain) == 0)
            })
            && self.level_of(fun.body) == 0;
        if !plain {
            return Ok(None);
        }
        let (name, ok) = match self.fns.named.get(&fun.key) {
            Some(known) => known.clone(),
            None => match self.fn_named_write(fun)? {
                Some(name) => {
                    let ok = self.fn_ok_write(fun, &name);
                    self.fns.named.insert(fun.key, (name.clone(), ok.clone()));
                    (name, ok)
                }
                None => return Ok(None),
            },
        };
        let mut parts = Vec::new();
        for arg in args {
            parts.push(self.ex(arg, env, mode)?);
        }
        let call = format!(
            "{name}({})",
            parts
                .iter()
                .map(|part| part.0.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        );
        let Some(ok) = ok else {
            return Ok(Some((call, ATOM)));
        };
        let key = wrap(parts.remove(0), 6);
        Ok(Some((
            format!("(if {key} in {ok} {{ {ok}[{key}] }} else {{ {call} }})"),
            ATOM,
        )))
    }

    fn fn_ok_write(&mut self, fun: &Fun<'m>, name: &str) -> Option<String> {
        let ([binder], Kind::Choose(choose, condition)) = (fun.binders, &fun.body.kind) else {
            return None;
        };
        if CHOOSE_POINTS_OFF.load(Ordering::Relaxed)
            || !matches!(choose.pattern, Pattern::Name(_))
            || choose.domain.is_none()
            || self.body_stops(fun.binders, fun.body, &fun.env, true)
        {
            return None;
        }
        let (Pattern::Name(bound), Some(domain)) = (&binder.pattern, &binder.domain) else {
            return None;
        };
        if self.body_may_stop(&[], domain, &fun.env) {
            return None;
        }
        let at = &fun.body.at;
        let key_ty = match self.ty_of(domain) {
            super::super::types::Ty::Set(key_ty) => self.ty_text(&key_ty, at).ok()?,
            _ => return None,
        };
        let value_ty = self.ty_text(&self.ty_of(fun.body), at).ok()?;
        let ok = self.names.global(&format!("{name}_ok"));
        let saved = self.scope.len();
        let saved_uses = self.uses.replace(BTreeSet::new());
        let mut written = || -> R<String> {
            let set = self.ex(domain, &None, Mode::Plain)?.0;
            let point = self.names.value(bound, &self.scope);
            self.scope.push(point.clone());
            let filter = self.names.value(bound, &self.scope);
            self.scope.push(filter.clone());
            let inner = bind(&None, bound, Bind::Name(filter.clone(), Vec::new()));
            let one = std::slice::from_ref(&**choose);
            let (binders, inner, pushed) = self.binders(one, &inner, Mode::Plain)?;
            let witness = self.ex(condition, &inner, Mode::Plain)?.0;
            self.scope.truncate(self.scope.len() - pushed - 1);
            let inner = bind(&None, bound, Bind::Name(point.clone(), Vec::new()));
            let value = self.ex(fun.body, &inner, Mode::Plain)?.0;
            Ok(format!(
                "{{{point} in {{{filter} in {set} | any {binders} {{ {witness} }}}} |-> {value}}}"
            ))
        };
        let text = written();
        self.scope.truncate(saved);
        let uses = std::mem::replace(&mut self.uses, saved_uses).unwrap_or_default();
        let text = text.ok()?;
        let order = self.out.defs.keys().next_back().map_or(0, |last| last + 1);
        let order = order.max(self.model.def_order.len());
        let mark = format!("#fn#{ok}");
        let def = format!("const {ok}: Map({key_ty}, {value_ty}) = {text}");
        self.out.defs.insert(order, def);
        self.out
            .def_uses
            .insert(order, (mark.clone(), uses.clone()));
        if let Some(outer) = &mut self.uses {
            outer.extend(uses);
            outer.insert(mark);
        }
        Some(ok)
    }

    fn fn_named_write(&mut self, fun: &Fun<'m>) -> R<Option<String>> {
        let at = &fun.body.at;
        let Ok(value_ty) = self.ty_text(&self.ty_of(fun.body), at) else {
            return Ok(None);
        };
        let mut keys = Vec::new();
        for binder in fun.binders {
            let domain = binder.domain.as_ref().expect("a plain binder");
            let super::super::types::Ty::Set(key_ty) = self.ty_of(domain) else {
                return Ok(None);
            };
            let Ok(key_ty) = self.ty_text(&key_ty, at) else {
                return Ok(None);
            };
            keys.push(key_ty);
        }
        let name = self
            .names
            .global(&format!("{}_at", fun.name.replace('!', "_")));
        let saved = self.scope.len();
        let mut inner: Env<'m> = None;
        let (mut params, mut tests) = (Vec::new(), Vec::new());
        let saved_uses = self.uses.replace(BTreeSet::new());
        let mut written = || -> R<String> {
            for (binder, key_ty) in fun.binders.iter().zip(&keys) {
                let (Pattern::Name(bound), Some(domain)) = (&binder.pattern, &binder.domain) else {
                    unreachable!("a plain binder");
                };
                let talia = self.names.value(bound, &self.scope);
                self.scope.push(talia.clone());
                params.push(format!("{talia}: {key_ty}"));
                let test = self.membership((talia.clone(), ATOM), domain, &None, Mode::Plain)?;
                tests.push(wrap(test, 5));
                inner = bind(&inner, bound, Bind::Name(talia, Vec::new()));
            }
            Ok(self.ex(fun.body, &inner, Mode::Plain)?.0)
        };
        let text = written();
        self.scope.truncate(saved);
        let uses = std::mem::replace(&mut self.uses, saved_uses).unwrap_or_default();
        let text = text?;
        let order = self
            .out
            .defs
            .keys()
            .next_back()
            .map_or(0, |last| last + 1)
            .max(self.model.def_order.len());
        let mark = format!("#fn#{name}");
        self.out.defs.insert(
            order,
            format!(
                "fn {name}({}) -> {value_ty}\n  requires {}\n{{\n  {text}\n}}",
                params.join(", "),
                tests.join(" && ")
            ),
        );
        self.out
            .def_uses
            .insert(order, (mark.clone(), uses.clone()));
        if let Some(outer) = &mut self.uses {
            outer.extend(uses);
            outer.insert(mark);
        }
        Ok(Some(name))
    }
}
