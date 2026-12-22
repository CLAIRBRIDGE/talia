use super::super::ast::{DefBody, Expr, Kind};
use super::super::cfg::Value;
use super::super::scope::Global;
use super::super::types::Ty;
use super::super::{Place, Refusal};
use super::expr::wrap;
use super::expr::{ATOM, Mode, Text, string_literal};
use super::{Bind, Emitter, Env, R, bind, lookup};

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

impl<'m> Emitter<'m> {
    pub(super) fn name(
        &mut self,
        e: &'m Expr,
        name: &str,
        args: &'m [Expr],
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let at = &e.at;
        super::action::output_call::refuse_output_call(e)?;
        if mode.primed()
            && args.is_empty()
            && let Some(index) = self.slot(name, env)
        {
            return match &self.pfair.slots[index].local {
                Some(local) => Ok((local.clone(), ATOM)),
                None => refuse(at, "an abstract prime read before the action assigns it"),
            };
        }
        if let Some(local) = lookup(env, name).cloned() {
            return match local {
                Bind::Name(talia, _) => Ok((talia, ATOM)),
                Bind::Macro(value, defined) => self.ex(value, &defined, mode),
                Bind::Function(def, defined) => self.function_value(def, &defined, mode),
                Bind::At(text) => Ok((text, ATOM)),
                Bind::Lifted(..) => refuse(
                    at,
                    "a recursive function definition used other than as f[x] (census OP8)",
                ),
                Bind::Guard(_) => unreachable!("a guard has no name"),
            };
        }
        if name == "\\X" {
            if args.iter().any(|arg| self.special_set(arg, env)) {
                return refuse(at, "a product with an infinite set (census SET12)");
            }
            let mut domains = Vec::new();
            for arg in args {
                domains.push(self.ex(arg, env, mode)?.0);
            }
            let mut bound = Vec::new();
            for _ in args {
                let name = self.names.value("x", &self.scope);
                self.scope.push(name.clone());
                bound.push(name);
            }
            self.scope.truncate(self.scope.len() - bound.len());
            let binders: Vec<String> = bound
                .iter()
                .zip(&domains)
                .map(|(name, domain)| format!("{name} in {domain}"))
                .collect();
            return Ok((
                format!("{{({}) for {}}}", bound.join(", "), binders.join(", ")),
                ATOM,
            ));
        }
        match self.model.global(name, at)? {
            Global::Var(index) => {
                let talia = self.global[name].clone();
                match mode {
                    Mode::Plain | Mode::Action(_) | Mode::Prop => Ok((talia, ATOM)),
                    Mode::PropPrimed => Ok((format!("{talia}'"), ATOM)),
                    Mode::Init(path) => match &path.values[index] {
                        Some(value) => Ok((value.clone(), 0)),
                        None => refuse(at, &format!("Init reads {name} before it sets it")),
                    },
                    Mode::ActionPrimed(path) => match &path.values[index] {
                        Some(value) => Ok((value.clone(), 0)),
                        None => refuse(
                            at,
                            &format!("{name}' is read before the action sets it (TLC stops here)"),
                        ),
                    },
                }
            }
            Global::Const(_, Value::Model(value)) if self.ctor.contains_key(value) => {
                let ctor = self.ctor[value].clone();
                if !self.out.members.iter().any(|(known, _)| *known == ctor) {
                    self.out.members.push((ctor.clone(), at.clone()));
                }
                Ok((ctor, ATOM))
            }
            Global::Const(index, _) => {
                self.used_consts.insert(index);
                Ok((self.global[name].clone(), ATOM))
            }
            Global::Def(def) => {
                super::action::output_call::refuse_unmarked(def, at)?;
                let level = self.inf.defs.get(&def.name).map_or(0, |ty| ty.level);
                let inline = level >= 2
                    || (level >= 1 && (mode.primed() || matches!(mode, Mode::Init(_))))
                    || (level >= 1 && self.uses_enabled(&def.name, &mut Vec::new()));
                if inline && self.inf.recursive.contains(&def.name) {
                    return refuse(
                        at,
                        "a recursive operator read in Init, after a prime, or in an action (census OP5)",
                    );
                }
                if inline {
                    let mut inner: Env<'m> = None;
                    for ((param, _), arg) in def.params.iter().zip(args) {
                        inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
                    }
                    return match &def.body {
                        DefBody::Expr(body) => self.ex(body, &inner, mode),
                        DefBody::Function(..) => self.function_value(def, &inner, mode),
                        DefBody::Instance(_) => refuse(at, "a named INSTANCE (census INST2)"),
                    };
                }
                let mut parts = Vec::new();
                let mut stops = None;
                for arg in args {
                    let text = self.ex(arg, env, mode)?.0;
                    if stops.is_none()
                        && (text.contains("unreachable(") || self.may_stop_in(arg, env))
                    {
                        stops = Some(arg);
                    }
                    parts.push(text);
                }
                if let Some(arg) = stops {
                    if self.inf.recursive.contains(&def.name) {
                        return refuse(
                            &arg.at,
                            "an argument of a recursive operator that can reach a place where TLC stops: Talia evaluates the argument at the call, TLC only where the body reads it",
                        );
                    }
                    let mut inner: Env<'m> = None;
                    for ((param, _), arg) in def.params.iter().zip(args) {
                        inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
                    }
                    return match &def.body {
                        DefBody::Expr(body) => self.ex(body, &inner, mode),
                        DefBody::Function(..) => self.function_value(def, &inner, mode),
                        DefBody::Instance(_) => refuse(at, "a named INSTANCE (census INST2)"),
                    };
                }
                self.needed.insert(def.name.clone());
                if let Some(uses) = &mut self.uses {
                    uses.insert(def.name.clone());
                }
                let talia = self.global[&def.name].clone();
                if def.params.is_empty() {
                    return Ok((talia, ATOM));
                }
                Ok((format!("{talia}({})", parts.join(", ")), ATOM))
            }
            Global::Builtin(builtin) => self.builtin(builtin, args, at, env, mode),
        }
    }

    pub(super) fn function_value(
        &mut self,
        def: &'m super::super::ast::Def,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let DefBody::Function(binders, body) = &def.body else {
            unreachable!("a function definition")
        };
        if matches!(
            self.inf
                .defs
                .get(&def.name)
                .map(|ty| self.inf.u.resolve(&ty.result)),
            Some(Ty::Seq(_))
        ) {
            return self.sequence_function(binders, body, env, mode, &def.at);
        }
        let (binders, inner, pushed) = self.binders(binders, env, mode)?;
        let body = self.ex(body, &inner, mode);
        self.scope.truncate(self.scope.len() - pushed);
        Ok((
            format!("{{{binders} |-> {}}}", super::expr::unblock(body?.0)),
            ATOM,
        ))
    }

    pub(super) fn builtin(
        &mut self,
        name: &str,
        args: &'m [Expr],
        at: &Place,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        if let ("SelectSeq", [list, test]) = (name, args) {
            let Kind::Lambda(names, body) = &test.kind else {
                return refuse(
                    at,
                    "SelectSeq with an operator argument of this shape (census OP3)",
                );
            };
            let list = self.ex(list, env, mode)?;
            let talia = self.names.value(&names[0], &self.scope);
            self.scope.push(talia.clone());
            let inner = bind(env, &names[0], Bind::Name(talia.clone(), Vec::new()));
            let body = self.ex(body, &inner, mode);
            self.scope.pop();
            return Ok((
                format!(
                    "[{talia} in {} | {}]",
                    list.0,
                    super::expr::unblock(body?.0)
                ),
                ATOM,
            ));
        }
        let mut parts = Vec::new();
        for arg in args {
            parts.push(self.ex(arg, env, mode)?);
        }
        if name.starts_with('§') {
            return self.native(name, args, parts, at);
        }
        Ok(match name {
            "BOOLEAN" => ("{False, True}".into(), ATOM),
            "Len" => (format!("length({})", parts.remove(0).0), ATOM),
            "Append" => {
                let list = parts.remove(0).0;
                (format!("list.append({list}, {})", parts.remove(0).0), ATOM)
            }
            "Head" => (format!("list.first({})", parts.remove(0).0), ATOM),
            "Tail" => (format!("list.rest({})", parts.remove(0).0), ATOM),
            "SubSeq" => {
                let index = self.names.value("i", &self.scope);
                let list = wrap(parts.remove(0), ATOM);
                let low = wrap(parts.remove(0), 8);
                let high = wrap(parts.remove(0), 8);
                (
                    format!("[{list}[{index} - 1] for {index} in set.to_list({low} .. {high})]"),
                    ATOM,
                )
            }
            "Cardinality" => (format!("{}.size", wrap(parts.remove(0), ATOM)), ATOM),
            "IsFiniteSet" => ("True".into(), ATOM),
            "Print" | "PrintT" => {
                self.note_print(at);
                let out = wrap(parts.remove(0), 6);
                let test = format!("{out} == {out}");
                match parts.pop() {
                    Some(value) => (
                        format!("if {test} {{ {} }} else {{ {} }}", value.0, value.0),
                        0,
                    ),
                    None => (test, 5),
                }
            }
            _ => return refuse(at, &format!("{name} as a value (census SET12)")),
        })
    }

    pub fn value_text(&self, value: &Value, ty: &Ty, at: &Place) -> R<String> {
        Ok(match (value, ty) {
            (Value::Int(number), _) => number.to_string(),
            (Value::Bool(flag), _) => (if *flag { "True" } else { "False" }).into(),
            (Value::Str(text), _) => string_literal(text),
            (Value::Model(name), _) => self.ctor.get(name).cloned().ok_or_else(|| {
                Refusal::internal(
                    at.clone(),
                    &format!("no constructor for the model value {name}"),
                )
            })?,
            (Value::Set(items), Ty::Set(element)) => {
                let items: R<Vec<String>> = items
                    .iter()
                    .map(|item| self.value_text(item, element, at))
                    .collect();
                format!("{{{}}}", items?.join(", "))
            }
            (Value::Tuple(items), Ty::Tuple(types)) if types.len() == items.len() => {
                let items: R<Vec<String>> = items
                    .iter()
                    .zip(types)
                    .map(|(item, ty)| self.value_text(item, ty, at))
                    .collect();
                format!("({})", items?.join(", "))
            }
            (Value::Tuple(items), Ty::Seq(element)) => {
                let items: R<Vec<String>> = items
                    .iter()
                    .map(|item| self.value_text(item, element, at))
                    .collect();
                format!("[{}]", items?.join(", "))
            }
            _ => return refuse(at, "a cfg value of this shape"),
        })
    }
    pub(super) fn enabled(
        &mut self,
        at: &Place,
        action: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        if mode.primed() || matches!(mode, Mode::Init(_)) {
            return refuse(at, "ENABLED in Init or after a prime (census TMP11)");
        }
        let Kind::Name(name, args) = &action.kind else {
            return refuse(
                at,
                "ENABLED of an action expression that is not a named action (census TMP11)",
            );
        };
        if lookup(env, name).is_some() {
            return refuse(at, "ENABLED of a local name (census TMP11)");
        }
        let Ok(Global::Def(def)) = self.model.global(name, at) else {
            return refuse(at, "ENABLED of a name that is not an action (census TMP11)");
        };
        let level = self.inf.defs.get(&def.name).map_or(0, |ty| ty.level);
        if level != 2 || !matches!(def.body, DefBody::Expr(_)) {
            return refuse(at, "ENABLED of a name that is not an action (census TMP11)");
        }
        if args.is_empty() && self.step_def.as_deref() == Some(name.as_str()) {
            return Ok(("enabled step".into(), 0));
        }
        let mut parts = Vec::new();
        for arg in args {
            if self.level_of(arg) > 1 {
                return refuse(&arg.at, "an action argument of ENABLED that is not a value");
            }
            parts.push(self.ex(arg, env, mode)?.0);
        }
        self.enabled_actions.insert(def.name.clone());
        let talia = self.global[&def.name].clone();
        Ok(if parts.is_empty() {
            (format!("enabled {talia}"), 0)
        } else {
            (format!("enabled {talia}({})", parts.join(", ")), 0)
        })
    }

    pub(super) fn uses_enabled(&self, def: &str, seen: &mut Vec<String>) -> bool {
        if seen.iter().any(|known| known == def) {
            return false;
        }
        seen.push(def.to_string());
        let Some(found) = self.model.defs.get(def) else {
            return false;
        };
        let body = match &found.body {
            DefBody::Expr(body) | DefBody::Function(_, body) => body,
            DefBody::Instance(_) => return false,
        };
        let mut stack = vec![body];
        while let Some(e) = stack.pop() {
            match &e.kind {
                Kind::Enabled(_) => return true,
                Kind::Name(name, _) => {
                    if let Some(used) = self.model.def_named(name)
                        && self.uses_enabled(&used.name, seen)
                    {
                        return true;
                    }
                }
                _ => {}
            }
            stack.extend(super::stmt::children(e));
        }
        false
    }
}

impl Emitter<'_> {
    fn note_print(&mut self, at: &Place) {
        const NOTE: &str =
            "Print and PrintT keep their value; the import does not print their text";
        if !self.out.notes.iter().any(|note| note.ends_with(NOTE)) {
            self.out.notes.push(format!("{at}: {NOTE}"));
        }
    }
}
