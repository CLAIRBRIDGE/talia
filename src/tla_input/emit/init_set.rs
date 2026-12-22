use super::super::ast::{DefBody, Expr, Kind};
use super::super::scope::Global;
use super::super::{Place, Refusal};
use super::action::Item;
use super::expr::{ATOM, Mode, wrap};
use super::stmt::Path;
use super::{Bind, Emitter, Env, R, bind, lookup};

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

impl<'m> Emitter<'m> {
    pub(super) fn init_as_set(&mut self, init: &'m Expr) -> R<String> {
        let variables = self.model.variables.len();
        let set = self.init_set(&[(init, None)], &Path::new(variables), &init.at)?;
        let state = self.names.value("init_state", &self.scope);
        let mut text = format!("init {{\n  choose {state} in {set} {{\n");
        for (index, (name, _)) in self.model.variables.iter().enumerate() {
            let value = if variables == 1 {
                state.clone()
            } else {
                format!("{state}.{index}")
            };
            text.push_str(&format!("    {} = {value}\n", self.global[name]));
        }
        text.push_str("  }\n}");
        Ok(text)
    }

    fn init_set(&mut self, items: &[Item<'m>], path: &Path, origin: &Place) -> R<String> {
        crate::stack::maybe_grow(|| self.init_set_inner(items, path, origin))
    }

    fn init_set_inner(&mut self, items: &[Item<'m>], path: &Path, origin: &Place) -> R<String> {
        let Some(((e, env), rest)) = items.split_first() else {
            if let Some(missing) = path.values.iter().position(Option::is_none) {
                let name = &self.model.variables[missing].0;
                return refuse(
                    origin,
                    &format!("an Init that does not set {name} on every path"),
                );
            }
            let values: Vec<String> = path.values.iter().flatten().cloned().collect();
            return Ok(if values.len() == 1 {
                format!("{{{}}}", values[0])
            } else {
                format!("{{({})}}", values.join(", "))
            });
        };
        let (e, env) = (*e, env.clone());
        if path.values.iter().all(Option::is_some) && !matches!(e.kind, Kind::Junction(true, _)) {
            let test = self.ex(e, &env, Mode::Init(path))?;
            let set = self.init_set(rest, path, origin)?;
            return Ok(format!(
                "(if {} {{ {set} }} else {{ set.empty() }})",
                test.0
            ));
        }
        let then = |first: Vec<Item<'m>>| -> Vec<Item<'m>> {
            let mut all = first;
            all.extend(rest.iter().cloned());
            all
        };
        match &e.kind {
            Kind::Junction(true, list) => {
                let items = then(list.iter().map(|item| (item, env.clone())).collect());
                return self.init_set(&items, path, origin);
            }
            Kind::Junction(false, alternatives) => {
                let mut sets = Vec::new();
                for alternative in alternatives {
                    let items = then(vec![(alternative, env.clone())]);
                    sets.push(self.init_set(&items, path, origin)?);
                }
                return Ok(format!("({})", sets.join(" union ")));
            }
            Kind::Let(defs, body) => {
                let mut inner = env.clone();
                for def in defs {
                    inner = match &def.body {
                        DefBody::Expr(value) => {
                            bind(&inner, &def.name, Bind::Macro(value, inner.clone()))
                        }
                        DefBody::Function(_, value)
                            if super::super::infer::mentions(value, &def.name) =>
                        {
                            return refuse(
                                &def.at,
                                "a recursive function definition in Init (census OP8)",
                            );
                        }
                        DefBody::Function(..) => {
                            bind(&inner, &def.name, Bind::Function(def, inner.clone()))
                        }
                        DefBody::Instance(_) => return refuse(&def.at, "LET with INSTANCE"),
                    };
                }
                return self.init_set(&then(vec![(body, inner)]), path, origin);
            }
            Kind::Name(name, args) => {
                if let Some(Bind::Macro(value, defined)) = lookup(&env, name).cloned() {
                    return self.init_set(&then(vec![(value, defined)]), path, origin);
                }
                if lookup(&env, name).is_none()
                    && let Ok(Global::Def(def)) = self.model.global(name, &e.at)
                    && !self.inf.recursive.contains(&def.name)
                    && let DefBody::Expr(body) = &def.body
                {
                    let mut inner: Env<'m> = None;
                    for ((param, _), arg) in def.params.iter().zip(args) {
                        inner = bind(&inner, param, Bind::Macro(arg, env.clone()));
                    }
                    return self.init_set(&then(vec![(body, inner)]), path, origin);
                }
            }
            Kind::If(condition, a, b) => {
                let condition = self.ex(condition, &env, Mode::Init(path))?;
                let a = self.init_set(&then(vec![(a, env.clone())]), path, origin)?;
                let b = self.init_set(&then(vec![(b, env.clone())]), path, origin)?;
                return Ok(format!("(if {} {{ {a} }} else {{ {b} }})", condition.0));
            }
            Kind::Quant(false, binders, body) => {
                let (binders, inner, pushed) = self.binders(binders, &env, Mode::Init(path))?;
                let state = self.names.value("s", &self.scope);
                self.scope.push(state.clone());
                let set = self.init_set(&then(vec![(body, inner)]), path, origin);
                self.scope.truncate(self.scope.len() - pushed - 1);
                return Ok(format!("{{{state} for {binders}, {state} in {}}}", set?));
            }
            Kind::Binary(op, lhs, rhs) if op == "=" || op == "\\in" => {
                if let Some(variable) = self
                    .var_of(lhs, &env)
                    .filter(|variable| !path.determined(*variable))
                {
                    if op == "=" {
                        let value = self.ex(rhs, &env, Mode::Init(path))?;
                        let mut written: Vec<bool> =
                            path.values.iter().map(Option::is_some).collect();
                        written[variable] = true;
                        self.check_init_write_order(rhs, &env, &value.0, rest, &written, &e.at)?;
                        let next = path.set(variable, wrap(value, ATOM), true);
                        return self.init_set(rest, &next, origin);
                    }
                    if self.special_set(rhs, &env) {
                        return refuse(
                            &rhs.at,
                            "x \\in S in Init where S is infinite or a set of functions (census FUN4)",
                        );
                    }
                    let domain = self.ex(rhs, &env, Mode::Init(path))?;
                    let name = &self.model.variables[variable].0;
                    let bound = self.names.value(&format!("{name}_init"), &self.scope);
                    self.scope.push(bound.clone());
                    let state = self.names.value("s", &self.scope);
                    self.scope.push(state.clone());
                    let set = self.init_set(rest, &path.set(variable, bound.clone(), true), origin);
                    self.scope.truncate(self.scope.len() - 2);
                    return Ok(format!(
                        "{{{state} for {bound} in {}, {state} in {}}}",
                        domain.0, set?
                    ));
                }
            }
            _ => {}
        }
        if self.level_of(e) <= 1 {
            let test = self.ex(e, &env, Mode::Init(path))?;
            let set = self.init_set(rest, path, origin)?;
            return Ok(format!(
                "(if {} {{ {set} }} else {{ set.empty() }})",
                test.0
            ));
        }
        refuse(&e.at, "an Init conjunct of this shape (census ACT2)")
    }
}
