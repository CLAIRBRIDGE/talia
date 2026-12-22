use super::super::super::ast::{DefBody, Expr, Kind};
use super::super::super::names::snake;
use super::super::super::sumty::{Conv, Mapping, Payload, Plan, STy};
use super::super::super::{Place, Refusal};
use super::super::expr::{ATOM, Mode, Text, unblock, unreachable_at, wrap};
use super::super::{Emitter, Env, R};
use std::rc::Rc;

enum Value {
    Text(Text),
    Fields(Vec<(String, String)>),
}

fn not_built<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(
        at.clone(),
        &format!("{what} (not supported yet for a model that declares a sum)"),
    ))
}

impl<'m> Emitter<'m> {
    fn plan(&self) -> Rc<Plan> {
        self.inf.plan.clone().expect("a model on the solver path")
    }

    fn plan_conv_of(&self, node: usize) -> Option<(Conv, STy)> {
        self.inf
            .plan_copy
            .get(&node)
            .cloned()
            .or_else(|| self.plan().convs.get(&node).cloned())
    }

    pub(super) fn plan_checked(&self, e: &Expr) -> bool {
        let node = e as *const Expr as usize;
        let plan = self.plan();
        if plan.dominated.contains(&node) && plan_conv_free(&plan, node) {
            return false;
        }
        let conv = self
            .plan_conv_of(node)
            .map(|(conv, _)| conv)
            .or_else(|| plan.reads.get(&node).map(|(conv, _, _)| conv.clone()));
        conv.is_some_and(|conv| checked(&conv))
    }

    pub(super) fn plan_text(&mut self, e: &'m Expr, env: &Env<'m>, mode: Mode) -> R<Text> {
        let node = e as *const Expr as usize;
        let plan = self.plan();
        let found = plan.node_ty.get(&node).cloned().unwrap_or(STy::Unknown);
        if let Some((conv, expected)) = self.plan_conv_of(node) {
            if let Conv::Copy { def, ty } = &conv {
                return self.copy_text(def, ty, e, env, mode);
            }
            if let (Conv::Image(inner), Kind::RecordSet(fields), STy::Set(f), STy::Set(x)) =
                (&conv, &e.kind, &found, &expected)
            {
                return self.record_set_image(inner, fields, f, x, env, mode, &e.at);
            }
            if let (Conv::Ctor { sum, ctor, inner }, Kind::Record(_)) = (&conv, &e.kind)
                && **inner == Conv::Same
                && matches!(plan.tables.sums[*sum].mapping, Mapping::Tag(_))
            {
                return self.tag_record(*sum, *ctor, e, env, mode);
            }
            let value = self.ex_plain(e, env, mode)?;
            return self.render(&conv, Value::Text(value), &found, &expected, &e.at);
        }
        if let Some((conv, _, what)) = plan.reads.get(&node) {
            let value = self.ex_plain(e, env, mode)?;
            if let (true, Conv::Narrow { sum, ctor, inner }) =
                (plan.dominated.contains(&node), conv)
                && **inner == Conv::Same
                && matches!(plan.tables.sums[*sum].mapping, Mapping::Kind)
            {
                let name = self.inf.sums[*sum].ctors[*ctor].0.clone();
                let bound = self.names.value("v", &self.scope);
                return Ok((
                    format!(
                        "pick {{{bound} for {name}(value: {bound}) in {{{}}}}}",
                        wrap(value, ATOM)
                    ),
                    ATOM,
                ));
            }
            return self.read_text(conv, value, &found, what, &e.at);
        }
        Err(Refusal::internal(
            e.at.clone(),
            "a node marked for the solver's plan that the plan does not hold",
        ))
    }

    fn render(
        &mut self,
        conv: &Conv,
        value: Value,
        found: &STy,
        expected: &STy,
        at: &Place,
    ) -> R<Text> {
        let plan = self.plan();
        match conv {
            Conv::Same | Conv::InPlace => self.plan_value(value, found, at),
            Conv::Ctor { sum, ctor, inner } => {
                let decl = &plan.tables.sums[*sum];
                let name = self.inf.sums[*sum].ctors[*ctor].0.clone();
                let payload = decl.value_ty(*ctor);
                match (&decl.mapping, &decl.ctors[*ctor].payload) {
                    (Mapping::Kind, Payload::One(_)) => {
                        let inner = self.render(inner, value, found, &payload, at)?;
                        Ok((format!("{name}({})", inner.0), ATOM))
                    }
                    (Mapping::Tag(_), Payload::Fields(fields)) => {
                        if fields.is_empty() {
                            return Ok((name, ATOM));
                        }
                        let parts = self.fields_of(inner, value, found, &payload, at)?;
                        let mut given = Vec::new();
                        for (field, _) in fields {
                            let Some((_, text)) = parts.iter().find(|(known, _)| known == field)
                            else {
                                return Err(Refusal::internal(
                                    at.clone(),
                                    "a field of a constructor by tag",
                                ));
                            };
                            given.push(format!("{}: {text}", snake(field)));
                        }
                        Ok((format!("{name}({})", given.join(", ")), ATOM))
                    }
                    (Mapping::Kind, Payload::Nil(_)) => Ok((name, ATOM)),
                    _ => not_built(at, "a constructor of this kind of sum"),
                }
            }
            Conv::Some(inner) => {
                let STy::Opt(payload, _) = expected else {
                    return Err(Refusal::internal(
                        at.clone(),
                        "Some of a value that is not an Option",
                    ));
                };
                let inner = self.render(inner, value, found, payload, at)?;
                Ok((format!("Some({})", inner.0), ATOM))
            }
            Conv::NoneValue => Ok(("None".into(), ATOM)),
            Conv::Image(inner) => {
                let (STy::Set(f), STy::Set(x)) = (found, expected) else {
                    return Err(Refusal::internal(
                        at.clone(),
                        "an image of a value that is not a set",
                    ));
                };
                let set = self.plan_value(value, found, at)?;
                let bound = self.names.value("v", &self.scope);
                self.scope.push(bound.clone());
                let body = self.render(inner, Value::Text((bound.clone(), ATOM)), f, x, at);
                self.scope.pop();
                Ok((
                    format!(
                        "{{{} for {bound} in {}}}",
                        unblock(body?.0),
                        wrap(set, ATOM)
                    ),
                    ATOM,
                ))
            }
            Conv::Tuple(items) => {
                let (STy::Tuple(fs), STy::Tuple(xs)) = (found, expected) else {
                    return Err(Refusal::internal(
                        at.clone(),
                        "a tuple rebuilt from a value that is not a tuple",
                    ));
                };
                let whole = self.plan_value(value, found, at)?;
                let mut parts = Vec::new();
                for (index, ((item, f), x)) in items.iter().zip(fs).zip(xs).enumerate() {
                    let part = (format!("{}.{index}", wrap(whole.clone(), ATOM)), ATOM);
                    parts.push(self.render(item, Value::Text(part), f, x, at)?.0);
                }
                Ok((format!("({})", parts.join(", ")), ATOM))
            }
            Conv::Record(_) => {
                let parts = self.fields_of(conv, value, found, expected, at)?;
                let ty = self.inf.sty(expected)?;
                Ok((self.record_value(&ty, parts, at)?, ATOM))
            }
            Conv::Values(inner) => {
                let (STy::Map(_, f), STy::Map(_, x)) = (found, expected) else {
                    return Err(Refusal::internal(
                        at.clone(),
                        "a map converted from a value that is not a map",
                    ));
                };
                let map = wrap(self.plan_value(value, found, at)?, ATOM);
                let key = self.names.value("k", &self.scope);
                self.scope.push(key.clone());
                let body = self.render(
                    inner,
                    Value::Text((format!("{map}[{key}]"), ATOM)),
                    f,
                    x,
                    at,
                );
                self.scope.pop();
                Ok((
                    format!("{{{key} in {map}.keys |-> {}}}", unblock(body?.0)),
                    ATOM,
                ))
            }
            Conv::Narrow { .. } | Conv::Unwrap(_) | Conv::Field { .. } => {
                let text = self.plan_value(value, found, at)?;
                self.read_text(conv, text, found, "a key of a function", at)
            }
            Conv::List(_) => not_built(at, "a list converted point by point"),
            Conv::Skip(_) => not_built(at, "an EXCEPT key of a declared sum"),
            Conv::Copy { .. } => Err(Refusal::internal(at.clone(), "a copy inside a conversion")),
        }
    }

    fn fields_of(
        &mut self,
        conv: &Conv,
        value: Value,
        found: &STy,
        expected: &STy,
        at: &Place,
    ) -> R<Vec<(String, String)>> {
        let (STy::Record(fs), STy::Record(xs)) = (found, expected) else {
            return Err(Refusal::internal(
                at.clone(),
                "the fields of a value that is not a record",
            ));
        };
        let convs = match conv {
            Conv::Record(convs) => convs.clone(),
            _ => Default::default(),
        };
        let mut out = Vec::new();
        for (field, x) in xs {
            let Some(f) = fs.get(field) else {
                return Err(Refusal::internal(
                    at.clone(),
                    "a field that the record lacks",
                ));
            };
            let part = match &value {
                Value::Fields(given) => match given.iter().find(|(known, _)| known == field) {
                    Some((_, text)) => (text.clone(), ATOM),
                    None => return Err(Refusal::internal(at.clone(), "a field of a record set")),
                },
                Value::Text(text) => (
                    format!("{}.{}", wrap(text.clone(), ATOM), snake(field)),
                    ATOM,
                ),
            };
            let part_conv = convs.get(field).cloned().unwrap_or(Conv::Same);
            out.push((
                field.clone(),
                self.render(&part_conv, Value::Text(part), f, x, at)?.0,
            ));
        }
        Ok(out)
    }

    fn plan_value(&mut self, value: Value, found: &STy, at: &Place) -> R<Text> {
        match value {
            Value::Text(text) => Ok(text),
            Value::Fields(given) => {
                let ty = self.inf.sty(found)?;
                Ok((self.record_value(&ty, given, at)?, ATOM))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn record_set_image(
        &mut self,
        inner: &Conv,
        fields: &'m [(String, Expr)],
        found: &STy,
        expected: &STy,
        env: &Env<'m>,
        mode: Mode,
        at: &Place,
    ) -> R<Text> {
        let mut given = Vec::new();
        let mut binders = Vec::new();
        for (field, set) in fields {
            let domain = self.ex(set, env, mode)?;
            let bound = self.names.value(field, &self.scope);
            self.scope.push(bound.clone());
            given.push((field.clone(), bound.clone()));
            binders.push(format!("{bound} in {}", domain.0));
        }
        let body = self.render(inner, Value::Fields(given), found, expected, at);
        self.scope.truncate(self.scope.len() - fields.len());
        Ok((
            format!("{{{} for {}}}", unblock(body?.0), binders.join(", ")),
            ATOM,
        ))
    }

    fn read_text(
        &mut self,
        conv: &Conv,
        value: Text,
        found: &STy,
        what: &str,
        at: &Place,
    ) -> R<Text> {
        let plan = self.plan();
        match conv {
            Conv::Same | Conv::Field { .. } => Ok(value),
            Conv::Narrow { sum, ctor, inner } => {
                let decl = &plan.tables.sums[*sum];
                if !matches!(decl.mapping, Mapping::Kind) {
                    return not_built(at, "a checked read of a constructor of a sum by tag");
                }
                let name = self.inf.sums[*sum].ctors[*ctor].0.clone();
                let value = wrap(value, ATOM);
                let bound = self.names.value("v", &self.scope);
                let stop = unreachable_at(at, &format!("the value is read as {what}"));
                let text = format!(
                    "if (any {name}(..) in {{{value}}} {{ True }}) {{ pick {{{bound} for {name}(value: {bound}) in {{{value}}}}} }} else {{ {stop} }}"
                );
                self.read_text(inner, (text, 0), &decl.value_ty(*ctor), what, at)
            }
            Conv::Unwrap(inner) => {
                let STy::Opt(payload, _) = found else {
                    return Err(Refusal::internal(
                        at.clone(),
                        "an unwrap of a value that is not an Option",
                    ));
                };
                let value = wrap(value, ATOM);
                let ty = self.inf.sty(payload)?;
                let default = self.default_value(&ty, at)?;
                let stop = unreachable_at(at, &format!("the none value is read as {what}"));
                let text =
                    format!("if {value} != None {{ {value} ?? {default} }} else {{ {stop} }}");
                self.read_text(inner, (text, 0), payload, what, at)
            }
            _ => not_built(at, "this checked read"),
        }
    }

    fn copy_text(
        &mut self,
        def: &str,
        ty: &STy,
        e: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let plan = self.plan();
        let model = self.model;
        let (Some(DefBody::Expr(body)), Some(convs)) = (
            model.def_named(def).map(|known| &known.body),
            plan.copies.get(&(def.to_string(), ty.clone())),
        ) else {
            return Err(Refusal::internal(
                e.at.clone(),
                "a copy that the plan does not hold",
            ));
        };
        let saved_copy = std::mem::take(&mut self.inf.plan_copy);
        let mut saved = Vec::new();
        for (node, conv, expected) in convs {
            self.inf
                .plan_copy
                .insert(*node, (conv.clone(), expected.clone()));
            let key = *node as *const Expr;
            saved.push((
                key,
                self.inf
                    .coerce
                    .insert(key, super::super::super::infer_opt::Coerce::Plan),
            ));
        }
        let text = self.ex(body, env, mode);
        for (key, old) in saved {
            match old {
                Some(old) => self.inf.coerce.insert(key, old),
                None => self.inf.coerce.remove(&key),
            };
        }
        self.inf.plan_copy = saved_copy;
        text
    }
}

fn plan_conv_free(plan: &Plan, node: usize) -> bool {
    !plan.convs.contains_key(&node)
        && matches!(plan.reads.get(&node), Some((Conv::Narrow { sum, inner, .. }, _, _))
            if **inner == Conv::Same && matches!(plan.tables.sums[*sum].mapping, Mapping::Kind))
}

fn checked(conv: &Conv) -> bool {
    match conv {
        Conv::Narrow { .. } | Conv::Unwrap(_) | Conv::Skip(_) => true,
        Conv::Field { missing, .. } => *missing,
        Conv::Ctor { inner, .. }
        | Conv::Some(inner)
        | Conv::Image(inner)
        | Conv::Values(inner)
        | Conv::List(inner) => checked(inner),
        Conv::Tuple(items) => items.iter().any(checked),
        Conv::Record(fields) => fields.values().any(checked),
        Conv::Same | Conv::InPlace | Conv::NoneValue | Conv::Copy { .. } => false,
    }
}
