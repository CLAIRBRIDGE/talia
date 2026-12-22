use super::super::Refusal;
use super::super::ast::Expr;
use super::super::infer_opt::Coerce;
use super::super::types::Ty;
use super::expr::{ATOM, Mode, Text, unblock, unreachable_at};
use super::{Emitter, Env, R};

#[path = "plan_conv.rs"]
mod plan_conv;

impl<'m> Emitter<'m> {
    pub(super) fn coerced(
        &mut self,
        coerce: Coerce,
        e: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        Ok(match coerce {
            Coerce::None => ("None".into(), ATOM),
            Coerce::Some => (format!("Some({})", self.ex_plain(e, env, mode)?.0), ATOM),
            Coerce::KeyOrSkip => {
                return Err(Refusal::internal(
                    e.at.clone(),
                    "an Option key of an EXCEPT read outside the EXCEPT",
                ));
            }
            Coerce::Unwrap(what) => {
                let value = super::expr::wrap(self.ex_plain(e, env, mode)?, ATOM);
                let Ty::Opt(payload) = self.ty_of(e) else {
                    return Err(Refusal::unsupported(
                        e.at.clone(),
                        "a checked unwrap of a value that is not an Option",
                    ));
                };
                let default = self.default_value(&payload, &e.at)?;
                let stop = unreachable_at(&e.at, &format!("the none value is read as {what}"));
                (
                    format!("if {value} != None {{ {value} ?? {default} }} else {{ {stop} }}"),
                    0,
                )
            }
            Coerce::Ctor(sum, ctor) => {
                let name = self.inf.sums[sum].ctors[ctor].0.clone();
                (format!("{name}({})", self.ex_plain(e, env, mode)?.0), ATOM)
            }
            Coerce::CtorSet(sum, ctor) => {
                let name = self.inf.sums[sum].ctors[ctor].0.clone();
                let set = self.ex_plain(e, env, mode)?;
                let bound = self.names.value("v", &self.scope);
                (
                    format!(
                        "{{{name}({bound}) for {bound} in {}}}",
                        super::expr::wrap(set, ATOM)
                    ),
                    ATOM,
                )
            }
            Coerce::SumRead(sum, ctor) => {
                let name = self.inf.sums[sum].ctors[ctor].0.clone();
                let value = self.ex_plain(e, env, mode)?.0;
                let bound = self.names.value("v", &self.scope);
                let stop = unreachable_at(&e.at, "the value is read as an integer");
                (
                    format!(
                        "if (any {name}(..) in {{{value}}} {{ True }}) {{ pick {{{bound} for {name}(value: {bound}) in {{{value}}}}} }} else {{ {stop} }}"
                    ),
                    0,
                )
            }
            Coerce::TagRecord(sum, ctor) => self.tag_record(sum, ctor, e, env, mode)?,
            Coerce::Plan => self.plan_text(e, env, mode)?,
            Coerce::TagField(sum, _) => self.tag_field_read(sum, e, env, mode)?,
            Coerce::SomeSet => {
                let set = self.ex_plain(e, env, mode)?;
                let bound = self.names.value("v", &self.scope);
                (
                    format!(
                        "{{{} for {bound} in {}}}",
                        unblock(format!("Some({bound})")),
                        super::expr::wrap(set, ATOM)
                    ),
                    ATOM,
                )
            }
        })
    }

    pub(super) fn option_membership(
        &mut self,
        element: Text,
        set: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let Ty::Set(payload) = self.ty_of(set) else {
            return Err(Refusal::internal(set.at.clone(), "a set of payload values"));
        };
        let default = self.default_value(&payload, &set.at)?;
        let value = super::expr::wrap(element, ATOM);
        let key = set as *const Expr;
        let coerce = self.inf.coerce.remove(&key);
        let test = self.membership((format!("({value} ?? {default})"), ATOM), set, env, mode);
        if let Some(coerce) = coerce {
            self.inf.coerce.insert(key, coerce);
        }
        Ok((
            format!("{value} != None && {}", super::expr::wrap(test?, 5)),
            4,
        ))
    }

    pub(super) fn note_rule_tr1(&mut self) -> R<()> {
        for item in &self.model.tr1 {
            let index = self
                .model
                .variables
                .iter()
                .position(|(known, _)| *known == item.var)
                .expect("a VARIABLE of the model");
            let ty = self.ty_text(&self.inf.vars[index].clone(), &item.at)?;
            self.out.notes.push(format!(
                "{}: {} has the type {ty}, with {} as None (rule TR1, from the type invariant {}). To keep it or to choose another type, write \\* @talia: ... above {} and \\* @talia none above {}, or the lines in {}.types",
                item.at, item.var, item.none, item.invariant, item.var, item.none, self.model.module
            ));
        }
        Ok(())
    }

    pub(super) fn name_rule_tr2(&mut self) -> R<()> {
        for sum in self.inf.sums.clone() {
            let Some((def, at)) = &sum.tr2 else {
                continue;
            };
            let names = std::iter::once(&sum.name).chain(sum.ctors.iter().map(|(ctor, _)| ctor));
            for name in names {
                if !self.names.constructor(name) {
                    return Err(Refusal::unsupported(
                        at.clone(),
                        &format!(
                            "rule TR2 makes the type {} for the definition {def}, and its name {name} is already {}; write the type of {def} with other names in a @talia annotation or in {}.types",
                            sum.name,
                            self.holder_of(name),
                            self.model.module
                        ),
                    ));
                }
            }
            let mut parts = Vec::new();
            for (ctor, payload) in &sum.ctors {
                parts.push(format!("{ctor}({})", self.ty_text(payload, at)?));
            }
            self.out.notes.push(format!(
                "{at}: {def} has the type Set({}), with type {} = {} by kind (rule TR2, the type name before each part name). To choose other names, write the type in a @talia annotation or in {}.types",
                sum.name,
                sum.name,
                parts.join(" | "),
                self.model.module
            ));
        }
        Ok(())
    }

    fn holder_of(&self, name: &str) -> String {
        for (index, enumeration) in self.inf.enums.iter().enumerate() {
            let at = self
                .model
                .constants
                .iter()
                .find(|(constant, _, _)| *constant == enumeration.name)
                .map(|(_, _, at)| at.to_string())
                .unwrap_or_else(|| self.model.root_place.to_string());
            if self
                .enum_names
                .get(index)
                .is_some_and(|known| known == name)
            {
                return format!(
                    "the type of the model values of {} ({at})",
                    enumeration.name
                );
            }
            if let Some(member) = enumeration
                .members
                .iter()
                .find(|member| self.ctor.get(*member).is_some_and(|ctor| ctor == name))
            {
                return format!(
                    "the constructor of the model value {member} of {} ({at})",
                    enumeration.name
                );
            }
        }
        for other in &self.inf.sums {
            if other.name == name || other.ctors.iter().any(|(ctor, _)| ctor == name) {
                let at = match &other.tr2 {
                    Some((_, at)) => at.to_string(),
                    None => self.model.root_place.to_string(),
                };
                return format!("a name of the type {} ({at})", other.name);
            }
        }
        "a type name of the import".into()
    }

    pub(super) fn enum_and_sum_types(&self) -> R<String> {
        let mut text = String::new();
        for (index, enumeration) in self.inf.enums.iter().enumerate() {
            if self.inf.u.enum_root(index) != index {
                continue;
            }
            text.push_str(&format!("type {} {{\n", self.enum_names[index]));
            for member in &enumeration.members {
                text.push_str(&format!("  {}\n", self.ctor[member]));
            }
            text.push_str("}\n\n");
        }
        for sum in &self.inf.sums {
            text.push_str(&format!("type {} {{\n", sum.name));
            for (ctor, payload) in &sum.ctors {
                match (&sum.tag, payload) {
                    (_, Ty::Record(fields)) if fields.is_empty() => {
                        text.push_str(&format!("  {ctor}\n"));
                    }
                    (Some(_), Ty::Record(fields)) => {
                        let mut parts = Vec::new();
                        for (field, ty) in fields {
                            let ty = self.ty_text(ty, &self.model.root_place)?;
                            parts.push(format!("{}: {ty}", super::super::names::snake(field)));
                        }
                        text.push_str(&format!("  {ctor}({})\n", parts.join(", ")));
                    }
                    _ => text.push_str(&format!(
                        "  {ctor}(value: {})\n",
                        self.ty_text(payload, &self.model.root_place)?
                    )),
                }
            }
            text.push_str("}\n\n");
        }
        Ok(text)
    }
}

impl<'m> Emitter<'m> {
    pub(super) fn cast_text(&mut self, e: &'m Expr, env: &Env<'m>, mode: Mode) -> R<Text> {
        let node = e as *const Expr;
        let coerce = self
            .inf
            .cast_coerce
            .remove(&node)
            .expect("a cast conversion");
        let output = self
            .inf
            .cast_input
            .get(&node)
            .cloned()
            .and_then(|input| self.inf.node.insert(node, input));
        let text = self.coerced(coerce, e, env, mode);
        if let Some(output) = output {
            self.inf.node.insert(node, output);
        }
        self.inf.cast_coerce.insert(node, coerce);
        text
    }
}

impl Emitter<'_> {
    pub(super) fn checked_read(&self, e: &Expr) -> bool {
        self.inf
            .coerce
            .get(&(e as *const Expr))
            .into_iter()
            .chain(self.inf.cast_coerce.get(&(e as *const Expr)))
            .any(|coerce| {
                matches!(
                    coerce,
                    Coerce::Unwrap(_) | Coerce::SumRead(..) | Coerce::TagField(_, true)
                ) || (*coerce == Coerce::Plan && self.plan_checked(e))
            })
    }
}
