use super::super::Refusal;
use super::super::ast::{Expr, Kind};
use super::super::names::snake;
use super::super::types::Ty;
use super::expr::{ATOM, Mode, Text, string_literal, unreachable_at};
use super::{Emitter, Env, R};

impl<'m> Emitter<'m> {
    pub(super) fn tag_record(
        &mut self,
        sum: usize,
        ctor: usize,
        e: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let Kind::Record(fields) = &e.kind else {
            return Err(Refusal::internal(
                e.at.clone(),
                "a constructor by tag of a value that is not a record literal",
            ));
        };
        let (name, payload) = self.inf.sums[sum].ctors[ctor].clone();
        let Ty::Record(declared) = payload else {
            return Err(Refusal::internal(
                e.at.clone(),
                "a constructor by tag without fields",
            ));
        };
        if declared.is_empty() {
            return Ok((name, ATOM));
        }
        let mut parts = Vec::new();
        for (field, value) in fields {
            if declared.contains_key(field) {
                let value = self.ex(value, env, mode)?.0;
                parts.push(format!("{}: {value}", snake(field)));
            }
        }
        Ok((format!("{name}({})", parts.join(", ")), ATOM))
    }

    pub(super) fn tag_field_read(
        &mut self,
        sum: usize,
        e: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let Kind::Field(record, field) = &e.kind else {
            return Err(Refusal::internal(
                e.at.clone(),
                "a tag read that is not a field read",
            ));
        };
        let value = super::expr::wrap(self.ex(record, env, mode)?, ATOM);
        let sum_ty = self.inf.sums[sum].clone();
        let Some((tag, tags)) = &sum_ty.tag else {
            return Err(Refusal::internal(
                e.at.clone(),
                "a tag read of a sum that is not by tag",
            ));
        };
        let bound = self.names.value("v", &self.scope);
        let mut text = unreachable_at(&e.at, &format!("the record has no field {field}"));
        for ((ctor, payload), tag_value) in sum_ty.ctors.iter().zip(tags).rev() {
            let Ty::Record(fields) = payload else {
                return Err(Refusal::internal(
                    e.at.clone(),
                    "a constructor by tag without fields",
                ));
            };
            let pattern = if fields.is_empty() {
                ctor.clone()
            } else {
                format!("{ctor}(..)")
            };
            let arm = if !tag.is_empty() && field == tag {
                string_literal(tag_value)
            } else if fields.contains_key(field) {
                let rest = if fields.len() > 1 { ", .." } else { "" };
                format!(
                    "pick {{{bound} for {ctor}({}: {bound}{rest}) in {{{value}}}}}",
                    snake(field)
                )
            } else {
                unreachable_at(&e.at, &format!("the record has no field {field}"))
            };
            text = format!(
                "if (any {pattern} in {{{value}}} {{ True }}) {{ {arm} }} else {{ {text} }}"
            );
        }
        Ok((text, 0))
    }
}
