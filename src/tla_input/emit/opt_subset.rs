use super::super::Refusal;
use super::super::ast::{Expr, Kind};
use super::super::infer_opt::Coerce;
use super::super::types::Ty;
use super::expr::{ATOM, Mode, Text, unreachable_at, wrap};
use super::{Emitter, Env, R};

const REFUSED: &str = "an Option value whose payload holds sets, tested against a set of a form that the import does not list (TLC stops on the model value of none in a SUBSET value, and a value of this form can be one)";

enum Form<'m> {
    Subset,
    NoneOr(&'m Expr, Env<'m>),
    Plain,
}

impl<'m> Emitter<'m> {
    pub(super) fn subset_membership(
        &mut self,
        element: &Text,
        set: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Option<Text>> {
        if !self.opt_set_context(set) {
            return Ok(None);
        }
        match self.opt_set_form(set, env)? {
            Form::Plain => Ok(None),
            Form::NoneOr(other, inner) => {
                let test = self.membership(element.clone(), other, &inner, mode)?;
                Ok(Some((
                    format!("{} == None || {}", wrap(element.clone(), 6), wrap(test, 4)),
                    3,
                )))
            }
            Form::Subset => self.subset_stop(element, set, env, mode).map(Some),
        }
    }

    fn opt_set_context(&self, set: &'m Expr) -> bool {
        let coerce = self.inf.coerce.get(&(set as *const Expr));
        match (coerce, self.ty_of(set)) {
            (Some(Coerce::SomeSet), Ty::Set(payload)) => has_set(&payload),
            (Some(_), _) => false,
            (None, Ty::Set(item)) if has_opt_set(&item) => true,
            (None, _) => match &set.kind {
                Kind::Binary(op, a, b) if op == "\\cup" => {
                    (self.none_literal(a) || self.none_literal(b))
                        && (self.opt_set_context(a) || self.opt_set_context(b))
                }
                _ => false,
            },
        }
    }

    fn opt_set_form(&self, set: &'m Expr, env: &Env<'m>) -> R<Form<'m>> {
        let some_set = self.inf.coerce.get(&(set as *const Expr)) == Some(&Coerce::SomeSet);
        let mut leaf: (&'m Expr, Env<'m>) = (set, env.clone());
        for _ in 0..64 {
            match self.set_body(leaf.0, &leaf.1) {
                Some(next) => leaf = next,
                None => break,
            }
        }
        let (body, inner) = leaf;
        match &body.kind {
            Kind::Unary(op, _) if op == "SUBSET" && some_set => Ok(Form::Subset),
            Kind::SetEnum(_) if self.closed_literal(body, 0) => Ok(Form::Plain),
            Kind::Binary(op, a, b) if op == "\\cup" && !some_set => {
                for (literal, other) in [(a, b), (b, a)] {
                    if self.none_literal(literal) {
                        self.opt_set_form(other, &inner)?;
                        return Ok(Form::NoneOr(other, inner));
                    }
                }
                Err(Refusal::unsupported(set.at.clone(), REFUSED))
            }
            Kind::FnSet(..) | Kind::RecordSet(_) if !some_set && std::ptr::eq(body, set) => {
                Ok(Form::Plain)
            }
            Kind::Name(name, args)
                if !some_set
                    && std::ptr::eq(body, set)
                    && args.len() == 1
                    && self.model.table_op(name, &body.at) == Some("Seq") =>
            {
                Ok(Form::Plain)
            }
            _ => Err(Refusal::unsupported(set.at.clone(), REFUSED)),
        }
    }

    fn subset_stop(&mut self, element: &Text, set: &'m Expr, env: &Env<'m>, mode: Mode) -> R<Text> {
        let Ty::Set(payload) = self.ty_of(set) else {
            return Err(Refusal::internal(set.at.clone(), "a set of payload values"));
        };
        let default = self.default_value(&payload, &set.at)?;
        let value = wrap(element.clone(), ATOM);
        let key = set as *const Expr;
        let coerce = self.inf.coerce.remove(&key);
        let test = self.membership((format!("({value} ?? {default})"), ATOM), set, env, mode);
        if let Some(coerce) = coerce {
            self.inf.coerce.insert(key, coerce);
        }
        let stop = unreachable_at(
            &set.at,
            "the none value is tested for membership in a SUBSET set (TLC stops there)",
        );
        Ok((
            format!("if {value} != None {{ {} }} else {{ {stop} }}", test?.0),
            0,
        ))
    }

    fn none_literal(&self, e: &Expr) -> bool {
        matches!(&e.kind, Kind::SetEnum(items) if !items.is_empty()
            && items.iter().all(|item| self.inf.coerce.get(&(item as *const Expr)) == Some(&Coerce::None)))
    }

    fn closed_literal(&self, e: &Expr, depth: usize) -> bool {
        let Kind::SetEnum(items) = &e.kind else {
            return false;
        };
        depth < 16
            && items.iter().all(|item| {
                self.inf.coerce.get(&(item as *const Expr)) == Some(&Coerce::None)
                    || !has_set(&self.ty_of(item))
                    || self.closed_literal(item, depth + 1)
            })
    }
}

fn has_set(ty: &Ty) -> bool {
    match ty {
        Ty::Set(_) | Ty::Var(_) => true,
        Ty::Opt(inner) | Ty::Seq(inner) => has_set(inner),
        Ty::Map(key, value) => has_set(key) || has_set(value),
        Ty::Tuple(items) => items.iter().any(has_set),
        Ty::Record(fields) => fields.values().any(has_set),
        _ => false,
    }
}

fn has_opt_set(ty: &Ty) -> bool {
    match ty {
        Ty::Opt(inner) => has_set(inner),
        Ty::Set(inner) | Ty::Seq(inner) => has_opt_set(inner),
        Ty::Map(key, value) => has_opt_set(key) || has_opt_set(value),
        Ty::Tuple(items) => items.iter().any(has_opt_set),
        Ty::Record(fields) => fields.values().any(has_opt_set),
        _ => false,
    }
}
