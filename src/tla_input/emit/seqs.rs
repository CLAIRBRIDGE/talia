use super::super::ast::{Binder, Expr, Kind, Pattern};
use super::super::types::Ty;
use super::super::{Place, Refusal};
use super::expr::{ATOM, Mode, Text, wrap};
use super::{Bind, Emitter, Env, R, bind};

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

fn upper(domain: &Expr) -> Option<&Expr> {
    match &domain.kind {
        Kind::Binary(op, low, high) if op == ".." && matches!(low.kind, Kind::Num(1)) => Some(high),
        _ => None,
    }
}

impl<'m> Emitter<'m> {
    pub(super) fn sequence_function(
        &mut self,
        binders: &'m [Binder],
        body: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
        at: &Place,
    ) -> R<Text> {
        let [binder] = binders else {
            return refuse(at, "a function of several arguments used as a sequence");
        };
        let (Pattern::Name(name), Some(domain)) = (&binder.pattern, &binder.domain) else {
            return refuse(at, "a function used as a sequence with a tuple binder");
        };
        let Some(high) = upper(domain) else {
            return refuse(
                at,
                "a function used as a sequence whose domain is not written 1..n",
            );
        };
        let high = self.ex(high, env, mode)?;
        let bound = self.names.value(name, &self.scope);
        self.scope.push(bound.clone());
        let inner = bind(env, name, Bind::Name(bound.clone(), Vec::new()));
        let value = self.ex(body, &inner, mode);
        self.scope.pop();
        Ok((
            format!(
                "[{} for {bound} in set.to_list(1 .. {})]",
                value?.0,
                wrap(high, 6)
            ),
            ATOM,
        ))
    }

    pub(super) fn sequence_set(
        &mut self,
        domain: &'m Expr,
        range: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
        at: &Place,
    ) -> R<Text> {
        let Some(high) = upper(domain) else {
            return refuse(
                at,
                "[S -> T] used as a set of sequences where S is not written 1..n",
            );
        };
        let high = wrap(self.ex(high, env, mode)?, ATOM);
        let range = self.ex(range, env, mode)?;
        let list = self.names.value("l", &self.scope);
        Ok((
            format!(
                "{{{list} for {list} in list.bounded({}, {high}) | length({list}) == {high}}}",
                range.0
            ),
            ATOM,
        ))
    }

    pub(super) fn sequence_membership(
        &mut self,
        element: Text,
        domain: &'m Expr,
        range: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
        at: &Place,
    ) -> R<Text> {
        let Some(high) = upper(domain) else {
            return refuse(
                at,
                "s \\in [S -> T] for a sequence s where S is not written 1..n",
            );
        };
        let high = self.ex(high, env, mode)?;
        let list = wrap(element, ATOM);
        let item = self.names.value("x", &self.scope);
        self.scope.push(item.clone());
        let test = self.membership((item.clone(), ATOM), range, env, mode);
        self.scope.pop();
        Ok((
            format!(
                "length({list}) == {} && all {item} in list.to_set({list}) {{ {} }}",
                wrap(high, 6),
                test?.0
            ),
            4,
        ))
    }

    pub(super) fn is_sequence(&self, e: &Expr) -> bool {
        matches!(self.ty_of(e), Ty::Seq(_))
    }
}
