use super::super::ast::{Binder, Expr, Pattern};
use super::super::types::Ty;
use super::super::{Place, Refusal};
use super::expr::{ATOM, Mode, Text, wrap};
use super::{Bind, Emitter, Env, R, bind};

impl<'m> Emitter<'m> {
    pub(super) fn native(
        &mut self,
        name: &str,
        args: &'m [Expr],
        mut parts: Vec<Text>,
        at: &Place,
    ) -> R<Text> {
        let mut take = || wrap(parts.remove(0), ATOM);
        Ok(match name {
            "§IsPrefix" => (format!("list.is_prefix({}, {})", take(), take()), ATOM),
            "§IsStrictPrefix" => (
                format!("list.is_strict_prefix({}, {})", take(), take()),
                ATOM,
            ),
            "§RemoveAt" => {
                let (list, index) = (take(), take());
                (
                    format!(
                        "if {index} == 0 || {index} == length({list}) + 1 {{ {list} }} else {{ list.remove_at({list}, {index} - 1) }}"
                    ),
                    0,
                )
            }
            "§ToSet" => (format!("list.to_set({})", take()), ATOM),
            "§SeqOf" => {
                let (values, bound) = (take(), take());
                (
                    format!(
                        "if {bound} < 0 {{ {{l in list.bounded({values}, 0) | False}} }} else {{ list.bounded({values}, {bound}) }}"
                    ),
                    0,
                )
            }
            "§LongestCommonPrefix" => (format!("list.longest_common_prefix({})", take()), ATOM),
            "§Max" => (format!("set.max({})", take()), ATOM),
            "§Min" => (format!("set.min({})", take()), ATOM),
            "§Range" => {
                let f = take();
                match self.ty_of(&args[0]) {
                    Ty::Seq(_) => (format!("list.to_set({f})"), ATOM),
                    _ => {
                        let key = self.names.value("k", &self.scope);
                        (format!("{{{f}[{key}] for {key} in {f}.keys}}"), ATOM)
                    }
                }
            }
            "§SumOn" | "§Sum" => {
                if let Ty::Seq(_) = self.ty_of(&args[0]) {
                    return Err(super::super::Refusal::unsupported(
                        at.clone(),
                        "a sum of a sequence by FoldFunction or SumFunction (the text needs operator arguments, census OP3)",
                    ));
                }
                let f = take();
                let keys = if name == "§SumOn" {
                    take()
                } else {
                    format!("{f}.keys")
                };
                let base = parts.remove(0);
                let sum = format!("map.sum_on({f}, {keys})");
                if base.0 == "0" {
                    (sum, ATOM)
                } else {
                    (format!("{} + {sum}", wrap(base, 8)), 8)
                }
            }
            other => unreachable!("a native form of the table: {other}"),
        })
    }
}

impl<'m> Emitter<'m> {
    pub(super) fn tlc_function(
        &mut self,
        op: &str,
        a: &'m Expr,
        b: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let maps = [a, b]
            .iter()
            .all(|side| matches!(self.ty_of(side), Ty::Map(..)));
        if op == "@@" && !maps {
            return Err(Refusal::unsupported(
                a.at.clone(),
                "the TLC operator @@ on a sequence, a tuple or a record (the import joins two functions of one key type only)",
            ));
        }
        let left = self.ex(a, env, mode)?;
        let right = self.ex(b, env, mode)?;
        if op == ":>" {
            return Ok((
                format!("{{{}: {}}}", wrap(left, ATOM), wrap(right, 1)),
                ATOM,
            ));
        }
        let (f, g) = (wrap(left, ATOM), wrap(right, ATOM));
        let k = self.names.value("k", &self.scope);
        Ok((
            format!(
                "{{{k} in {f}.keys union {g}.keys |-> if {k} in {f}.keys {{ {f}[{k}] }} else {{ {g}[{k}] }}}}"
            ),
            ATOM,
        ))
    }

    pub(super) fn filter_membership(
        &mut self,
        element: Text,
        binder: &'m Binder,
        predicate: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let (Pattern::Name(name), Some(domain)) = (&binder.pattern, binder.domain.as_ref()) else {
            return Err(Refusal::unsupported(
                binder.at.clone(),
                "membership in a set filter with a tuple binder over an infinite set (census SET10)",
            ));
        };
        let bound = self.names.value(name, &self.scope);
        let inner = bind(env, name, Bind::Name(bound.clone(), Vec::new()));
        let test = self.membership((bound.clone(), ATOM), domain, env, mode)?;
        self.scope.push(bound.clone());
        let holds = self.ex(predicate, &inner, mode);
        self.scope.pop();
        Ok((
            format!(
                "any {bound} in {{{}}} {{ {} && {} }}",
                element.0,
                wrap(test, 5),
                wrap(holds?, 5)
            ),
            0,
        ))
    }
}
