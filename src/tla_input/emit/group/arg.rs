use super::super::super::Place;
use super::super::super::ast::{Expr, Kind};
use super::super::super::scope::Global;
use super::super::super::types::Ty;
use super::super::expr::Mode;
use super::super::{Bind, Emitter, Env, lookup};
use std::collections::BTreeMap;

#[derive(Clone)]
pub(super) enum Atom<'m> {
    Bound(usize),
    Global(String),
    Num(i64),
    Bool(bool),
    Str(String),
    State(&'m Expr, Env<'m>),
    Other,
}

impl PartialEq for Atom<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Atom::Bound(a), Atom::Bound(b)) => a == b,
            (Atom::Global(a), Atom::Global(b)) | (Atom::Str(a), Atom::Str(b)) => a == b,
            (Atom::Num(a), Atom::Num(b)) => a == b,
            (Atom::Bool(a), Atom::Bool(b)) => a == b,
            (Atom::State(a, at), Atom::State(b, bt)) => {
                (std::ptr::eq(*a, *b) && !reads_env(a, at) && !reads_env(b, bt))
                    || matches!((&a.kind, &b.kind), (Kind::Name(x, xs), Kind::Name(y, ys))
                        if x == y && xs.is_empty() && ys.is_empty())
            }
            (Atom::Other, Atom::Other) => true,
            _ => false,
        }
    }
}

pub(super) struct Call<'m> {
    pub name: String,
    pub args: Vec<Atom<'m>>,
    pub binders: Vec<usize>,
}

#[derive(Default)]
pub(super) struct Binders<'m> {
    pub domains: Vec<Option<String>>,
    pub nonempty: Vec<bool>,
    pub constant: Vec<Option<&'m Expr>>,
    pub stated: Vec<String>,
}

pub(super) type Reason = Option<(Place, &'static str)>;

const PRIMED: &str = "fairness on an action whose argument reads the next state (census TMP4)";
const STOPS: &str = "fairness on an action whose argument can reach a place where TLC stops: Talia evaluates the argument at the call, TLC only where the action reads it (census TMP4)";
const UNPROVED: &str = "fairness on an action whose argument reads the state, where the type of the argument does not put each of its values in the set that Next takes it from (census TMP4)";

impl<'m> Emitter<'m> {
    pub(super) fn binder(
        &mut self,
        table: &mut Binders<'m>,
        domain: &'m Expr,
        env: &Env<'m>,
    ) -> usize {
        let text = self
            .ex(domain, env, Mode::Plain)
            .ok()
            .map(|text| text.0)
            .filter(|text| !text.contains('#'));
        table.domains.push(text);
        let constant = self.level_of(domain) == 0 && !mentions_bound(domain, env);
        table.nonempty.push(constant && self.nonempty_set(domain));
        table.constant.push(constant.then_some(domain));
        table.domains.len() - 1
    }

    pub(super) fn atom(&self, e: &'m Expr, env: &Env<'m>) -> Atom<'m> {
        match &e.kind {
            Kind::Num(n) => Atom::Num(*n),
            Kind::Bool(b) => Atom::Bool(*b),
            Kind::Str(s) => Atom::Str(s.clone()),
            Kind::Name(name, args) if args.is_empty() && lookup(env, name).is_some() => {
                match lookup(env, name) {
                    Some(Bind::Macro(value, defined)) => self.atom(value, defined),
                    Some(Bind::Name(text, _)) => text
                        .strip_prefix('#')
                        .and_then(|id| id.parse().ok())
                        .map_or(Atom::Other, Atom::Bound),
                    _ => Atom::Other,
                }
            }
            Kind::Name(name, args) if args.is_empty() => match self.model.global(name, &e.at) {
                Ok(Global::Const(..)) => Atom::Global(name.clone()),
                Ok(Global::Def(def)) if def.params.is_empty() && self.level_of(e) == 0 => {
                    Atom::Global(def.name.clone())
                }
                Ok(Global::Def(def)) if def.params.is_empty() => Atom::State(e, env.clone()),
                Ok(Global::Var(..)) => Atom::State(e, env.clone()),
                _ => Atom::Other,
            },
            _ if self.level_of(e) >= 1 || primed(e) => Atom::State(e, env.clone()),
            _ => Atom::Other,
        }
    }

    pub(super) fn matches(
        &mut self,
        call: &Call<'m>,
        next: &[Call<'m>],
        table: &Binders<'m>,
    ) -> Result<bool, Reason> {
        let mut reason = None;
        for candidate in next {
            if candidate.name != call.name || candidate.args.len() != call.args.len() {
                continue;
            }
            let mut assigned: BTreeMap<usize, usize> = BTreeMap::new();
            let mut fixed = Vec::new();
            let mut ok = true;
            for (wanted, given) in candidate.args.iter().zip(&call.args) {
                match (wanted, given) {
                    (Atom::Bound(n), Atom::Bound(f)) => {
                        let (Some(a), Some(b)) = (&table.domains[*n], &table.domains[*f]) else {
                            ok = false;
                            break;
                        };
                        if a != b || *assigned.entry(*n).or_insert(*f) != *f {
                            ok = false;
                            break;
                        }
                    }
                    (Atom::Bound(n), Atom::State(e, env)) => {
                        match self.state_in(e, env, table.constant[*n]) {
                            Ok(()) => fixed.push(*n),
                            Err(why) => {
                                reason = reason.or(Some(why));
                                ok = false;
                                break;
                            }
                        }
                    }
                    (Atom::Bound(_), _) | (Atom::Other, _) => {
                        ok = false;
                        break;
                    }
                    (wanted, given) if wanted != given => {
                        ok = false;
                        break;
                    }
                    _ => {}
                }
            }
            ok = ok
                && fixed.iter().all(|n| {
                    !assigned.contains_key(n)
                        && candidate
                            .args
                            .iter()
                            .filter(|arg| **arg == Atom::Bound(*n))
                            .count()
                            == 1
                });
            if ok
                && candidate.binders.iter().all(|binder| {
                    assigned.contains_key(binder)
                        || fixed.contains(binder)
                        || table.nonempty[*binder]
                })
            {
                return Ok(!fixed.is_empty());
            }
        }
        Err(reason)
    }

    fn state_in(
        &mut self,
        e: &'m Expr,
        env: &Env<'m>,
        domain: Option<&'m Expr>,
    ) -> Result<(), (Place, &'static str)> {
        if self.level_of(e) >= 2 || primed(e) {
            return Err((e.at.clone(), PRIMED));
        }
        let text = self.ex(e, env, Mode::Plain).map(|text| text.0);
        if matches!(&text, Ok(text) if text.contains("unreachable(")) || self.may_stop_in(e, env) {
            return Err((e.at.clone(), STOPS));
        }
        let unproved = || Err((e.at.clone(), UNPROVED));
        let Some(domain) = domain else {
            return unproved();
        };
        let domain = self.expand(domain);
        let proved = match (self.ty_of(e), &domain.kind) {
            (Ty::Set(element), Kind::Unary(op, set)) if op == "SUBSET" => {
                self.enum_within(&element, set)
            }
            (ty @ Ty::Enum(_), _) => self.enum_within(&ty, domain),
            (Ty::Bool, Kind::Name(name, args)) => name == "BOOLEAN" && args.is_empty(),
            _ => false,
        };
        if proved { Ok(()) } else { unproved() }
    }

    fn enum_within(&self, ty: &Ty, set: &'m Expr) -> bool {
        let Ty::Enum(index) = ty else {
            return false;
        };
        let Some(values) = self.model_values(set, 0) else {
            return false;
        };
        self.inf.enums[self.inf.u.enum_root(*index)]
            .members
            .iter()
            .all(|member| values.contains(member))
    }
}

fn primed(e: &Expr) -> bool {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if matches!(e.kind, Kind::Prime(_)) {
            return true;
        }
        stack.extend(super::super::stmt::children(e));
    }
    false
}

fn reads_env(e: &Expr, env: &Env<'_>) -> bool {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if let Kind::Name(name, _) | Kind::OpArg(name) = &e.kind
            && lookup(env, name).is_some()
        {
            return true;
        }
        stack.extend(super::super::stmt::children(e));
    }
    false
}

pub(super) fn mentions_bound(e: &Expr, env: &Env<'_>) -> bool {
    let mut stack = vec![e];
    while let Some(e) = stack.pop() {
        if let Kind::Name(name, _) = &e.kind
            && matches!(lookup(env, name), Some(Bind::Name(text, _)) if text.starts_with('#'))
        {
            return true;
        }
        stack.extend(super::super::stmt::children(e));
    }
    false
}
