use super::super::ast::{Binder, Def, DefBody, Expr, Kind, Pattern};
use super::super::types::Ty;
use super::super::{Place, Refusal};
use super::expr::Mode;
use super::stmt::children;
use super::{Bind, Emitter, Env, R, bind};
use std::collections::BTreeSet;

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

const REST: &str = "\u{1}rest\u{1}";

fn is_name(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, Kind::Name(found, args) if found == name && args.is_empty())
}

fn identifiers(text: &str) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    let mut word = String::new();
    let mut after_dot = false;
    for c in text.chars().chain(std::iter::once(' ')) {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        if !word.is_empty() && !after_dot {
            found.insert(std::mem::take(&mut word));
        }
        word.clear();
        after_dot = c == '.';
    }
    found
}

fn rename(text: &str, from: &str, to: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    let mut after_dot = false;
    for c in text.chars().chain(std::iter::once('\0')) {
        if c.is_ascii_alphanumeric() || c == '_' {
            word.push(c);
            continue;
        }
        if word == from && !after_dot {
            out.push_str(to);
        } else {
            out.push_str(&word);
        }
        word.clear();
        after_dot = c == '.';
        if c != '\0' {
            out.push(c);
        }
    }
    out
}

fn bound_below(e: &Expr, name: &str, param: &str) -> bool {
    let below = |binder: &Binder| {
        matches!(&binder.pattern, Pattern::Name(bound) if bound == name)
            && binder.domain.as_ref().is_some_and(|domain| {
                matches!(&domain.kind, Kind::Binary(op, _, high) if op == ".."
                    && matches!(&high.kind, Kind::Binary(minus, left, right) if minus == "-"
                        && is_name(left, param)
                        && matches!(right.kind, Kind::Num(k) if k >= 1)))
            })
    };
    let here = match &e.kind {
        Kind::Quant(_, binders, _) | Kind::SetMap(_, binders) | Kind::FnCons(binders, _) => {
            binders.iter().any(below)
        }
        Kind::SetFilter(binder, _) => below(binder),
        _ => false,
    };
    here || children(e)
        .into_iter()
        .any(|child| bound_below(child, name, param))
}

fn ranged_call(e: &Expr, f: &str, param: &str, body: &Expr) -> bool {
    if let Kind::Apply(target, args) = &e.kind
        && is_name(target, f)
        && let [arg] = args.as_slice()
        && let Kind::Name(bound, none) = &arg.kind
        && none.is_empty()
        && bound_below(body, bound, param)
    {
        return true;
    }
    children(e)
        .into_iter()
        .any(|child| ranged_call(child, f, param, body))
}

#[derive(Clone, Copy, PartialEq)]
enum Member {
    Seen,
    Chosen,
    Other,
}

type Plain<'a> = &'a dyn Fn(&Expr) -> bool;

type Scope<'e> = Vec<(&'e str, Member)>;

fn lookup(scope: &Scope<'_>, name: &str) -> Option<Member> {
    scope
        .iter()
        .rev()
        .find(|(bound, _)| *bound == name)
        .map(|(_, member)| *member)
}

fn is_param(e: &Expr, param: &str, scope: &Scope<'_>) -> bool {
    is_name(e, param) && lookup(scope, param).is_none()
}

fn chosen(e: &Expr, param: &str, scope: &Scope<'_>, plain: Plain<'_>) -> Member {
    match &e.kind {
        Kind::Choose(binder, _)
            if matches!(binder.pattern, Pattern::Name(_))
                && binder
                    .domain
                    .as_ref()
                    .is_some_and(|d| is_param(d, param, scope)) =>
        {
            if plain(e) {
                Member::Seen
            } else {
                Member::Chosen
            }
        }
        _ => Member::Other,
    }
}

fn bound_names<'e>(e: &'e Expr, param: &str, scope: &Scope<'e>, plain: Plain<'_>) -> Scope<'e> {
    let mut names = Vec::new();
    let binder = |binder: &'e Binder, names: &mut Scope<'e>| match &binder.pattern {
        Pattern::Name(bound) => {
            let over = binder
                .domain
                .as_ref()
                .is_some_and(|d| is_param(d, param, scope));
            names.push((
                bound.as_str(),
                if over { Member::Seen } else { Member::Other },
            ));
        }
        Pattern::Tuple(items) => {
            names.extend(items.iter().map(|item| (item.as_str(), Member::Other)))
        }
    };
    match &e.kind {
        Kind::Quant(_, binders, _) | Kind::SetMap(_, binders) | Kind::FnCons(binders, _) => {
            binders.iter().for_each(|b| binder(b, &mut names));
        }
        Kind::SetFilter(b, _) | Kind::Choose(b, _) => binder(b, &mut names),
        Kind::Let(defs, _) => {
            for def in defs {
                let member = match &def.body {
                    DefBody::Expr(value) if def.params.is_empty() => {
                        chosen(value, param, scope, plain)
                    }
                    _ => Member::Other,
                };
                names.push((def.name.as_str(), member));
                names.extend(
                    def.params
                        .iter()
                        .map(|(name, _)| (name.as_str(), Member::Other)),
                );
                if let DefBody::Function(binders, _) = &def.body {
                    binders.iter().for_each(|b| binder(b, &mut names));
                }
            }
        }
        Kind::Lambda(params, _) => {
            names.extend(params.iter().map(|name| (name.as_str(), Member::Other)))
        }
        _ => {}
    }
    names
}

fn shrinks(arg: &Expr, param: &str, body: &Expr, scope: &Scope<'_>, plain: Plain<'_>) -> Member {
    let seen = |yes: bool| if yes { Member::Seen } else { Member::Other };
    match &arg.kind {
        Kind::Binary(op, left, right) if op == "-" && is_param(left, param, scope) => {
            seen(matches!(right.kind, Kind::Num(k) if k > 0))
        }
        Kind::Name(name, items)
            if super::super::table_keys::spells(name, "Tail") && items.len() == 1 =>
        {
            seen(is_param(&items[0], param, scope))
        }
        Kind::Name(bound, none) if none.is_empty() => seen(bound_below(body, bound, param)),
        Kind::Binary(op, left, right) if op == "\\" && is_param(left, param, scope) => {
            match &right.kind {
                Kind::SetEnum(items) if items.len() == 1 => match &items[0].kind {
                    Kind::Choose(..) => chosen(&items[0], param, scope, plain),
                    Kind::Name(name, none) if none.is_empty() => {
                        lookup(scope, name).unwrap_or(Member::Other)
                    }
                    _ => Member::Other,
                },
                _ => Member::Other,
            }
        }
        _ => Member::Other,
    }
}

fn shrink_proof<'e>(
    e: &'e Expr,
    f: &str,
    (param, body): (&str, &Expr),
    scope: &mut Scope<'e>,
    plain: Plain<'_>,
) -> Result<bool, Place> {
    let mut sized = false;
    if let Kind::Apply(target, args) = &e.kind
        && is_name(target, f)
    {
        match args.as_slice() {
            [arg] => match shrinks(arg, param, body, scope, plain) {
                Member::Seen => {}
                Member::Chosen => sized = true,
                Member::Other => return Err(e.at.clone()),
            },
            _ => return Err(e.at.clone()),
        }
    }
    let names = bound_names(e, param, scope, plain);
    let pushed = names.len();
    scope.extend(names);
    let mut result = Ok(());
    for child in children(e) {
        match shrink_proof(child, f, (param, body), scope, plain) {
            Ok(more) => sized |= more,
            Err(at) => {
                result = Err(at);
                break;
            }
        }
    }
    scope.truncate(scope.len() - pushed);
    result.map(|()| sized)
}

impl<'m> Emitter<'m> {
    pub(super) fn lift(&mut self, def: &'m Def, env: &Env<'m>, mode: Mode) -> R<Env<'m>> {
        let DefBody::Function(binders, body) = &def.body else {
            unreachable!("a function definition")
        };
        if mode.primed() || matches!(mode, Mode::Init(_)) {
            return refuse(
                &def.at,
                "a recursive function definition in Init or after a prime (census OP8)",
            );
        }
        let [binder] = binders.as_slice() else {
            return refuse(
                &def.at,
                "a recursive function definition of several arguments (census OP8)",
            );
        };
        let (Pattern::Name(param), Some(domain)) = (&binder.pattern, &binder.domain) else {
            return refuse(
                &def.at,
                "a recursive function definition with a tuple binder (census OP8)",
            );
        };
        if self.special_set(domain, env) {
            return refuse(
                &domain.at,
                "Nat, Int, Seq(S), STRING or [S -> T] as a domain (census SET12, FUN4)",
            );
        }
        let plain = |e: &Expr| {
            let ty = self.ty_of(e);
            matches!(&e.kind, Kind::Choose(_, test) if matches!(test.kind, Kind::Bool(true)))
                && (matches!(ty, Ty::Int | Ty::Bool) || super::choose::by_value(&ty))
        };
        let proof = shrink_proof(body, &def.name, (param, body), &mut Vec::new(), &plain);
        let sized = match proof {
            Ok(sized) => sized,
            Err(at) => {
                return refuse(
                    &at,
                    "a recursive call that does not visibly shrink a parameter (Talia needs p - k, Tail(p), or p \\ {x} with x bound in p or chosen from p by CHOOSE; census OP6, OP8)",
                );
            }
        };
        let Ty::Set(key_ty) = self.ty_of(domain) else {
            return refuse(&domain.at, "a function domain that is not a set");
        };
        let key_ty = self.ty_text(&key_ty, &def.at)?;
        let measured = ranged_call(body, &def.name, param, body);
        if measured && key_ty != "Int" {
            return refuse(
                &def.at,
                "a recursive call through a range over a key that is not an integer (census OP8)",
            );
        }
        let value_ty = self.ty_text(&self.ty_of(body), &def.at)?;
        let outer = self.scope.len();
        let name = self.names.global(&def.name);
        let domain_text = self.ex(domain, env, Mode::Plain)?.0;
        let key = self.names.value(param, &self.scope);
        self.scope.push(key.clone());
        let inner = bind(env, &def.name, Bind::Lifted(name.clone(), REST.into()));
        let inner = bind(&inner, param, Bind::Name(key.clone(), Vec::new()));
        let saved_uses = self.uses.replace(BTreeSet::new());
        let text = self.ex(body, &inner, Mode::Plain);
        self.scope.pop();
        let uses = std::mem::replace(&mut self.uses, saved_uses).unwrap_or_default();
        let mut text = text?.0;
        for used in &uses {
            if self.inf.defs.get(used).is_some_and(|ty| ty.level >= 1) {
                return refuse(
                    &def.at,
                    &format!(
                        "a recursive function definition that reads the state-level definition {used} (census OP8)"
                    ),
                );
            }
        }
        let mut domain_text = domain_text;
        let words: BTreeSet<String> = identifiers(&text)
            .union(&identifiers(&domain_text))
            .cloned()
            .collect();
        let mut params = vec![format!("{key}: {key_ty}")];
        let (mut inside, mut outside) = (Vec::new(), Vec::new());
        let enclosing: Vec<String> = self.scope[..outer].to_vec();
        for local in enclosing {
            if !words.contains(&local) || inside.contains(&local) {
                continue;
            }
            let Some(ty) = self.bound_types.get(&local).cloned() else {
                return refuse(
                    &def.at,
                    &format!(
                        "a recursive function definition that reads a bound name whose type the import does not keep ({local}; census OP8)"
                    ),
                );
            };
            params.push(format!("{local}: {}", self.ty_text(&ty, &def.at)?));
            inside.push(local.clone());
            outside.push(local);
        }
        for (index, (variable, _)) in self.model.variables.iter().enumerate() {
            let talia = self.global[variable].clone();
            if !words.contains(&talia) {
                continue;
            }
            let fresh = self.names.value(variable, &self.scope);
            text = rename(&text, &talia, &fresh);
            domain_text = rename(&domain_text, &talia, &fresh);
            let ty = self.inf.vars[index].clone();
            params.push(format!("{fresh}: {}", self.ty_text(&ty, &def.at)?));
            inside.push(fresh);
            outside.push(talia);
        }
        let rest =
            |names: &[String]| -> String { names.iter().map(|name| format!(", {name}")).collect() };
        let text = text.replace(REST, &rest(&inside));
        let order = self
            .out
            .defs
            .keys()
            .next_back()
            .map_or(0, |last| last + 1)
            .max(self.model.def_order.len());
        let mark = format!("#let#{name}");
        let decreases = if measured {
            self.out.notes.push(format!(
                "{}: the recursion of {} calls itself on a value of a range below {param}; the import writes \"decreases {key}\", which each engine checks at each call",
                def.at, def.name
            ));
            format!("\n  decreases {key}")
        } else if sized {
            self.out.notes.push(format!(
                "{}: the recursion of {} removes from {param} an element chosen from it; the import writes \"decreases {key}.size\", which each engine checks at each call",
                def.at, def.name
            ));
            format!("\n  decreases {key}.size")
        } else {
            String::new()
        };
        self.out.defs.insert(
            order,
            format!(
                "fn {name}({}) -> {value_ty}\n  requires {key} in {domain_text}{decreases}\n{{\n  {text}\n}}",
                params.join(", ")
            ),
        );
        self.out
            .def_uses
            .insert(order, (mark.clone(), uses.clone()));
        if let Some(outer_uses) = &mut self.uses {
            outer_uses.extend(uses);
            outer_uses.insert(mark);
        }
        Ok(bind(env, &def.name, Bind::Lifted(name, rest(&outside))))
    }
}
