use super::super::Refusal;
use super::super::ast::{Expr, Kind, PathStep};
use super::super::names::snake;
use super::super::scope::Global;
use super::super::types::Ty;
use super::expr::{ATOM, Mode, Text, wrap};
use super::{Bind, Emitter, Env, R, bind, lookup};

impl<'m> Emitter<'m> {
    pub(super) fn binary(
        &mut self,
        e: &'m Expr,
        op: &str,
        a: &'m Expr,
        b: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let at = &e.at;
        match op {
            "=" => self.bin("==", 5, false, a, b, env, mode),
            "#" => self.bin("!=", 5, false, a, b, env, mode),
            "<" | ">" | "<=" | ">=" => self.bin(op, 5, false, a, b, env, mode),
            "+" | "-" => self.bin(op, 8, true, a, b, env, mode),
            "*" => self.bin("*", 9, true, a, b, env, mode),
            "\\div" if self.positive(b, &|name| lookup(env, name).is_some()) => {
                self.bin("//", 9, true, a, b, env, mode)
            }
            "\\div" => {
                let num = wrap(self.ex(a, env, mode)?, ATOM);
                let den = wrap(self.ex(b, env, mode)?, ATOM);
                Ok((
                    format!(
                        "(if {den} > 0 {{ {num} // {den} }} else {{ (0 - {num}) // (0 - {den}) }})"
                    ),
                    ATOM,
                ))
            }
            "%" => self.bin("%", 9, true, a, b, env, mode),
            "^" => self.bin("^", 11, false, a, b, env, mode),
            ".." => self.bin("..", 7, false, a, b, env, mode),
            "=>" => self.bin("=>", 2, false, a, b, env, mode),
            "<=>" => self.bin("<=>", 1, false, a, b, env, mode),
            "\\o" => self.bin("+", 8, true, a, b, env, mode),
            "\\cup" => self.set_op("union", 8, a, b, env, mode),
            "\\cap" => self.set_op("intersect", 9, a, b, env, mode),
            "\\" => self.set_op("-", 8, a, b, env, mode),
            ":>" | "@@" => self.tlc_function(op, a, b, env, mode),
            "\\in" | "\\notin" => {
                let element = self.ex(a, env, mode)?;
                let test = self.membership(element, b, env, mode)?;
                if op == "\\in" {
                    Ok(test)
                } else {
                    Ok((format!("!{}", wrap(test, 11)), 10))
                }
            }
            "\\subseteq" | "\\supseteq" => {
                let (small, large) = if op == "\\subseteq" { (a, b) } else { (b, a) };
                self.subset(small, large, env, mode)
            }
            "\\subset" | "\\supset" => {
                let (small, large) = if op == "\\subset" { (a, b) } else { (b, a) };
                let test = self.subset(small, large, env, mode)?;
                let left = self.ex(small, env, mode)?;
                let right = self.ex(large, env, mode)?;
                Ok((
                    format!(
                        "{} && {} != {}",
                        wrap(test, 5),
                        wrap(left, 6),
                        wrap(right, 6)
                    ),
                    4,
                ))
            }
            _ => Err(Refusal::unsupported(
                at.clone(),
                &format!("the operator {op} here"),
            )),
        }
    }

    fn subset(&mut self, small: &'m Expr, large: &'m Expr, env: &Env<'m>, mode: Mode) -> R<Text> {
        if self.rewritten_set(large, env) {
            let set = self.ex(small, env, mode)?;
            let bound = self.names.value("x", &self.scope);
            self.scope.push(bound.clone());
            let test = self.membership((bound.clone(), ATOM), large, env, mode);
            self.scope.pop();
            return Ok((format!("all {bound} in {} {{ {} }}", set.0, test?.0), 0));
        }
        let left = self.ex(small, env, mode)?;
        let right = self.ex(large, env, mode)?;
        Ok((
            format!("{} subseteq {}", wrap(left, ATOM), wrap(right, ATOM)),
            5,
        ))
    }

    pub(super) fn set_body(&self, set: &'m Expr, env: &Env<'m>) -> Option<(&'m Expr, Env<'m>)> {
        let Kind::Name(name, args) = &set.kind else {
            return None;
        };
        if !args.is_empty() {
            return None;
        }
        if let Some(local) = lookup(env, name) {
            return match local {
                Bind::Macro(value, defined) => Some((*value, defined.clone())),
                _ => None,
            };
        }
        match self.model.global(name, &set.at).ok()? {
            Global::Def(def) if def.params.is_empty() => match &def.body {
                super::super::ast::DefBody::Expr(body) => Some((body, None)),
                _ => None,
            },
            _ => None,
        }
    }

    pub fn rewritten_set(&self, set: &'m Expr, env: &Env<'m>) -> bool {
        match &set.kind {
            Kind::Name(name, _) if lookup(env, name).is_none() && is_builtin_set(self, set) => {
                !matches!(name.as_str(), "BOOLEAN")
            }
            Kind::Name(..) => match self.set_body(set, env) {
                Some((body, inner)) => self.special_set(body, &inner),
                None => false,
            },
            Kind::FnSet(..) | Kind::RecordSet(_) => true,
            Kind::Unary(op, _) if op == "SUBSET" => true,
            _ => self.special_set(set, env),
        }
    }

    pub fn special_set(&self, set: &'m Expr, env: &Env<'m>) -> bool {
        match &set.kind {
            Kind::Name(name, _) if lookup(env, name).is_none() && is_builtin_set(self, set) => {
                !matches!(name.as_str(), "BOOLEAN")
            }
            Kind::Name(name, items) if name == "\\X" => {
                items.iter().any(|item| self.special_set(item, env))
            }
            Kind::Name(..) => match self.set_body(set, env) {
                Some((body, inner)) => self.special_set(body, &inner),
                None => false,
            },
            Kind::FnSet(domain, range) => {
                self.special_set(domain, env) || self.special_set(range, env)
            }
            Kind::RecordSet(fields) => fields.iter().any(|(_, value)| self.special_set(value, env)),
            Kind::Unary(op, inner) if op == "SUBSET" => self.special_set(inner, env),
            Kind::Unary(op, inner) if op == "UNION" => {
                matches!(&inner.kind, Kind::SetEnum(items) if items.len() == 1 && self.special_set(&items[0], env))
            }
            Kind::SetFilter(binder, _) => binder
                .domain
                .as_ref()
                .is_some_and(|domain| self.special_set(domain, env)),
            Kind::Binary(op, a, b) if op == "\\cup" || op == "\\cap" || op == "\\" => {
                self.special_set(a, env) || self.special_set(b, env)
            }
            _ => false,
        }
    }

    pub fn membership(
        &mut self,
        element: Text,
        set: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let at = &set.at;
        if let Some(text) = self.subset_membership(&element, set, env, mode)? {
            return Ok(text);
        }
        if let Some(coerce) = self.inf.coerce.get(&(set as *const Expr)).copied() {
            if coerce == super::super::infer_opt::Coerce::SomeSet && self.special_set(set, env) {
                return self.option_membership(element, set, env, mode);
            }
            let set = self.ex(set, env, mode)?;
            return Ok((format!("{} in {}", wrap(element, 6), wrap(set, 6)), 5));
        }
        match &set.kind {
            Kind::Name(name, args) if name == "\\X" => {
                let mut parts = Vec::new();
                for (position, item) in args.iter().enumerate() {
                    let part = format!("{}.{position}", wrap(element.clone(), ATOM));
                    parts.push(wrap(self.membership((part, ATOM), item, env, mode)?, 5));
                }
                return Ok((parts.join(" && "), 4));
            }
            Kind::Name(name, args) if lookup(env, name).is_none() && is_builtin_set(self, set) => {
                return Ok(match name.as_str() {
                    "Nat" => (format!("{} >= 0", wrap(element, 6)), 5),
                    "Int" | "STRING" => ("True".into(), ATOM),
                    "BOOLEAN" => (format!("{} in {{False, True}}", wrap(element, 6)), 5),
                    _ => {
                        let bound = self.names.value("x", &self.scope);
                        self.scope.push(bound.clone());
                        let test = self.membership((bound.clone(), ATOM), &args[0], env, mode);
                        self.scope.pop();
                        (
                            format!("all {bound} in {} {{ {} }}", wrap(element, ATOM), test?.0),
                            0,
                        )
                    }
                });
            }
            Kind::Name(..) if self.rewritten_set(set, env) => {
                if let Some((body, inner)) = self.set_body(set, env) {
                    return self.membership(element, body, &inner, mode);
                }
            }
            Kind::FnSet(domain, range) if matches!(self.ty_of(set), Ty::Set(item) if matches!(*item, Ty::Seq(_))) =>
            {
                return self.sequence_membership(element, domain, range, env, mode, at);
            }
            Kind::FnSet(domain, range) => {
                if self.special_set(domain, env) {
                    return Err(Refusal::unsupported(
                        at.clone(),
                        "[S -> T] with an infinite S (census SET12)",
                    ));
                }
                let domain = self.ex(domain, env, mode)?;
                let map = wrap(element, ATOM);
                let key = self.names.value("k", &self.scope);
                self.scope.push(key.clone());
                let test = self.membership((format!("{map}[{key}]"), ATOM), range, env, mode);
                self.scope.pop();
                return Ok((
                    format!(
                        "{map}.keys == {} && all {key} in {map}.keys {{ {} }}",
                        wrap(domain, 6),
                        test?.0
                    ),
                    4,
                ));
            }
            Kind::RecordSet(fields) => {
                let record = wrap(element, ATOM);
                let mut parts = Vec::new();
                if let Ty::Set(inner) = self.ty_of(set)
                    && let Ty::Record(types) = self.inf.u.resolve(&inner)
                    && types.contains_key(super::super::types::SHAPE)
                {
                    parts.push(format!(
                        "{record}.record_shape == {}",
                        super::records::shape(fields.iter().map(|(field, _)| field))
                    ));
                }
                for (field, value) in fields {
                    let read = format!("{record}.{}", snake(field));
                    parts.push(wrap(self.membership((read, ATOM), value, env, mode)?, 5));
                }
                return Ok((parts.join(" && "), 4));
            }
            Kind::Unary(op, inner) if op == "UNION" && self.special_set(set, env) => {
                if let Kind::SetEnum(items) = &inner.kind {
                    return self.membership(element, &items[0], env, mode);
                }
            }
            Kind::Unary(op, inner) if op == "SUBSET" => {
                let mut named: (&'m Expr, Env<'m>) = (inner, env.clone());
                for _ in 0..64 {
                    match self.set_body(named.0, &named.1) {
                        Some(next) => named = next,
                        None => break,
                    }
                }
                let of_sets = match &named.0.kind {
                    Kind::Unary(op, _) => op == "SUBSET",
                    Kind::FnSet(..) | Kind::RecordSet(_) => true,
                    _ => false,
                };
                if of_sets || self.special_set(inner, env) {
                    let bound = self.names.value("x", &self.scope);
                    self.scope.push(bound.clone());
                    let test = self.membership((bound.clone(), ATOM), named.0, &named.1, mode);
                    self.scope.pop();
                    return Ok((
                        format!("all {bound} in {} {{ {} }}", wrap(element, ATOM), test?.0),
                        0,
                    ));
                }
                let inner = self.ex(inner, env, mode)?;
                return Ok((
                    format!("{} subseteq {}", wrap(element, ATOM), wrap(inner, ATOM)),
                    5,
                ));
            }
            Kind::SetFilter(binder, predicate)
                if binder
                    .domain
                    .as_ref()
                    .is_some_and(|domain| self.rewritten_set(domain, env)) =>
            {
                return self.filter_membership(element, binder, predicate, env, mode);
            }
            Kind::Binary(op, a, b)
                if (op == "\\cup" || op == "\\cap" || op == "\\") && self.special_set(set, env) =>
            {
                let left = self.membership(element.clone(), a, env, mode)?;
                let right = self.membership(element, b, env, mode)?;
                return Ok(match op.as_str() {
                    "\\cup" => (format!("{} || {}", wrap(left, 4), wrap(right, 4)), 3),
                    "\\cap" => (format!("{} && {}", wrap(left, 5), wrap(right, 5)), 4),
                    _ => (format!("{} && !{}", wrap(left, 5), wrap(right, 11)), 4),
                });
            }
            _ => {}
        }
        if self.special_set(set, env) {
            return Err(Refusal::unsupported(
                at.clone(),
                "membership in this infinite set (census SET10)",
            ));
        }
        let set = self.ex(set, env, mode)?;
        Ok((format!("{} in {}", wrap(element, 6), wrap(set, 6)), 5))
    }

    pub(super) fn except(
        &mut self,
        f: &'m Expr,
        updates: &'m [(Vec<PathStep>, Expr)],
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let mut current = self.ex(f, env, mode)?;
        let ty = self.ty_of(f);
        for (path, value) in updates {
            current = self.update(current, &ty, path, value, env, mode, &f.at)?;
        }
        Ok(current)
    }

    #[allow(clippy::too_many_arguments)]
    fn update(
        &mut self,
        base: Text,
        ty: &Ty,
        path: &'m [PathStep],
        value: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
        at: &super::super::Place,
    ) -> R<Text> {
        let base = wrap(base, ATOM);
        match path.split_first() {
            None => {
                let inner = bind(env, "@", Bind::At(base));
                self.ex(value, &inner, mode)
            }
            Some((PathStep::Index(args), rest)) if matches!(ty, Ty::Seq(_)) && args.len() == 1 => {
                let Ty::Seq(element) = ty else {
                    unreachable!("a sequence")
                };
                let key = self.ex(&args[0], env, mode)?;
                let index = self.names.value("i", &self.scope);
                let old = (format!("{base}[{} - 1]", wrap(key.clone(), 9)), ATOM);
                self.scope.push(index.clone());
                let inner = self.update(old, element, rest, value, env, mode, at);
                self.scope.pop();
                Ok((
                    format!(
                        "[(if {index} == {} {{ {} }} else {{ {base}[{index} - 1] }}) for {index} in set.to_list(1 .. length({base}))]",
                        wrap(key, 9),
                        inner?.0
                    ),
                    ATOM,
                ))
            }
            Some((PathStep::Index(args), rest)) => {
                let Ty::Map(_, element) = ty else {
                    return Err(Refusal::unsupported(
                        at.clone(),
                        "EXCEPT on a sequence or a tuple",
                    ));
                };
                if let [arg] = args.as_slice()
                    && self.inf.coerce.get(&(arg as *const Expr))
                        == Some(&super::super::infer_opt::Coerce::KeyOrSkip)
                {
                    let option = wrap(self.ex_plain(arg, env, mode)?, ATOM);
                    let Ty::Opt(payload) = self.ty_of(arg) else {
                        return Err(Refusal::unsupported(
                            at.clone(),
                            "an EXCEPT key that is not an Option",
                        ));
                    };
                    let key = format!("({option} ?? {})", self.default_value(&payload, at)?);
                    let old = (format!("{base}[{key}]"), ATOM);
                    let inner = self.update(old, element, rest, value, env, mode, at)?;
                    return Ok((
                        format!(
                            "if {option} != None && {key} in {base} {{ {{..{base}, {key}: {}}} }} else {{ {base} }}",
                            inner.0
                        ),
                        0,
                    ));
                }
                let key = (
                    self.key_text(args, env, mode)?,
                    if args.len() == 1 { 0 } else { ATOM },
                );
                let old = (format!("{base}[{}]", key.0), ATOM);
                let inner = self.update(old, element, rest, value, env, mode, at)?;
                Ok((
                    format!(
                        "if {} in {base} {{ {{..{base}, {}: {}}} }} else {{ {base} }}",
                        wrap(key.clone(), 6),
                        key.0,
                        inner.0
                    ),
                    0,
                ))
            }
            Some((PathStep::Field(field), rest)) => {
                let Ty::Record(fields) = ty else {
                    return Err(Refusal::unsupported(
                        at.clone(),
                        "!.field on a value that is not a record",
                    ));
                };
                let shapes = self.field_read(ty, field, at)?;
                let name = self.record_name(ty, at)?;
                let field_ty = fields.get(field).cloned().ok_or_else(|| {
                    Refusal::unsupported(
                        at.clone(),
                        &format!("the field {field} of a record without it"),
                    )
                })?;
                let old = (format!("{base}.{}", snake(field)), ATOM);
                let inner = self.update(old, &field_ty, rest, value, env, mode, at)?;
                let updated = format!("{name}(..{base}, {}: {})", snake(field), inner.0);
                Ok(match shapes {
                    None => (updated, ATOM),
                    Some(shapes) => (
                        format!(
                            "if {base}.record_shape in {shapes} {{ {updated} }} else {{ {base} }}"
                        ),
                        0,
                    ),
                })
            }
        }
    }
}

fn is_builtin_set(emitter: &Emitter<'_>, set: &Expr) -> bool {
    let Kind::Name(name, _) = &set.kind else {
        return false;
    };
    matches!(
        emitter.model.table_op(name, &set.at),
        Some("Nat" | "Int" | "STRING" | "BOOLEAN" | "Seq")
    )
}
