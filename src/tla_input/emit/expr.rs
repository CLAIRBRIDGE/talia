use super::super::ast::{Binder, DefBody, Expr, Kind, Pattern};
use super::super::types::Ty;
use super::super::{Place, Refusal};
use super::stmt::Path;
use super::{Bind, Emitter, Env, R, bind, lookup};

pub type Text = (String, u8);

pub const ATOM: u8 = 12;

#[derive(Clone, Copy)]
pub enum Mode<'p> {
    Plain,
    Init(&'p Path),
    Action(&'p Path),
    ActionPrimed(&'p Path),
    Prop,
    PropPrimed,
}

impl Mode<'_> {
    pub(super) fn primed(self) -> bool {
        matches!(self, Mode::ActionPrimed(_) | Mode::PropPrimed)
    }
}

pub fn wrap(text: Text, need: u8) -> String {
    if text.1 < need {
        format!("({})", text.0)
    } else {
        text.0
    }
}

fn refuse<T>(at: &Place, what: &str) -> R<T> {
    Err(Refusal::unsupported(at.clone(), what))
}

impl<'m> Emitter<'m> {
    pub fn ex(&mut self, e: &'m Expr, env: &Env<'m>, mode: Mode) -> R<Text> {
        if let Some(coerce) = self.inf.coerce.get(&(e as *const Expr)).copied() {
            return self.coerced(coerce, e, env, mode);
        }
        self.ex_plain(e, env, mode)
    }

    pub(super) fn ex_plain(&mut self, e: &'m Expr, env: &Env<'m>, mode: Mode) -> R<Text> {
        super::super::instance_enabled::check(self.model, e)?;
        if self.inf.cast_coerce.contains_key(&(e as *const Expr)) {
            return self.cast_text(e, env, mode);
        }
        crate::stack::maybe_grow(|| self.ex_inner(e, env, mode))
    }

    pub(super) fn bin(
        &mut self,
        op: &str,
        level: u8,
        left: bool,
        a: &'m Expr,
        b: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let a = self.ex(a, env, mode)?;
        let b = self.ex(b, env, mode)?;
        let (need_a, need_b) = match (op, left) {
            ("^", _) => (level + 1, level),
            (_, true) => (level, level + 1),
            (_, false) => (level + 1, level + 1),
        };
        Ok((
            format!("{} {op} {}", wrap(a, need_a), wrap(b, need_b)),
            level,
        ))
    }

    pub(super) fn set_op(
        &mut self,
        op: &str,
        level: u8,
        a: &'m Expr,
        b: &'m Expr,
        env: &Env<'m>,
        mode: Mode,
    ) -> R<Text> {
        let a = self.ex(a, env, mode)?;
        let b = self.ex(b, env, mode)?;
        Ok((format!("{} {op} {}", wrap(a, ATOM), wrap(b, ATOM)), level))
    }

    fn ex_inner(&mut self, e: &'m Expr, env: &Env<'m>, mode: Mode) -> R<Text> {
        let at = &e.at;
        Ok(match &e.kind {
            Kind::Num(value) => (value.to_string(), ATOM),
            Kind::Str(text) => (string_literal(text), ATOM),
            Kind::Bool(value) => ((if *value { "True" } else { "False" }).into(), ATOM),
            Kind::Name(name, args) => return self.name(e, name, args, env, mode),
            Kind::Through(..) => {
                return refuse(
                    at,
                    "a name through an INSTANCE with parameters or of a standard module (M!Op; census INST4)",
                );
            }
            Kind::Unary(op, a) => match op.as_str() {
                "~" => (format!("!{}", wrap(self.ex(a, env, mode)?, 10)), 10),
                "-" => (format!("-{}", wrap(self.ex(a, env, mode)?, 11)), 10),
                "SUBSET" => (format!("set.subsets({})", self.ex(a, env, mode)?.0), ATOM),
                "UNION" => {
                    let outer = self.names.value("s", &self.scope);
                    self.scope.push(outer.clone());
                    let inner = self.names.value("x", &self.scope);
                    self.scope.pop();
                    let sets = self.ex(a, env, mode)?;
                    (
                        format!("{{{inner} for {outer} in {}, {inner} in {outer}}}", sets.0),
                        ATOM,
                    )
                }
                "DOMAIN" => {
                    let value = self.ex(a, env, mode)?;
                    match self.ty_of(a) {
                        Ty::Map(..) => (format!("{}.keys", wrap(value, ATOM)), ATOM),
                        Ty::Seq(_) => (format!("1..length({})", value.0), 7),
                        Ty::Tuple(items) => (format!("1..{}", items.len()), 7),
                        _ => return refuse(at, "DOMAIN of this value"),
                    }
                }
                other => return refuse(at, &format!("the operator {other}")),
            },
            Kind::Binary(op, a, b) => return self.binary(e, op, a, b, env, mode),
            Kind::Junction(and, items) => {
                let (op, level) = if *and { ("&&", 4) } else { ("||", 3) };
                let mut parts = Vec::new();
                let mut inner = env.clone();
                for item in items {
                    parts.push(wrap(self.ex(item, &inner, mode)?, level + 1));
                    if *and && matches!(self.inf.level.get(&(e as *const Expr)), Some(0 | 1)) {
                        inner = bind(&inner, super::dom_keys::FACT, Bind::Guard(item));
                    }
                }
                (parts.join(&format!(" {op} ")), level)
            }
            Kind::Prime(a) => match mode {
                Mode::Action(path) => return self.ex(a, env, Mode::ActionPrimed(path)),
                Mode::Prop => return self.ex(a, env, Mode::PropPrimed),
                Mode::ActionPrimed(_) | Mode::PropPrimed => {
                    return refuse(at, "a prime inside a prime");
                }
                _ => return refuse(at, "a prime outside an action or a property"),
            },
            Kind::Apply(f, args) => {
                if let Kind::Name(name, none) = &f.kind
                    && let (true, Some(Bind::Lifted(talia, rest))) =
                        (none.is_empty(), lookup(env, name).cloned())
                {
                    let key = self.key_text(args, env, mode)?;
                    return Ok((format!("{talia}({key}{rest})"), ATOM));
                }
                if let Some(point) = self.fn_point(e, f, args, env, mode) {
                    return point;
                }
                let f_text = self.ex(f, env, mode)?;
                if args.len() > 1 {
                    let key = self.key_text(args, env, mode)?;
                    return Ok((format!("{}[{key}]", wrap(f_text, ATOM)), ATOM));
                }
                let arg = &args[0];
                match self.ty_read(f) {
                    Ty::Map(..) => {
                        let key = self.ex(arg, env, mode)?;
                        (format!("{}[{}]", wrap(f_text, ATOM), key.0), ATOM)
                    }
                    Ty::Seq(_) => {
                        let index = self.ex(arg, env, mode)?;
                        (
                            format!("{}[{} - 1]", wrap(f_text, ATOM), wrap(index, 9)),
                            ATOM,
                        )
                    }
                    Ty::Tuple(_) => match arg.kind {
                        Kind::Num(position) => {
                            (format!("{}.{}", wrap(f_text, ATOM), position - 1), ATOM)
                        }
                        _ => return refuse(at, "a tuple read at a computed position (census TY5)"),
                    },
                    _ => return refuse(at, "f[x] on this value"),
                }
            }
            Kind::Field(record, field) => {
                let shapes = self.field_read(&self.ty_read(record), field, at)?;
                let value = wrap(self.ex(record, env, mode)?, ATOM);
                let read = format!("{value}.{}", super::super::names::snake(field));
                match shapes {
                    None => (read, ATOM),
                    Some(shapes) => (
                        format!(
                            "if {value}.record_shape in {shapes} {{ {read} }} else {{ {} }}",
                            unreachable_at(at, &format!("the record has no field {field}"))
                        ),
                        0,
                    ),
                }
            }
            Kind::SetEnum(items) => {
                let mut parts = Vec::new();
                for item in items {
                    parts.push(self.ex(item, env, mode)?.0);
                }
                (format!("{{{}}}", parts.join(", ")), ATOM)
            }
            Kind::SetFilter(binder, predicate) => {
                let (binders, inner, pushed) =
                    self.binders(std::slice::from_ref(binder), env, mode)?;
                let body = self.ex(predicate, &inner, mode);
                self.scope.truncate(self.scope.len() - pushed);
                (format!("{{{binders} | {}}}", unblock(body?.0)), ATOM)
            }
            Kind::SetMap(value, binders) => {
                let (binders, inner, pushed) = self.binders(binders, env, mode)?;
                let body = self.ex(value, &inner, mode);
                self.scope.truncate(self.scope.len() - pushed);
                (format!("{{{} for {binders}}}", body?.0), ATOM)
            }
            Kind::FnCons(binders, body) if self.is_sequence(e) => {
                return self.sequence_function(binders, body, env, mode, at);
            }
            Kind::FnSet(domain, range) if matches!(self.ty_of(e), Ty::Set(element) if matches!(*element, Ty::Seq(_))) =>
            {
                return self.sequence_set(domain, range, env, mode, at);
            }
            Kind::FnCons(binders, body) => {
                let (binders, inner, pushed) = self.binders(binders, env, mode)?;
                let body = self.ex(body, &inner, mode);
                self.scope.truncate(self.scope.len() - pushed);
                (format!("{{{binders} |-> {}}}", unblock(body?.0)), ATOM)
            }
            Kind::FnSet(domain, range) => {
                if self.special_set(domain, env) || self.special_set(range, env) {
                    return refuse(at, "[S -> T] with an infinite S or T (census SET12)");
                }
                let domain = self.ex(domain, env, mode)?.0;
                let range = self.ex(range, env, mode)?.0;
                let helper = match &self.function_set {
                    Some(name) => name.clone(),
                    None => {
                        let name = self.names.global("function_set");
                        self.function_set = Some(name.clone());
                        name
                    }
                };
                (format!("{helper}({domain}, {range})"), ATOM)
            }
            Kind::Record(fields) => {
                let mut given = Vec::new();
                for (field, value) in fields {
                    given.push((field.clone(), self.ex(value, env, mode)?.0));
                }
                (self.record_value(&self.ty_of(e), given, at)?, ATOM)
            }
            Kind::RecordSet(fields) => {
                let Ty::Set(element) = self.ty_of(e) else {
                    return refuse(at, "a record set");
                };
                let mut given = Vec::new();
                let mut binders = Vec::new();
                for (field, set) in fields {
                    let domain = self.ex(set, env, mode)?;
                    let bound = self.names.value(field, &self.scope);
                    self.scope.push(bound.clone());
                    given.push((field.clone(), bound.clone()));
                    binders.push(format!("{bound} in {}", domain.0));
                }
                let value = self.record_value(&element, given, at);
                self.scope.truncate(self.scope.len() - fields.len());
                (format!("{{{} for {}}}", value?, binders.join(", ")), ATOM)
            }
            Kind::Except(f, updates) => return self.except(f, updates, env, mode),
            Kind::At => match lookup(env, "@") {
                Some(Bind::At(text)) => (text.clone(), ATOM),
                _ => return refuse(at, "@ outside EXCEPT"),
            },
            Kind::Tuple(items) => {
                let mut parts = Vec::new();
                for item in items {
                    parts.push(self.ex(item, env, mode)?.0);
                }
                match self.ty_of(e) {
                    Ty::Tuple(_) => (format!("({})", parts.join(", ")), ATOM),
                    Ty::Seq(_) => (format!("[{}]", parts.join(", ")), ATOM),
                    _ => return refuse(at, "<<...>> of an unknown kind"),
                }
            }
            Kind::If(c, a, b) => {
                let then = bind(env, "", Bind::Guard(c));
                let otherwise = bind(env, "", Bind::Guard(e));
                let c = self.ex(c, env, mode)?.0;
                let a = self.ex(a, &then, mode)?.0;
                let b = self.ex(b, &otherwise, mode)?.0;
                (format!("if {c} {{ {a} }} else {{ {b} }}"), 0)
            }
            Kind::Case(arms, other) => {
                let other = match other {
                    Some(other) => self.ex(other, env, mode)?.0,
                    None => unreachable_at(at, "no arm of this CASE holds"),
                };
                let mut text = format!("{{ {other} }}");
                for (guard, value) in arms.iter().rev() {
                    let guard = self.ex(guard, env, mode)?.0;
                    let value = self.ex(value, env, mode)?.0;
                    text = format!("if {guard} {{ {value} }} else {text}");
                }
                (text, 0)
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
                            self.lift(def, &inner, mode)?
                        }
                        DefBody::Function(..) => {
                            bind(&inner, &def.name, Bind::Function(def, inner.clone()))
                        }
                        DefBody::Instance(_) => return refuse(&def.at, "LET with INSTANCE"),
                    };
                }
                return self.ex(body, &inner, mode);
            }
            Kind::Quant(all, binders, body) => {
                let mark = self.check_quantifier_order(binders, body, at, env)?;
                return self.proving(mark, |this| {
                    let (binders, inner, pushed) = this.binders(binders, env, mode)?;
                    let body = this.ex(body, &inner, mode);
                    this.scope.truncate(this.scope.len() - pushed);
                    let all = if *all { "all" } else { "any" };
                    Ok((format!("{all} {binders} {{ {} }}", body?.0), 0))
                });
            }
            Kind::Choose(binder, body) => {
                let mark = self.check_choose_condition(binder, body, at, env)?;
                return self.proving(mark, |this| this.choose_value(e, binder, body, env, mode));
            }
            Kind::Unchanged(a) => match mode {
                Mode::Action(path) => {
                    let after = self.ex(a, env, Mode::ActionPrimed(path))?;
                    let before = self.ex(a, env, mode)?;
                    (format!("{} == {}", wrap(after, 6), wrap(before, 6)), 5)
                }
                Mode::Prop => {
                    let after = self.ex(a, env, Mode::PropPrimed)?;
                    let before = self.ex(a, env, mode)?;
                    (format!("{} == {}", wrap(after, 6), wrap(before, 6)), 5)
                }
                _ => return refuse(at, "UNCHANGED here"),
            },
            Kind::Enabled(action) => return self.enabled(at, action, env, mode),
            Kind::Action(..) | Kind::Fair(..) | Kind::Always(_) | Kind::Eventually(_) => {
                return refuse(at, "a temporal formula inside an expression");
            }
            Kind::Lambda(..) => return refuse(at, "LAMBDA (census OP4)"),
            Kind::Unsupported(what) => return refuse(at, what),
            Kind::OpArg(symbol) => {
                return refuse(at, &crate::tla_input::ast::op_arg_refusal(symbol));
            }
        })
    }

    pub fn key_text(&mut self, args: &'m [Expr], env: &Env<'m>, mode: Mode) -> R<String> {
        let mut parts = Vec::new();
        for arg in args {
            parts.push(self.ex(arg, env, mode)?.0);
        }
        Ok(if parts.len() == 1 {
            parts.remove(0)
        } else {
            format!("({})", parts.join(", "))
        })
    }

    pub fn binders(
        &mut self,
        binders: &'m [Binder],
        env: &Env<'m>,
        mode: Mode,
    ) -> R<(String, Env<'m>, usize)> {
        let mut parts = Vec::new();
        let mut inner = env.clone();
        let mut pushed = 0;
        for binder in binders {
            let Some(domain) = &binder.domain else {
                return refuse(&binder.at, "an unbounded quantifier (census Q2)");
            };
            if self.special_set(domain, env) {
                return refuse(
                    &domain.at,
                    "Nat, Int, Seq(S), STRING or [S -> T] as a domain (census SET12, FUN4)",
                );
            }
            let element = match self.ty_of(domain) {
                Ty::Set(element) => Some(*element),
                _ => None,
            };
            let sets = self.closed_sets(domain, &inner);
            let domain = self.ex(domain, &inner, mode)?;
            let pattern = match &binder.pattern {
                Pattern::Name(name) => {
                    let talia = self.names.value(name, &self.scope);
                    self.scope.push(talia.clone());
                    pushed += 1;
                    inner = bind(&inner, name, Bind::Name(talia.clone(), sets));
                    self.domains.insert(talia.clone(), domain.0.clone());
                    if let Some(element) = element {
                        self.bound_types.insert(talia.clone(), element);
                    }
                    talia
                }
                Pattern::Tuple(names) => {
                    let mut items = Vec::new();
                    for (index, name) in names.iter().enumerate() {
                        let talia = self.names.value(name, &self.scope);
                        self.scope.push(talia.clone());
                        pushed += 1;
                        inner = bind(&inner, name, Bind::Name(talia.clone(), Vec::new()));
                        if let Some(Ty::Tuple(parts)) = &element {
                            self.bound_types.insert(talia.clone(), parts[index].clone());
                        }
                        items.push(talia);
                    }
                    format!("({})", items.join(", "))
                }
            };
            parts.push(format!("{pattern} in {}", domain.0));
        }
        Ok((parts.join(", "), inner, pushed))
    }
}

pub fn unblock(text: String) -> String {
    if text.starts_with('{') {
        format!("({text})")
    } else {
        text
    }
}

pub fn unreachable_at(place: &Place, what: &str) -> String {
    let file = std::path::Path::new(&*place.file).file_name().map_or_else(
        || place.file.to_string(),
        |name| name.to_string_lossy().into(),
    );
    let text = format!("{file}:{}:{}: {what}", place.line, place.col);
    format!("unreachable({})", string_literal(&text))
}

pub fn string_literal(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}
