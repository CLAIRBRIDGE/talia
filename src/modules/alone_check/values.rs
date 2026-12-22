use super::*;

#[derive(Clone)]
pub(super) enum Val {
    Const(Expr),
    In(Expr, usize),
    Unknown,
}

pub(super) enum Dom {
    Ints(i64, i64),
    Named(String),
}

pub(super) enum Fit {
    Yes,
    No(String),
    Unsure,
}

pub(super) const OPAQUE: &str = "\0";
pub(super) const DEPTH: usize = 64;

pub(super) type Env = BTreeMap<String, Val>;

impl Checker<'_> {
    pub(super) fn bind(&mut self, pattern: bool, domain: &Expr, env: &mut Env) -> Val {
        if pattern {
            env.insert(OPAQUE.into(), Val::Unknown);
            return Val::Unknown;
        }
        if self.constant(domain, env) {
            self.binders += 1;
            Val::In(domain.clone(), self.binders)
        } else {
            Val::Unknown
        }
    }

    pub(super) fn value(&self, expression: &Expr, env: &Env) -> Val {
        if env.contains_key(OPAQUE) {
            return Val::Unknown;
        }
        match &plain(expression).kind {
            ExprKind::Name(name) if env.contains_key(name) => env[name].clone(),
            _ if self.constant(expression, env) => Val::Const(expression.clone()),
            _ => Val::Unknown,
        }
    }

    pub(super) fn constant(&self, expression: &Expr, env: &Env) -> bool {
        match &expression.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::String(_) => true,
            ExprKind::Parenthesized(inner)
            | ExprKind::Unary(_, inner)
            | ExprKind::Member(inner, _) => self.constant(inner, env),
            ExprKind::Binary(_, left, right) => {
                self.constant(left, env) && self.constant(right, env)
            }
            ExprKind::Call(callee, arguments) => {
                matches!(&callee.kind, ExprKind::Member(space, _)
                    if matches!(&space.kind, ExprKind::Name(name)
                        if !env.contains_key(name)
                            && !env.contains_key(OPAQUE)
                            && !self.declarations.contains_key(name.as_str())
                            && !self.constructors.contains_key(name.as_str())))
                    && arguments
                        .iter()
                        .all(|argument| self.constant(argument, env))
            }
            ExprKind::Name(name) => {
                !env.contains_key(name)
                    && !env.contains_key(OPAQUE)
                    && (self.constructors.contains_key(name.as_str())
                        || self.declarations.get(name.as_str()).is_some_and(|d| {
                            matches!(
                                d.kind,
                                DeclKind::Const(..) | DeclKind::Param(_) | DeclKind::Enum(_)
                            )
                        }))
            }
            _ => false,
        }
    }

    pub(super) fn int(&self, expression: &Expr, depth: usize) -> Option<i64> {
        match &expression.kind {
            ExprKind::Int(text) => text.parse().ok(),
            ExprKind::Parenthesized(inner) => self.int(inner, depth),
            ExprKind::Unary(operator, inner) if operator == "-" => {
                self.int(inner, depth)?.checked_neg()
            }
            ExprKind::Binary(operator, left, right) => {
                let (left, right) = (self.int(left, depth)?, self.int(right, depth)?);
                match operator.as_str() {
                    "+" => left.checked_add(right),
                    "-" => left.checked_sub(right),
                    "*" => left.checked_mul(right),
                    _ => None,
                }
            }
            ExprKind::Name(name) if depth < DEPTH => {
                match &self.declarations.get(name.as_str())?.kind {
                    DeclKind::Const(value, _) => self.int(value, depth + 1),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn domain(&self, expression: &Expr, depth: usize) -> Dom {
        match &expression.kind {
            ExprKind::Parenthesized(inner) => return self.domain(inner, depth),
            ExprKind::Binary(operator, low, high) if operator == ".." => {
                if let (Some(low), Some(high)) = (self.int(low, depth), self.int(high, depth)) {
                    return Dom::Ints(low, high);
                }
            }
            ExprKind::Name(name) if depth < DEPTH => {
                if let Some(DeclKind::Const(value, _)) =
                    self.declarations.get(name.as_str()).map(|d| &d.kind)
                {
                    return self.domain(value, depth + 1);
                }
            }
            _ => {}
        }
        Dom::Named(crate::structure::expression_text(expression))
    }

    pub(super) fn text(&self, expression: &Expr) -> String {
        crate::structure::expression_text(expression).replace(" .. ", "..")
    }

    pub(super) fn fits(&self, entry: &Val, cell: &Val) -> Fit {
        let outside = |value: &Expr, domain: &Expr| {
            Fit::No(format!(
                "{} is outside {}",
                self.text(value),
                self.text(domain)
            ))
        };
        match (entry, cell) {
            (Val::Unknown, _) | (_, Val::Unknown) => Fit::Unsure,
            (Val::Const(value), Val::Const(taken)) => {
                match (self.int(value, 0), self.int(taken, 0)) {
                    (Some(value), Some(taken)) if value == taken => Fit::Yes,
                    (Some(_), Some(_)) => {
                        Fit::No(format!("{} is not {}", self.text(value), self.text(taken)))
                    }
                    _ if self.text(plain(value)) == self.text(plain(taken)) => Fit::Yes,
                    _ => Fit::Unsure,
                }
            }
            (Val::Const(value), Val::In(domain, _)) => {
                match (
                    self.int(value, 0),
                    self.domain(domain, 0),
                    &plain(value).kind,
                ) {
                    (Some(number), Dom::Ints(low, high), _) => {
                        if low <= number && number <= high {
                            Fit::Yes
                        } else {
                            outside(value, domain)
                        }
                    }
                    (None, Dom::Named(name), ExprKind::Name(constructor))
                        if self.constructors.get(constructor.as_str()) == Some(&name.as_str()) =>
                    {
                        Fit::Yes
                    }
                    _ => Fit::Unsure,
                }
            }
            (Val::In(values, _), Val::In(domain, _)) => {
                match (self.domain(values, 0), self.domain(domain, 0)) {
                    (Dom::Ints(low, high), Dom::Ints(least, most)) => {
                        if low > high || (least <= low && high <= most) {
                            Fit::Yes
                        } else {
                            outside(values, domain)
                        }
                    }
                    (Dom::Named(values), Dom::Named(domain)) if values == domain => Fit::Yes,
                    _ => Fit::Unsure,
                }
            }
            (Val::In(values, _), Val::Const(taken)) => {
                match (self.domain(values, 0), self.int(taken, 0)) {
                    (Dom::Ints(low, high), Some(number)) => {
                        if low > high || (low == number && high == number) {
                            Fit::Yes
                        } else {
                            Fit::No(format!(
                                "{} has a value that is not {}",
                                self.text(values),
                                self.text(taken)
                            ))
                        }
                    }
                    _ => Fit::Unsure,
                }
            }
        }
    }
}
