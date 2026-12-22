use super::*;
use std::collections::HashMap;

#[derive(Clone, Copy)]
struct Binding {
    identity: usize,
    member_of: Option<usize>,
}

struct Walk<'a> {
    name: &'a str,
    function: &'a Function,
    scope: HashMap<&'a str, Binding>,
    saved: Vec<(&'a str, Option<Binding>)>,
    next_identity: usize,
}

pub(super) fn validate(name: &str, function: &Function) -> Result<()> {
    let mut walk = Walk {
        name,
        function,
        scope: HashMap::new(),
        saved: Vec::new(),
        next_identity: function.parameters.len(),
    };
    for (identity, parameter) in function.parameters.iter().enumerate() {
        walk.scope.insert(
            &parameter.name,
            Binding {
                identity,
                member_of: None,
            },
        );
    }
    walk.block(&function.body)
}

impl<'a> Walk<'a> {
    fn bind(&mut self, name: &'a str, member_of: Option<usize>) {
        let binding = Binding {
            identity: self.next_identity,
            member_of,
        };
        self.next_identity += 1;
        self.saved.push((name, self.scope.insert(name, binding)));
    }

    fn restore(&mut self, checkpoint: usize) {
        while self.saved.len() > checkpoint {
            let (name, old) = self.saved.pop().unwrap();
            if let Some(old) = old {
                self.scope.insert(name, old);
            } else {
                self.scope.remove(name);
            }
        }
    }

    fn identity(&self, value: &Expr) -> Option<usize> {
        let ExprKind::Name(name) = &value.unparenthesized().kind else {
            return None;
        };
        self.scope
            .get(name.as_str())
            .map(|binding| binding.identity)
    }

    fn pattern(&mut self, pattern: &'a Pattern) {
        match pattern {
            Pattern::Name(name) => self.bind(name, None),
            Pattern::Tuple(patterns) => {
                for pattern in patterns {
                    self.pattern(pattern);
                }
            }
            Pattern::Constructor { fields, .. } => {
                for field in fields {
                    self.bind(&field.binding, None);
                }
            }
        }
    }

    fn block(&mut self, block: &'a Block) -> Result<()> {
        let checkpoint = self.saved.len();
        for (name, value) in &block.bindings {
            self.expression(value)?;
            let member_of = match &value.unparenthesized().kind {
                ExprKind::Call(callee, arguments)
                    if call_name(callee).as_deref() == Some("set.pick") && arguments.len() == 1 =>
                {
                    self.identity(&arguments[0])
                }
                _ => None,
            };
            self.bind(name, member_of);
        }
        self.expression(&block.value)?;
        self.restore(checkpoint);
        Ok(())
    }

    fn shrinks(&self, position: usize, argument: &Expr) -> bool {
        let parameter = |value: &Expr| self.identity(value) == Some(position);
        match &argument.unparenthesized().kind {
            ExprKind::Call(callee, values)
                if call_name(callee).as_deref() == Some("list.rest") && values.len() == 1 =>
            {
                parameter(&values[0])
            }
            ExprKind::Binary(operator, left, right) if operator == "-" && parameter(left) => {
                match &right.unparenthesized().kind {
                    ExprKind::Int(value) => {
                        value.bytes().all(|byte| byte.is_ascii_digit())
                            && value.bytes().any(|byte| byte != b'0')
                    }
                    ExprKind::Call(callee, values)
                        if call_name(callee).as_deref() == Some("set.of") && values.len() == 1 =>
                    {
                        match &values[0].unparenthesized().kind {
                            ExprKind::Name(name) => self
                                .scope
                                .get(name.as_str())
                                .is_some_and(|binding| binding.member_of == Some(position)),
                            ExprKind::Call(callee, arguments)
                                if call_name(callee).as_deref() == Some("set.pick")
                                    && arguments.len() == 1 =>
                            {
                                parameter(&arguments[0])
                            }
                            _ => false,
                        }
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    fn binders(&mut self, binders: &'a [Binder]) -> Result<()> {
        for binder in binders {
            self.expression(&binder.domain)?;
            let member_of = self.identity(&binder.domain);
            if let Some(pattern) = &binder.pattern {
                self.pattern(pattern);
            } else {
                self.bind(&binder.name, member_of);
            }
        }
        Ok(())
    }

    fn expression(&mut self, value: &'a Expr) -> Result<()> {
        crate::stack::maybe_grow(|| self.expression_inner(value))
    }

    fn expression_inner(&mut self, value: &'a Expr) -> Result<()> {
        let checkpoint = self.saved.len();
        match &value.kind {
            ExprKind::Unary(_, inner)
            | ExprKind::Parenthesized(inner)
            | ExprKind::After(inner)
            | ExprKind::Member(inner, _)
            | ExprKind::Position(inner, _) => self.expression(inner)?,
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                self.expression(left)?;
                self.expression(right)?;
            }
            ExprKind::Call(callee, arguments) => {
                if call_name(callee).as_deref() == Some(self.name)
                    && !arguments
                        .iter()
                        .enumerate()
                        .any(|(position, argument)| self.shrinks(position, argument))
                {
                    let names = self.function.parameters.iter().zip(arguments).filter_map(|(parameter, argument)| {
                        (!matches!(&argument.unparenthesized().kind, ExprKind::Name(name) if *name == parameter.name))
                            .then_some(parameter.name.as_str())
                    }).collect::<Vec<_>>().join(", ");
                    let names = if names.is_empty() {
                        self.function
                            .parameters
                            .iter()
                            .map(|p| p.name.as_str())
                            .collect::<Vec<_>>()
                            .join(", ")
                    } else {
                        names
                    };
                    return Err(value.span.error(format!(
                        "recursive call to `{}` must shrink a parameter; argument(s) {names} must use `list.rest(p)`, `p - k` with a positive integer literal, or `p - {{x}}` with x taken from p; add `decreases <int expr>` for other recursion", self.name
                    )));
                }
                self.expression(callee)?;
                for argument in arguments {
                    self.expression(argument)?;
                }
            }
            ExprKind::Tuple(values) => {
                for value in values {
                    self.expression(value)?;
                }
            }
            ExprKind::Record { copy, fields, .. } => {
                if let Some(copy) = copy {
                    self.expression(copy)?;
                }
                for (_, value, _) in fields {
                    self.expression(value)?;
                }
            }
            ExprKind::Slice(source, start, stop) => {
                self.expression(source)?;
                for bound in [start, stop].into_iter().flatten() {
                    self.expression(bound)?;
                }
            }
            ExprKind::MapLiteral { spread, entries } => {
                if let Some(spread) = spread {
                    self.expression(spread)?;
                }
                for (key, value) in entries {
                    self.expression(key)?;
                    self.expression(value)?;
                }
            }
            ExprKind::Map { binders, value }
            | ExprKind::SetFilter {
                binders,
                predicate: value,
            }
            | ExprKind::ListFilter {
                binders,
                predicate: value,
            } => {
                self.binders(binders)?;
                self.block(value)?;
            }
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            }
            | ExprKind::ListMap {
                binders,
                value,
                predicate,
            } => {
                self.binders(binders)?;
                if let Some(predicate) = predicate {
                    self.block(predicate)?;
                }
                self.expression(value)?;
            }
            ExprKind::Quant {
                binder,
                pattern,
                domain,
                value,
                ..
            } => {
                self.expression(domain)?;
                let member_of = self.identity(domain);
                if let Some(pattern) = pattern {
                    self.pattern(pattern);
                } else {
                    self.bind(binder, member_of);
                }
                self.block(value)?;
            }
            ExprKind::Lambda(parameters, _, body) => {
                for parameter in parameters {
                    self.bind(&parameter.name, None);
                }
                self.block(body)?;
            }
            ExprKind::Temporal(_, body) => self.block(body)?,
            ExprKind::Case(input, arms) => {
                self.expression(input)?;
                for (pattern, body) in arms {
                    let checkpoint = self.saved.len();
                    self.pattern(pattern);
                    self.block(body)?;
                    self.restore(checkpoint);
                }
            }
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::String(_)
            | ExprKind::Unreachable(_)
            | ExprKind::Name(_)
            | ExprKind::Prime(_) => {}
        }
        self.restore(checkpoint);
        Ok(())
    }
}
