use super::*;

pub(crate) type ConstructorCount<'a> = &'a dyn Fn(&str) -> Option<usize>;

pub(crate) fn pattern_can_fail(pattern: &Pattern, count: ConstructorCount<'_>) -> bool {
    match pattern {
        Pattern::Name(_) => false,
        Pattern::Tuple(parts) => parts.iter().any(|part| pattern_can_fail(part, count)),
        Pattern::Constructor { name, .. } => count(name) != Some(1),
    }
}

pub(crate) fn checked_constructor_count(model: &Checked, name: &str) -> Option<usize> {
    let owner = model.constructors.get(name)?;
    if let Some(record) = model.records.get(owner) {
        return Some(record.constructors.len().max(1));
    }
    model.enums.get(owner).map(Vec::len)
}

pub(crate) fn declared_constructor_count(declarations: &[Decl], name: &str) -> Option<usize> {
    declarations
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Record { constructor, .. } if constructor == name => Some(1),
            DeclKind::Message(constructors)
                if constructors.iter().any(|candidate| candidate.name == name) =>
            {
                Some(constructors.len())
            }
            DeclKind::Enum(constructors) if constructors.iter().any(|item| item == name) => {
                Some(constructors.len())
            }
            _ => None,
        })
}

pub(crate) fn fair_pattern_error(
    clause: &Expr,
    target: &str,
    step: &[Stmt],
    declarations: &[Decl],
    count: ConstructorCount<'_>,
    display: &dyn Fn(&str) -> String,
    context: &str,
) -> Result<()> {
    let has_parameters = declarations.iter().any(|declaration| {
        declaration.name == target
            && matches!(&declaration.kind, DeclKind::Action(parameters, _) if !parameters.is_empty())
    });
    if !has_parameters {
        return Ok(());
    }
    let mut walk = Walk {
        target,
        declarations,
        count,
        calls: BTreeSet::new(),
    };
    let Some((pattern, span)) = walk.statements(step, None) else {
        return Ok(());
    };
    let action = display(target);
    Err(clause.span.error(format!(
        "{context}fair {action} cannot take its instances from the step: the step reaches {action} under the pattern {} at {}:{}:{}, which can fail to match; write each instance as fair {action}(args)",
        pattern_text(pattern, display),
        span.file,
        span.line,
        span.column
    )))
}

struct Walk<'a> {
    target: &'a str,
    declarations: &'a [Decl],
    count: ConstructorCount<'a>,
    calls: BTreeSet<String>,
}

impl<'a> Walk<'a> {
    fn statements(
        &mut self,
        statements: &'a [Stmt],
        under: Option<(&'a Pattern, &'a Span)>,
    ) -> Option<(&'a Pattern, &'a Span)> {
        for statement in statements {
            let found = match &statement.kind {
                StmtKind::Require(_)
                | StmtKind::Assert { .. }
                | StmtKind::Let(..)
                | StmtKind::Next(_)
                | StmtKind::Init(_)
                | StmtKind::Write(_) => None,
                StmtKind::Inline(body) | StmtKind::Choose { binder: None, body } => {
                    self.statements(body, under)
                }
                StmtKind::Choose {
                    binder: Some((_, pattern, _, span)),
                    body,
                } => {
                    let failing = pattern
                        .as_ref()
                        .filter(|pattern| pattern_can_fail(pattern, self.count))
                        .map(|pattern| (pattern, span));
                    self.statements(body, under.or(failing))
                }
                StmtKind::Invoke(invocation) => self.invoke(invocation, under),
            };
            if found.is_some() {
                return found;
            }
        }
        None
    }

    fn invoke(
        &mut self,
        invocation: &'a Expr,
        under: Option<(&'a Pattern, &'a Span)>,
    ) -> Option<(&'a Pattern, &'a Span)> {
        let name = match &invocation.unparenthesized().kind {
            ExprKind::Name(name) => name.clone(),
            ExprKind::Call(callee, _) => call_name(callee)?,
            _ => return None,
        };
        if name == self.target {
            return under;
        }
        let body = self
            .declarations
            .iter()
            .find_map(|declaration| match &declaration.kind {
                DeclKind::Action(_, body) | DeclKind::Branch(_, body)
                    if declaration.name == name =>
                {
                    Some(body)
                }
                _ => None,
            })?;
        if !self.calls.insert(name.clone()) {
            return None;
        }
        let found = self.statements(body, under);
        self.calls.remove(&name);
        found
    }
}

fn pattern_text(pattern: &Pattern, display: &dyn Fn(&str) -> String) -> String {
    match pattern {
        Pattern::Name(name) => display(name),
        Pattern::Tuple(parts) => format!(
            "({})",
            parts
                .iter()
                .map(|part| pattern_text(part, display))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Pattern::Constructor { name, fields, rest } => {
            let mut items = fields
                .iter()
                .map(|field| {
                    if field.named {
                        format!("{}: {}", field.name, field.binding)
                    } else {
                        field.binding.clone()
                    }
                })
                .collect::<Vec<_>>();
            if *rest {
                items.push("..".into());
            }
            format!("{}({})", display(name), items.join(", "))
        }
    }
}
