use super::*;

pub(super) struct Path {
    pub(super) value: Expr,
    pub(super) call: Option<(String, Vec<String>)>,
    pub(super) binders: Vec<String>,
    pub(super) holder: Option<(String, Vec<String>)>,
}

impl Path {
    fn with_value(self, value: Expr) -> Self {
        Path { value, ..self }
    }
}

pub(super) struct AssertJobs<'n> {
    actions: BTreeMap<String, (Vec<Param>, Vec<Stmt>)>,
    step: Option<(Vec<Stmt>, Span)>,
    states: BTreeSet<String>,
    templates: UpdateTemplates,
    names: &'n NameTable,
}

impl<'n> AssertJobs<'n> {
    pub(super) fn new(declarations: &[Decl], names: &'n NameTable) -> Self {
        let mut actions = BTreeMap::new();
        let mut step = None;
        for declaration in declarations {
            match &declaration.kind {
                DeclKind::Action(parameters, statements)
                | DeclKind::Branch(parameters, statements) => {
                    actions.insert(
                        declaration.name.clone(),
                        (parameters.clone(), statements.clone()),
                    );
                }
                DeclKind::Step(statements) => {
                    step = Some((statements.clone(), declaration.span.clone()))
                }
                _ => {}
            }
        }
        let states = declarations
            .iter()
            .filter(|declaration| matches!(declaration.kind, DeclKind::State { .. }))
            .map(|declaration| declaration.name.clone())
            .collect();
        let templates = declarations
            .iter()
            .filter_map(|declaration| match &declaration.kind {
                DeclKind::Update(parameters, statements) => Some((
                    declaration.name.clone(),
                    (parameters.clone(), statements.clone()),
                )),
                _ => None,
            })
            .collect();
        Self {
            actions,
            step,
            states,
            templates,
            names,
        }
    }

    pub(super) fn step_obligations(&self, target: &str) -> Result<Vec<Path>> {
        let Some((statements, span)) = &self.step else {
            return Ok(Vec::new());
        };
        *self.templates.owner.borrow_mut() = "step".into();
        let relation = relation_for_statements(statements, &self.states, &self.templates, span)?;
        self.obligations(&block_as_expression(relation), target, 0)
    }

    fn obligations(&self, relation: &Expr, target: &str, depth: usize) -> Result<Vec<Path>> {
        let span = relation.span.generated("mapped-assert-call");
        Ok(match &relation.kind {
            ExprKind::Binary(operator, left, right) if operator == "||" => {
                let mut paths = self.obligations(left, target, depth)?;
                paths.extend(self.obligations(right, target, depth)?);
                paths
            }
            ExprKind::Binary(operator, left, right) if operator == "&&" => {
                let mut paths = Vec::new();
                for (side, other) in [(right, left), (left, right)] {
                    for mut path in self.obligations(side, target, depth)? {
                        let value = std::mem::replace(&mut path.value, bool_expr(true, &span));
                        paths.push(path.with_value(binary_expr(
                            "=>",
                            (**other).clone(),
                            value,
                            &span,
                        )));
                    }
                }
                paths
            }
            ExprKind::Parenthesized(inner) => self.obligations(inner, target, depth)?,
            ExprKind::Quant {
                universal: false,
                binder,
                binder_span,
                pattern,
                domain,
                value,
                ..
            } => self
                .obligations(&block_as_expression((**value).clone()), target, depth)?
                .into_iter()
                .map(|mut path| {
                    let inner = std::mem::replace(&mut path.value, bool_expr(true, &span));
                    if depth > 0 {
                        path.binders.insert(0, binder.clone());
                    }
                    path.with_value(universal(
                        binder,
                        binder_span,
                        pattern.clone(),
                        (**domain).clone(),
                        inner,
                        &span,
                    ))
                })
                .collect(),
            ExprKind::Call(callee, arguments) if arguments.is_empty() => match &callee.kind {
                ExprKind::Lambda(parameters, _, block) if parameters.is_empty() => self
                    .obligations(&block.value, target, depth)?
                    .into_iter()
                    .map(|mut path| {
                        let value = std::mem::replace(&mut path.value, bool_expr(true, &span));
                        path.with_value(block_as_expression(Block {
                            bindings: block.bindings.clone(),
                            value,
                            span: span.clone(),
                        }))
                    })
                    .collect(),
                _ => self.call_obligations(relation, target, depth)?,
            },
            ExprKind::Call(..) | ExprKind::Name(_) => {
                self.call_obligations(relation, target, depth)?
            }
            _ => Vec::new(),
        })
    }

    fn call_obligations(&self, call: &Expr, target: &str, depth: usize) -> Result<Vec<Path>> {
        let Some((callee, _)) = called(call) else {
            return Ok(Vec::new());
        };
        if !self.actions.contains_key(callee) {
            return Ok(Vec::new());
        }
        if self.holds(callee, target) {
            return self.helper_paths(call, target, depth);
        }
        self.through_call(call, depth, |statements| {
            *self.templates.owner.borrow_mut() = callee.to_string();
            let relation =
                relation_for_statements(statements, &self.states, &self.templates, &call.span)?;
            self.obligations(&block_as_expression(relation), target, depth + 1)
        })
    }

    fn holds(&self, action: &str, target: &str) -> bool {
        fn visit(statements: &[Stmt], target: &str) -> bool {
            statements.iter().any(|statement| match &statement.kind {
                StmtKind::Assert { name, .. } => name == target,
                StmtKind::Choose { body, .. } | StmtKind::Inline(body) => visit(body, target),
                _ => false,
            })
        }
        self.actions
            .get(action)
            .is_some_and(|(_, statements)| visit(statements, target))
    }

    fn call_label(&self, callee: &str) -> String {
        match self.names.indexed_action_names.get(callee) {
            Some(label) => {
                let mut text = String::new();
                let mut inside = false;
                for character in label.chars() {
                    match character {
                        '[' => {
                            inside = true;
                            text.push_str("[]");
                        }
                        ']' => inside = false,
                        _ if inside => {}
                        _ => text.push(character),
                    }
                }
                text
            }
            None => self.names.display(callee).to_string(),
        }
    }

    fn through_call(
        &self,
        call: &Expr,
        depth: usize,
        inner: impl FnOnce(&[Stmt]) -> Result<Vec<Path>>,
    ) -> Result<Vec<Path>> {
        let Some((callee, arguments)) = called(call) else {
            return Ok(Vec::new());
        };
        let Some((parameters, statements)) = self.actions.get(callee) else {
            return Ok(Vec::new());
        };
        if depth > 32 {
            return Err(call
                .span
                .error("an assert is reached through more than 32 nested calls of actions"));
        }
        let mut statements = statements.clone();
        let mut bound = Vec::new();
        for (parameter, argument) in parameters.iter().zip(arguments) {
            let fresh = format!("${}_call{depth}", parameter.name);
            rename_statements(&mut statements, &parameter.name, &fresh);
            bound.push((fresh, argument.clone()));
        }
        fresh_binders(&mut statements, depth);
        let shown = (
            self.call_label(callee),
            bound
                .iter()
                .map(|(fresh, _)| fresh.clone())
                .collect::<Vec<_>>(),
        );
        let span = call.span.generated("mapped-assert-argument");
        Ok(inner(&statements)?
            .into_iter()
            .map(|mut path| {
                let mut value = std::mem::replace(&mut path.value, bool_expr(true, &span));
                if depth == 0 {
                    path.call = Some(shown.clone());
                }
                if path.holder.is_none() {
                    path.holder = Some(shown.clone());
                }
                for (fresh, argument) in bound.iter().rev() {
                    let domain = set_of(vec![argument.clone()], &span.generated(fresh));
                    value = universal(fresh, &span, None, domain, value, &span.generated(fresh));
                }
                path.with_value(value)
            })
            .collect())
    }

    fn paths(&self, statements: &[Stmt], target: &str, depth: usize) -> Result<Vec<Path>> {
        let mut output = Vec::new();
        for (index, statement) in statements.iter().enumerate() {
            let inner = match &statement.kind {
                StmtKind::Assert {
                    name, condition, ..
                } if name == target => {
                    *self.templates.owner.borrow_mut() = target.to_string();
                    let rest = relation_for_statements(
                        &statements[index + 1..],
                        &self.states,
                        &self.templates,
                        &statement.span,
                    )?;
                    vec![Path {
                        value: binary_expr(
                            "=>",
                            block_as_expression(rest),
                            block_as_expression(condition.clone()),
                            &statement.span,
                        ),
                        call: None,
                        binders: vec![],
                        holder: None,
                    }]
                }
                StmtKind::Choose {
                    binder: Some((binder, pattern, domain, binder_span)),
                    body,
                } => self
                    .paths(body, target, depth)?
                    .into_iter()
                    .map(|mut path| {
                        let value =
                            std::mem::replace(&mut path.value, bool_expr(true, binder_span));
                        if depth > 0 {
                            path.binders.insert(0, binder.clone());
                        }
                        path.with_value(Expr {
                            kind: ExprKind::Quant {
                                universal: true,
                                binder: binder.clone(),
                                binder_span: binder_span.clone(),
                                pattern: pattern.clone(),
                                domain: Box::new(domain.clone()),
                                value: Box::new(Block {
                                    bindings: vec![],
                                    value,
                                    span: binder_span.clone(),
                                }),
                                temporal: false,
                            },
                            span: statement.span.clone(),
                        })
                    })
                    .collect(),
                StmtKind::Choose { binder: None, body } => {
                    let mut inner = Vec::new();
                    for alternative in body {
                        let alternative = std::slice::from_ref(alternative);
                        inner.extend(self.paths(alternative, target, depth)?);
                    }
                    inner
                }
                StmtKind::Inline(body) => self.paths(body, target, depth)?,
                StmtKind::Invoke(call) => self.call_obligations(call, target, depth)?,
                _ => continue,
            };
            let span = statement.span.generated("mapped-assert-prefix");
            for mut path in inner {
                let value = std::mem::replace(&mut path.value, bool_expr(true, &span));
                output.push(path.with_value(self.after_prefix(&statements[..index], value, &span)));
            }
        }
        Ok(output)
    }

    fn helper_paths(&self, call: &Expr, target: &str, depth: usize) -> Result<Vec<Path>> {
        self.through_call(call, depth, |statements| {
            self.paths(statements, target, depth + 1)
        })
    }

    fn after_prefix(&self, prefix: &[Stmt], value: Expr, span: &Span) -> Expr {
        let mut bindings = Vec::new();
        let mut conditions = Vec::new();
        for statement in prefix {
            match &statement.kind {
                StmtKind::Require(condition) => conditions.push(condition.clone()),
                StmtKind::Let(name, expression) => {
                    bindings.push((name.clone(), expression.clone()))
                }
                _ => {}
            }
        }
        let value = if conditions.is_empty() {
            value
        } else {
            binary_expr("=>", combine_relations("&&", conditions, span), value, span)
        };
        block_as_expression(Block {
            bindings,
            value,
            span: span.clone(),
        })
    }
}

fn rename_statements(statements: &mut [Stmt], from: &str, to: &str) {
    use super::index_names::{rename_block, rename_index};
    for statement in statements {
        match &mut statement.kind {
            StmtKind::Require(value) | StmtKind::Invoke(value) => rename_index(value, from, to),
            StmtKind::Let(name, value) => {
                rename_index(value, from, to);
                if name == from {
                    return;
                }
            }
            StmtKind::Assert { condition, .. } => rename_block(condition, from, to),
            StmtKind::Next(next) => {
                for update in &mut next.updates {
                    rename_index(&mut update.target, from, to);
                    rename_index(&mut update.value, from, to);
                    if let Some(guard) = &mut update.guard {
                        rename_index(guard, from, to);
                    }
                }
                next.fragments
                    .iter_mut()
                    .for_each(|fragment| rename_index(fragment, from, to));
            }
            StmtKind::Init(update) | StmtKind::Write(update) => {
                rename_index(&mut update.target, from, to);
                rename_index(&mut update.value, from, to);
            }
            StmtKind::Choose { binder, body } => {
                if let Some((name, _, domain, _)) = binder {
                    rename_index(domain, from, to);
                    if name == from {
                        continue;
                    }
                }
                rename_statements(body, from, to);
            }
            StmtKind::Inline(body) => rename_statements(body, from, to),
        }
    }
}

fn fresh_binders(statements: &mut [Stmt], depth: usize) {
    for index in 0..statements.len() {
        let (head, rest) = statements.split_at_mut(index + 1);
        match &mut head[index].kind {
            StmtKind::Choose {
                binder: Some((name, None, _, _)),
                body,
            } => {
                let fresh = format!("$b{depth}_{name}");
                rename_statements(body, name, &fresh);
                *name = fresh;
                fresh_binders(body, depth);
            }
            StmtKind::Choose {
                binder: Some((_, Some(pattern), _, _)),
                body,
            } => {
                for name in super::index_names::pattern_names_mut(pattern) {
                    let fresh = format!("$b{depth}_{name}");
                    rename_statements(body, name, &fresh);
                    *name = fresh;
                }
                fresh_binders(body, depth);
            }
            StmtKind::Choose { body, .. } | StmtKind::Inline(body) => fresh_binders(body, depth),
            StmtKind::Let(name, _) => {
                let fresh = format!("$b{depth}_{name}");
                rename_statements(rest, name, &fresh);
                *name = fresh;
            }
            _ => {}
        }
    }
}

fn called(call: &Expr) -> Option<(&str, &[Expr])> {
    match &call.kind {
        ExprKind::Name(name) => Some((name.as_str(), &[][..])),
        ExprKind::Call(callee, arguments) => match &callee.kind {
            ExprKind::Name(name) => Some((name.as_str(), arguments.as_slice())),
            _ => None,
        },
        _ => None,
    }
}

fn universal(
    binder: &str,
    binder_span: &Span,
    pattern: Option<Pattern>,
    domain: Expr,
    value: Expr,
    span: &Span,
) -> Expr {
    Expr {
        kind: ExprKind::Quant {
            universal: true,
            binder: binder.to_string(),
            binder_span: binder_span.clone(),
            pattern,
            domain: Box::new(domain),
            value: Box::new(Block {
                bindings: vec![],
                value,
                span: span.clone(),
            }),
            temporal: false,
        },
        span: span.clone(),
    }
}

fn set_of(values: Vec<Expr>, span: &Span) -> Expr {
    Expr {
        kind: ExprKind::Call(
            Box::new(Expr {
                kind: ExprKind::Member(
                    Box::new(Expr {
                        kind: ExprKind::Name("set".into()),
                        span: span.generated("set"),
                    }),
                    "of".into(),
                ),
                span: span.generated("set.of"),
            }),
            values,
        ),
        span: span.generated("call"),
    }
}
