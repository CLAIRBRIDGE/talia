use super::fairness::invoked_actions;
use super::*;

struct StepPath<'a> {
    index: Option<&'a str>,
    next_values: &'a [(String, Param)],
    templates: &'a UpdateTemplates,
    actions: &'a BTreeMap<String, String>,
}

impl StepPath<'_> {
    fn parameter(&self, parameter: &Param, span: &Span) -> Expr {
        Expr {
            kind: ExprKind::Name(parameter.name.clone()),
            span: frame_span(span, &parameter.name, 1),
        }
    }

    fn invoke(&self, invocation: &Expr) -> Expr {
        let span = &invocation.span;
        let (name, arguments) = match &invocation.unparenthesized().kind {
            ExprKind::Name(name) => (name, &[][..]),
            ExprKind::Call(callee, arguments) => match &callee.kind {
                ExprKind::Name(name) => (name, arguments.as_slice()),
                _ => return bool_expr(true, span),
            },
            _ => return bool_expr(true, span),
        };
        let Some(callee) = self.actions.get(name) else {
            return bool_expr(true, span);
        };
        let mut passed = Vec::new();
        if let Some(index) = self.index {
            passed.push(Expr {
                kind: ExprKind::Name(index.into()),
                span: span.generated(index),
            });
        }
        passed.extend_from_slice(arguments);
        passed.extend(
            self.next_values
                .iter()
                .map(|(_, parameter)| self.parameter(parameter, span)),
        );
        Expr {
            kind: ExprKind::Call(
                Box::new(Expr {
                    kind: ExprKind::Name(callee.clone()),
                    span: span.generated(format_args!("callee:{callee}")),
                }),
                passed,
            ),
            span: span.clone(),
        }
    }

    fn statements(&self, statements: &[Stmt], span: &Span) -> Result<Block> {
        let mut bindings = Vec::new();
        let mut conditions = Vec::new();
        let mut terminal = None;
        for statement in statements {
            match &statement.kind {
                StmtKind::Require(value) => conditions.push(value.clone()),
                StmtKind::Assert { .. } => {}
                StmtKind::Let(name, value) => bindings.push((name.clone(), value.clone())),
                StmtKind::Next(next) => {
                    terminal = Some(next_values_for_updates(
                        next,
                        self.next_values,
                        self.templates,
                        &statement.span,
                    )?);
                }
                StmtKind::Invoke(invocation) => terminal = Some(self.invoke(invocation)),
                StmtKind::Inline(body) => {
                    let nested = self.statements(body, &statement.span)?;
                    terminal = Some(block_as_expression(nested));
                }
                StmtKind::Choose { binder: None, body } => {
                    let alternatives = body
                        .iter()
                        .map(|alternative| {
                            let nested = self
                                .statements(std::slice::from_ref(alternative), &alternative.span)?;
                            Ok(block_as_expression(nested))
                        })
                        .collect::<Result<Vec<_>>>()?;
                    terminal = Some(combine_relations("||", alternatives, &statement.span));
                }
                StmtKind::Choose {
                    binder: Some((name, pattern, domain, binder_span)),
                    body,
                } => {
                    let nested = self.statements(body, &statement.span)?;
                    terminal = Some(Expr {
                        kind: ExprKind::Quant {
                            universal: false,
                            binder: name.clone(),
                            binder_span: binder_span.clone(),
                            pattern: pattern.clone(),
                            domain: Box::new(domain.clone()),
                            value: Box::new(nested),
                            temporal: false,
                        },
                        span: statement.span.clone(),
                    });
                }
                StmtKind::Init(_) | StmtKind::Write(_) => {
                    return Err(statement
                        .span
                        .error("internal error: unexpected write in the abstract step"));
                }
            }
        }
        conditions.push(terminal.unwrap_or_else(|| bool_expr(false, span)));
        Ok(Block {
            bindings,
            value: combine_relations("&&", conditions, span),
            span: span.clone(),
        })
    }
}

fn actions_invoked_from(declarations: &[Decl], statements: &[Stmt]) -> BTreeSet<String> {
    let mut pending = Vec::new();
    invoked_actions(statements, &mut pending);
    let mut seen = BTreeSet::new();
    while let Some(name) = pending.pop() {
        for declaration in declarations.iter().filter(|item| item.name == name) {
            if let DeclKind::Action(_, body) | DeclKind::Branch(_, body) = &declaration.kind
                && seen.insert(name.clone())
            {
                invoked_actions(body, &mut pending);
            }
        }
    }
    seen
}

pub(super) fn step_takes_action(declarations: &[Decl], action: &str) -> bool {
    fn takes(statements: &[Stmt], action: &str) -> bool {
        let [statement] = statements else {
            return false;
        };
        match &statement.kind {
            StmtKind::Invoke(invocation) => {
                matches!(&invocation.unparenthesized().kind, ExprKind::Name(name) if name == action)
            }
            StmtKind::Inline(body) => takes(body, action),
            StmtKind::Choose { binder: None, body } => body
                .iter()
                .any(|alternative| takes(std::slice::from_ref(alternative), action)),
            _ => false,
        }
    }
    let parameterless = declarations
        .iter()
        .find(|declaration| declaration.name == action)
        .is_some_and(|declaration| {
            matches!(
                &declaration.kind,
                DeclKind::Action(parameters, _) | DeclKind::Branch(parameters, _)
                    if parameters.is_empty()
            )
        });
    parameterless
        && declarations.iter().any(|declaration| {
            matches!(&declaration.kind, DeclKind::Step(statements) if takes(statements, action))
        })
}

fn generated_part(position: usize, name: &str) -> String {
    format!("{position}_{}", name.replace("__", "_"))
}

impl MappedContext<'_> {
    pub(super) fn emit_step_accepts(&mut self) -> Result<Option<String>> {
        let declarations = self.template_declarations;
        let Some((statements, span)) =
            declarations
                .iter()
                .find_map(|declaration| match &declaration.kind {
                    DeclKind::Step(statements) => Some((statements, &declaration.span)),
                    _ => None,
                })
        else {
            return Ok(None);
        };
        let instance = self.plan.parsed.name.clone();
        let accepts = format!("{instance}__talia_refinement_fair_step");
        if self.environment.globals.contains_key(&accepts) {
            return Ok(Some(accepts));
        }
        let prefix = format!("{accepts}_");
        let next_values = self
            .state_names
            .iter()
            .enumerate()
            .map(|(position, state)| {
                let parameter = Param {
                    name: format!("talia_next_{}", generated_part(position, state)),
                    annotation: None,
                    span: frame_span(span, state, 4),
                };
                (state.clone(), parameter)
            })
            .collect::<Vec<_>>();
        let parameters = next_values
            .iter()
            .map(|(_, parameter)| parameter.clone())
            .collect::<Vec<_>>();
        let actions = actions_invoked_from(declarations, statements)
            .into_iter()
            .enumerate()
            .map(|(position, name)| {
                let function = format!("{prefix}{}", generated_part(position, &name));
                (name, function)
            })
            .collect::<BTreeMap<_, _>>();
        let index = self.index_name.clone();
        let mut helpers = Vec::new();
        {
            let path = StepPath {
                index: index.as_deref(),
                next_values: &next_values,
                templates: &self.update_templates,
                actions: &actions,
            };
            for declaration in declarations {
                let (DeclKind::Action(own, body) | DeclKind::Branch(own, body)) = &declaration.kind
                else {
                    continue;
                };
                if let Some(function) = actions.get(&declaration.name) {
                    *self.update_templates.owner.borrow_mut() = declaration.name.clone();
                    let mut all = own.clone();
                    all.extend_from_slice(&parameters);
                    helpers.push((
                        function.clone(),
                        all,
                        path.statements(body, &declaration.span)?,
                        declaration.span.clone(),
                    ));
                }
            }
            helpers.push((
                accepts.clone(),
                parameters.clone(),
                path.statements(statements, span)?,
                span.clone(),
            ));
        }
        for (name, _, _, span) in &helpers {
            let display = name.replacen("__talia_", "_", 1);
            self.names.insert(name.clone(), display.clone(), display);
            self.environment.globals.insert(
                name.clone(),
                Symbol {
                    generated: name.clone(),
                    public: false,
                    span: span.clone(),
                },
            );
        }
        for (name, all, body, span) in helpers {
            let function = self.bool_function(name, self.indexed_parameters(&all), body, &span);
            self.push_helper(function)?;
        }
        Ok(Some(accepts))
    }
}
