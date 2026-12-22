use super::*;

impl MappedContext<'_> {
    pub(super) fn emit_fairness(&mut self) -> Result<()> {
        for spec in self.template_declarations {
            let DeclKind::Spec { fairness, .. } = &spec.kind else {
                continue;
            };
            for (clause_index, clause) in fairness.iter().enumerate() {
                if let ExprKind::Name(action) = &clause.target.kind {
                    self.emit_fair_values(&spec.name, clause_index, action, &clause.span)?;
                }
                self.emit_framed_fairness(&spec.name, clause_index, clause)?;
                let arguments = match &clause.target.kind {
                    ExprKind::Call(_, arguments) => arguments.as_slice(),
                    _ => &[],
                };
                for (argument_index, argument) in arguments.iter().enumerate() {
                    let mut value = argument.clone();
                    let mut rewrite = Rewriter {
                        environment: &self.environment,
                        locals: self.index_name.iter().cloned().collect(),
                        type_variables: BTreeSet::new(),
                        values: &self.substitutions,
                        types: &self.types,
                        current_index: self.index_name.clone(),
                        lift: &self.lift,
                        write_target: false,
                        initial_write: false,
                        fairness_target: false,
                        value_names: None,
                    };
                    rewrite.expr(&mut value)?;
                    self.names
                        .mapped_instances
                        .get_mut(&self.plan.parsed.name)
                        .expect("mapped instance metadata")
                        .symmetry_fairness
                        .entry(spec.name.clone())
                        .or_default()
                        .push(value.clone());
                    if let (Some(index), Some(domain)) = (&self.index_name, &self.index_domain) {
                        value = Expr {
                            kind: ExprKind::Map {
                                binders: vec![Binder {
                                    name: index.clone(),
                                    span: argument.span.clone(),
                                    pattern: None,
                                    domain: domain.clone(),
                                }],
                                value: Box::new(Block {
                                    bindings: vec![],
                                    value,
                                    span: argument.span.clone(),
                                }),
                            },
                            span: argument.span.clone(),
                        };
                    }
                    let name = format!(
                        "{}__talia_refinement_fair_arg_{}_{}_{}",
                        self.plan.parsed.name,
                        spec.name,
                        clause_index + 1,
                        argument_index + 1
                    );
                    let display = format!(
                        "{}_refinement_fair_arg_{}_{}_{}",
                        self.plan.parsed.name,
                        display_part(&spec.name),
                        clause_index + 1,
                        argument_index + 1
                    );
                    self.names.insert(name.clone(), display.clone(), display);
                    self.declarations.push(Decl {
                        name,
                        name_span: clause.span.clone(),
                        type_parameters: vec![],
                        kind: DeclKind::Derived(value),
                        span: clause.span.clone(),
                        public: false,
                        expectations: vec![],
                        allowances: vec![],
                        env: false,
                        synthetic_eval: false,
                        process: None,
                    });
                }
            }
        }
        Ok(())
    }

    fn emit_framed_fairness(
        &mut self,
        spec: &str,
        clause_index: usize,
        clause: &FairnessClause,
    ) -> Result<()> {
        let action = match &clause.target.kind {
            ExprKind::Name(name) => name.clone(),
            ExprKind::Call(callee, _) => match &callee.kind {
                ExprKind::Name(name) => name.clone(),
                _ => return Ok(()),
            },
            _ => return Ok(()),
        };
        let frame = clause.variables.as_ref().map_or_else(
            || self.state_names.clone(),
            |variables| {
                variables
                    .iter()
                    .map(|variable| variable.name.clone())
                    .collect()
            },
        );
        let declarations = self.template_declarations;
        let instance = self.plan.parsed.name.clone();
        let guard_prefix = format!(
            "{instance}__talia_refinement_fair_guard_{spec}_{}_",
            clause_index + 1
        );
        let accepts = self.emit_step_accepts()?;
        let index = self.index_name.clone();
        let step_accepts = accepts.as_ref().map(|name| StepAccepts {
            name,
            index: index.as_deref(),
            states: &self.state_names,
            takes_action: super::fair_path::step_takes_action(declarations, &action),
        });
        let mut pending = vec![action.clone()];
        let mut seen = BTreeSet::new();
        let mut guards = Vec::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let Some(declaration) = declarations
                .iter()
                .find(|declaration| declaration.name == name)
            else {
                continue;
            };
            let (DeclKind::Action(parameters, statements)
            | DeclKind::Branch(parameters, statements)) = &declaration.kind
            else {
                continue;
            };
            invoked_actions(statements, &mut pending);
            *self.update_templates.owner.borrow_mut() = name.clone();
            let guard = framed_guard_for_statements(
                statements,
                &declaration.span,
                &guard_prefix,
                self.index_name.as_deref(),
                Some((&frame, &self.update_templates, step_accepts.as_ref())),
            )?;
            let guard_name = format!("{guard_prefix}{name}");
            let display = format!(
                "{instance}_refinement_fair_guard_{}_{}_{}",
                display_part(spec),
                clause_index + 1,
                display_part(&name)
            );
            self.names
                .insert(guard_name.clone(), display.clone(), display);
            self.environment.globals.insert(
                guard_name.clone(),
                Symbol {
                    generated: guard_name.clone(),
                    public: false,
                    span: declaration.span.clone(),
                },
            );
            guards.push(self.bool_function(
                guard_name,
                self.indexed_parameters(parameters),
                guard,
                &declaration.span,
            ));
        }
        for guard in guards {
            self.push_helper(guard)?;
        }
        let Some(parameters) = declarations
            .iter()
            .find(|declaration| declaration.name == action)
            .and_then(|declaration| match &declaration.kind {
                DeclKind::Action(parameters, _) | DeclKind::Branch(parameters, _) => {
                    Some(parameters)
                }
                _ => None,
            })
        else {
            return Ok(());
        };
        let span = &clause.span;
        let parameters = parameters
            .iter()
            .enumerate()
            .map(|(index, parameter)| Param {
                name: format!("talia_fair_parameter_{index}"),
                annotation: parameter.annotation.clone(),
                span: parameter.span.clone(),
            })
            .collect::<Vec<_>>();
        let name = |value: &str| Expr {
            kind: ExprKind::Name(value.into()),
            span: span.generated(value),
        };
        let step = Expr {
            kind: ExprKind::Call(
                Box::new(name(&action)),
                parameters
                    .iter()
                    .map(|parameter| name(&parameter.name))
                    .collect(),
            ),
            span: frame_span(span, &action, 3),
        };
        let changes = frame
            .iter()
            .map(|state| {
                let after = Expr {
                    kind: ExprKind::Prime(state.clone()),
                    span: frame_span(span, state, 0),
                };
                let before = Expr {
                    kind: ExprKind::Parenthesized(Box::new(Expr {
                        kind: ExprKind::Name(state.clone()),
                        span: frame_span(span, state, 1),
                    })),
                    span: frame_span(span, state, 1),
                };
                binary_expr("!=", after, before, &frame_span(span, state, 2))
            })
            .collect::<Vec<_>>();
        let value = combine_relations(
            "&&",
            vec![step, combine_relations("||", changes, span)],
            span,
        );
        let helper = format!(
            "{instance}__talia_refinement_fair_action_{spec}_{}",
            clause_index + 1
        );
        let authored = self
            .plan
            .template_names
            .as_ref()
            .map_or(action.as_str(), |names| names.display(&action));
        self.names.insert(
            helper.clone(),
            format!("{instance}.{authored}"),
            format!("{instance}.{authored}"),
        );
        self.names.insert_action_predicate(helper.clone());
        self.environment.globals.insert(
            helper.clone(),
            Symbol {
                generated: helper.clone(),
                public: false,
                span: span.clone(),
            },
        );
        let function = self.bool_function(
            helper,
            self.indexed_parameters(&parameters),
            Block {
                bindings: vec![],
                value,
                span: span.clone(),
            },
            span,
        );
        self.push_helper(function)
    }

    pub(super) fn indexed_parameters(&self, parameters: &[Param]) -> Vec<Param> {
        let mut parameters = parameters.to_vec();
        if let Some(index) = &self.index_name {
            parameters.insert(
                0,
                Param {
                    name: index.clone(),
                    annotation: None,
                    span: self.plan.parsed.span.clone(),
                },
            );
        }
        parameters
    }

    pub(super) fn bool_function(
        &self,
        name: String,
        parameters: Vec<Param>,
        body: Block,
        span: &Span,
    ) -> Decl {
        Decl {
            name,
            name_span: span.clone(),
            type_parameters: vec![],
            kind: DeclKind::Fn(Function {
                parameters,
                result: Some(TypeSyntax {
                    name: "Bool".into(),
                    args: vec![],
                    range: None,
                    span: span.clone(),
                }),
                requires: None,
                decreases: None,
                body,
            }),
            span: span.clone(),
            public: false,
            expectations: vec![],
            allowances: vec![],
            env: false,
            synthetic_eval: false,
            process: None,
        }
    }

    pub(super) fn push_helper(&mut self, declaration: Decl) -> Result<()> {
        let rewritten = rewrite_declaration_configured(
            declaration,
            &self.environment,
            &self.substitutions,
            &self.types,
            self.index_name.clone(),
            &self.lift,
        )?;
        self.declarations.push(rewritten);
        Ok(())
    }
}

pub(super) fn display_part(name: &str) -> String {
    name.replace("__", "_")
}

pub(super) fn invoked_actions(statements: &[Stmt], output: &mut Vec<String>) {
    for statement in statements {
        match &statement.kind {
            StmtKind::Inline(body) | StmtKind::Choose { body, .. } => invoked_actions(body, output),
            StmtKind::Invoke(invocation) => match &invocation.unparenthesized().kind {
                ExprKind::Name(name) => output.push(name.clone()),
                ExprKind::Call(callee, _) => {
                    if let ExprKind::Name(name) = &callee.kind {
                        output.push(name.clone());
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}
