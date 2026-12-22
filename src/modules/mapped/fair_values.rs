use super::*;

impl MappedContext<'_> {
    pub(super) fn emit_fair_values(
        &mut self,
        spec: &str,
        clause_index: usize,
        action: &str,
        span: &Span,
    ) -> Result<()> {
        let declarations = self.template_declarations;
        let arity = declarations
            .iter()
            .find(|declaration| declaration.name == action)
            .map_or(0, |declaration| match &declaration.kind {
                DeclKind::Action(parameters, _) | DeclKind::Branch(parameters, _) => {
                    parameters.len()
                }
                _ => 0,
            });
        let Some(step) = declarations
            .iter()
            .find_map(|declaration| match &declaration.kind {
                DeclKind::Step(statements) => Some(statements),
                _ => None,
            })
        else {
            return Ok(());
        };
        if arity == 0 {
            return Ok(());
        }
        let mut search = FairValues {
            target: action,
            arity,
            origin: span,
            sets: Vec::new(),
            complete: true,
            generated: 0,
            read: value_names(self.substitutions.values()),
        };
        self.fair_values(
            step,
            &self.substitutions,
            &mut Vec::new(),
            &mut BTreeSet::new(),
            false,
            &mut search,
        )?;
        if !search.complete {
            return Ok(());
        }
        let mut sets = std::mem::take(&mut search.sets).into_iter();
        let Some(first) = sets.next() else {
            return Ok(());
        };
        let mut value = sets.fold(first, |left, right| {
            let origin = search.span();
            binary_expr("union", left, right, &origin)
        });
        if let (Some(index), Some(domain)) = (&self.index_name, &self.index_domain) {
            let origin = search.span();
            value = Expr {
                kind: ExprKind::Map {
                    binders: vec![Binder {
                        name: index.clone(),
                        span: origin.clone(),
                        pattern: None,
                        domain: domain.clone(),
                    }],
                    value: Box::new(Block {
                        bindings: vec![],
                        value,
                        span: origin.clone(),
                    }),
                },
                span: origin,
            };
        }
        let suffix = format!(
            "{}_refinement_fair_values_{}_{}",
            self.plan.parsed.name,
            super::fairness::display_part(spec),
            clause_index + 1
        );
        let name = format!(
            "{}__talia_refinement_fair_values_{spec}_{}",
            self.plan.parsed.name,
            clause_index + 1
        );
        self.names.insert(name.clone(), suffix.clone(), suffix);
        self.declarations.push(Decl {
            name,
            name_span: span.clone(),
            type_parameters: vec![],
            kind: DeclKind::Derived(value),
            span: span.clone(),
            public: false,
            expectations: vec![],
            allowances: vec![],
            env: false,
            synthetic_eval: false,
            process: None,
        });
        Ok(())
    }

    fn fair_value_expr(&self, value: &Expr, values: &BTreeMap<String, Expr>) -> Result<Expr> {
        let mut value = value.clone();
        let mut rewrite = Rewriter {
            environment: &self.environment,
            locals: self.index_name.iter().cloned().collect(),
            type_variables: BTreeSet::new(),
            values,
            types: &self.types,
            current_index: self.index_name.clone(),
            lift: &self.lift,
            write_target: false,
            initial_write: false,
            fairness_target: false,
            value_names: None,
        };
        rewrite.expr(&mut value)?;
        Ok(value)
    }

    fn fair_values(
        &self,
        statements: &[Stmt],
        values: &BTreeMap<String, Expr>,
        binders: &mut Vec<Binder>,
        calls: &mut BTreeSet<String>,
        opaque: bool,
        search: &mut FairValues<'_>,
    ) -> Result<()> {
        let mut values = values.clone();
        for statement in statements {
            match &statement.kind {
                StmtKind::Require(_)
                | StmtKind::Assert { .. }
                | StmtKind::Next(_)
                | StmtKind::Init(_)
                | StmtKind::Write(_) => {}
                StmtKind::Let(name, value) => {
                    let value = self.fair_value_expr(value, &values)?;
                    values.insert(name.clone(), value);
                }
                StmtKind::Inline(body) => {
                    self.fair_values(body, &values, binders, calls, opaque, search)?
                }
                StmtKind::Choose { binder: None, body } => {
                    for branch in body {
                        self.fair_values(
                            std::slice::from_ref(branch),
                            &values,
                            binders,
                            calls,
                            opaque,
                            search,
                        )?;
                    }
                }
                StmtKind::Choose {
                    binder: Some((name, binder_pattern, domain, span)),
                    body,
                } => {
                    let generated = search.binder();
                    let domain = self.fair_value_expr(domain, &values)?;
                    binders.push(Binder {
                        name: generated.clone(),
                        span: span.clone(),
                        pattern: None,
                        domain,
                    });
                    let bound = Expr {
                        kind: ExprKind::Name(generated),
                        span: span.clone(),
                    };
                    let mut inner = values.clone();
                    let mut names = Vec::new();
                    let opaque = match binder_pattern {
                        None => {
                            inner.insert(name.clone(), bound);
                            opaque
                        }
                        Some(binder_pattern @ Pattern::Tuple(_)) => {
                            opaque || !search.tuple_names(binder_pattern, bound, &mut names)
                        }
                        Some(_) => true,
                    };
                    inner.extend(names);
                    self.fair_values(body, &inner, binders, calls, opaque, search)?;
                    binders.pop();
                }
                StmtKind::Invoke(invocation) => {
                    let (name, arguments) = match &invocation.unparenthesized().kind {
                        ExprKind::Name(name) => (name.clone(), &[][..]),
                        ExprKind::Call(callee, arguments) => {
                            let ExprKind::Name(name) = &callee.kind else {
                                search.complete = false;
                                continue;
                            };
                            (name.clone(), arguments.as_slice())
                        }
                        _ => {
                            search.complete = false;
                            continue;
                        }
                    };
                    let arguments = arguments
                        .iter()
                        .map(|argument| self.fair_value_expr(argument, &values))
                        .collect::<Result<Vec<_>>>()?;
                    if name == search.target {
                        if opaque || arguments.len() != search.arity {
                            search.complete = false;
                            continue;
                        }
                        let set = search.set(binders, arguments);
                        search.sets.push(set);
                        continue;
                    }
                    let Some(declaration) = self
                        .template_declarations
                        .iter()
                        .find(|declaration| declaration.name == name)
                    else {
                        search.complete = false;
                        continue;
                    };
                    let (DeclKind::Action(parameters, body) | DeclKind::Branch(parameters, body)) =
                        &declaration.kind
                    else {
                        continue;
                    };
                    if !calls.insert(name.clone()) {
                        search.complete = false;
                        continue;
                    }
                    let mut inner = self.substitutions.clone();
                    for (parameter, value) in parameters.iter().zip(arguments) {
                        inner.insert(parameter.name.clone(), value);
                    }
                    self.fair_values(body, &inner, binders, calls, opaque, search)?;
                    calls.remove(&name);
                }
            }
        }
        Ok(())
    }
}

struct FairValues<'a> {
    target: &'a str,
    arity: usize,
    origin: &'a Span,
    sets: Vec<Expr>,
    complete: bool,
    generated: usize,
    read: BTreeSet<String>,
}

impl FairValues<'_> {
    fn binder(&mut self) -> String {
        loop {
            self.generated += 1;
            let name = format!("talia_fair_value_{}", self.generated);
            if !self.read.contains(&name) {
                return name;
            }
        }
    }

    fn span(&mut self) -> Span {
        self.generated += 1;
        Span {
            end: self.origin.start,
            ..self
                .origin
                .generated(format_args!("fair-value:{}", self.generated))
        }
    }

    fn tuple_names(
        &mut self,
        pattern: &Pattern,
        value: Expr,
        names: &mut Vec<(String, Expr)>,
    ) -> bool {
        match pattern {
            Pattern::Name(name) if name == "_" => true,
            Pattern::Name(name) if name.starts_with(|first: char| first.is_ascii_uppercase()) => {
                false
            }
            Pattern::Name(name) => {
                names.push((name.clone(), value));
                true
            }
            Pattern::Tuple(parts) => parts.iter().enumerate().all(|(position, part)| {
                let element = Expr {
                    kind: ExprKind::Position(Box::new(value.clone()), position),
                    span: self.span(),
                };
                self.tuple_names(part, element, names)
            }),
            Pattern::Constructor { .. } => false,
        }
    }

    fn set(&mut self, binders: &[Binder], mut arguments: Vec<Expr>) -> Expr {
        let value = if arguments.len() == 1 {
            arguments.remove(0)
        } else {
            Expr {
                kind: ExprKind::Tuple(arguments),
                span: self.span(),
            }
        };
        let mut binders = binders.to_vec();
        if binders.is_empty() {
            let bound = |span: Span| Expr {
                kind: ExprKind::Int("1".into()),
                span,
            };
            let (low, high, range) = (self.span(), self.span(), self.span());
            binders.push(Binder {
                name: self.binder(),
                span: range.clone(),
                pattern: None,
                domain: binary_expr("..", bound(low), bound(high), &range),
            });
        }
        Expr {
            kind: ExprKind::SetMap {
                binders,
                value: Box::new(value),
                predicate: None,
            },
            span: self.span(),
        }
    }
}
