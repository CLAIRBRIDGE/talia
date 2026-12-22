use super::*;

pub fn name(text: &str, span: &Span) -> Expr {
    Expr {
        kind: ExprKind::Name(text.into()),
        span: span.clone(),
    }
}

pub fn binary(operator: &str, left: Expr, right: Expr, span: &Span) -> Expr {
    Expr {
        kind: ExprKind::Binary(operator.into(), Box::new(left), Box::new(right)),
        span: span.clone(),
    }
}

pub fn set_of(stages: &[SpannedName], span: &Span) -> Expr {
    let span = span.generated("stages");
    let namespace = name("set", &span);
    let callee = Expr {
        kind: ExprKind::Member(Box::new(namespace), "of".into()),
        span: span.clone(),
    };
    let values = stages
        .iter()
        .enumerate()
        .map(|(position, stage)| name(&stage.name, &span.generated(position)))
        .collect();
    Expr {
        kind: ExprKind::Call(Box::new(callee), values),
        span,
    }
}

pub fn stage_read(state: &str, parameter: &str, span: &Span) -> Expr {
    Expr {
        kind: ExprKind::Index(
            Box::new(name(state, &span.generated("state"))),
            Box::new(name(parameter, &span.generated("key"))),
        ),
        span: span.clone(),
    }
}

pub fn generated_declaration(
    name: String,
    name_span: Span,
    kind: DeclKind,
    span: Span,
    public: bool,
) -> Decl {
    Decl {
        name,
        name_span,
        type_parameters: Vec::new(),
        kind,
        span,
        public,
        expectations: Vec::new(),
        allowances: Vec::new(),
        env: false,
        synthetic_eval: false,
        process: None,
    }
}

fn domain(process: &Process, label: &str) -> Expr {
    let mut copy = process.domain.clone();
    crate::modules::source_spans::expr(&mut copy, &mut |span| *span = span.generated(label));
    copy
}

pub fn start_line(process: &Process, start: &SpannedName, parameter: &str) -> Stmt {
    let span = start.span.generated("start");
    let value = Expr {
        kind: ExprKind::Map {
            binders: vec![Binder {
                name: parameter.into(),
                span: span.generated("binder"),
                pattern: None,
                domain: domain(process, "start-set"),
            }],
            value: Box::new(Block {
                bindings: Vec::new(),
                value: name(&start.name, &span.generated("stage")),
                span: span.generated("block"),
            }),
        },
        span: span.generated("value"),
    };
    let state = span.generated("state");
    Stmt {
        kind: StmtKind::Init(Update {
            target: name(&process.state.name, &state),
            value,
            guard: None,
            uniform: false,
            primed: false,
            span: state,
        }),
        span,
    }
}

fn step_choice(process: &Process, parameter: &str, span: &Span) -> StmtKind {
    let span = span.generated("step-group");
    let call = Expr {
        kind: ExprKind::Call(
            Box::new(name(&process.name.name, &span.generated("callee"))),
            vec![name(parameter, &span.generated("argument"))],
        ),
        span: span.clone(),
    };
    StmtKind::Choose {
        binder: Some((
            parameter.into(),
            None,
            domain(process, "step-set"),
            span.generated("binder"),
        )),
        body: vec![Stmt {
            kind: StmtKind::Invoke(call),
            span,
        }],
    }
}

pub fn rewrite_steps(
    processes: &[Process],
    index: &BTreeMap<String, usize>,
    groups: &[Option<String>],
    declarations: &mut [Decl],
) -> Result<()> {
    fn walk(
        body: &mut [Stmt],
        processes: &[Process],
        index: &BTreeMap<String, usize>,
        groups: &[Option<String>],
    ) -> Result<()> {
        for statement in body {
            match &mut statement.kind {
                StmtKind::Invoke(Expr {
                    kind: ExprKind::Name(called),
                    span,
                }) => {
                    let Some(&position) = index.get(called.as_str()) else {
                        continue;
                    };
                    let Some(parameter) = &groups[position] else {
                        return Err(span.error(format!(
                            "process {called} has no group action: each member is env or has other parameters; name the members in step"
                        )));
                    };
                    let span = span.clone();
                    statement.kind = step_choice(&processes[position], parameter, &span);
                }
                StmtKind::Inline(body) | StmtKind::Choose { body, .. } => {
                    walk(body, processes, index, groups)?
                }
                _ => {}
            }
        }
        Ok(())
    }
    for declaration in declarations {
        if let DeclKind::Step(body) = &mut declaration.kind {
            walk(body, processes, index, groups)?;
        }
    }
    Ok(())
}

pub fn reject_other_writes(
    process: &Process,
    declarations: &[Decl],
    members: &BTreeSet<usize>,
) -> Result<()> {
    for (position, declaration) in declarations.iter().enumerate() {
        let body = match &declaration.kind {
            DeclKind::Action(_, body) | DeclKind::Update(_, body) | DeclKind::Step(body)
                if !members.contains(&position) =>
            {
                body
            }
            _ => continue,
        };
        let mut found = Vec::new();
        stage_writes(body, &process.state.name, &mut found);
        if let Some(update) = found.first() {
            return Err(update.span.error(format!(
                "{} is the stage of process {}; only its members write it, with a parameter such as self: {}[S -> T]",
                process.state.name, process.name.name, process.name.name
            )));
        }
    }
    Ok(())
}

pub fn group_parameter(members: &[usize], declarations: &[Decl]) -> Option<String> {
    let mut names = members
        .iter()
        .map(|position| match &declarations[*position].kind {
            DeclKind::Action(parameters, _) => parameters[0].name.clone(),
            _ => unreachable!("a member is an action"),
        });
    let first = names.next()?;
    Some(if names.all(|other| other == first) {
        first
    } else {
        "self".into()
    })
}

fn group_action(
    process: &Process,
    parameter: &str,
    members: &[usize],
    declarations: &[Decl],
) -> Decl {
    let span = process.name.span.generated("group");
    let alternatives = members
        .iter()
        .enumerate()
        .map(|(position, member)| {
            let span = span.generated(position);
            Stmt {
                kind: StmtKind::Invoke(Expr {
                    kind: ExprKind::Call(
                        Box::new(name(&declarations[*member].name, &span.generated("callee"))),
                        vec![name(parameter, &span.generated("argument"))],
                    ),
                    span: span.clone(),
                }),
                span,
            }
        })
        .collect();
    generated_declaration(
        process.name.name.clone(),
        process.name.span.clone(),
        DeclKind::Action(
            vec![Param {
                name: parameter.into(),
                annotation: None,
                span: span.generated("parameter"),
            }],
            vec![Stmt {
                kind: StmtKind::Choose {
                    binder: None,
                    body: alternatives,
                },
                span: span.generated("choose"),
            }],
        ),
        process.keyword.clone(),
        process.public,
    )
}

fn unreached(process: &Process, edges: &[Edge], initial: &BTreeSet<String>) -> Vec<SpannedName> {
    let mut reached = initial.clone();
    for edge in edges {
        for target in &edge.targets {
            if edge.sources.iter().any(|source| source != target) {
                reached.insert(target.clone());
            }
        }
    }
    process
        .stages
        .iter()
        .filter(|stage| !reached.contains(&stage.name))
        .cloned()
        .collect()
}

fn stage_declarations(
    process: &Process,
    edges: &[Edge],
    initial: Option<&BTreeSet<String>>,
) -> [Decl; 2] {
    let mut ty = generated_declaration(
        process.ty.name.clone(),
        process.ty.span.clone(),
        DeclKind::Enum(
            process
                .stages
                .iter()
                .map(|stage| stage.name.clone())
                .collect(),
        ),
        process.keyword.clone(),
        process.public,
    );
    ty.process = Some(Box::new(ProcessStages {
        process: process.name.name.clone(),
        unreached: initial.map_or_else(Vec::new, |initial| unreached(process, edges, initial)),
    }));
    let state = generated_declaration(
        process.state.name.clone(),
        process.state.span.clone(),
        DeclKind::State {
            domain: Some(process.domain.clone()),
            annotation: Some(TypeSyntax {
                name: process.ty.name.clone(),
                args: Vec::new(),
                range: None,
                span: process.ty.span.clone(),
            }),
        },
        process.keyword.clone(),
        process.public,
    );
    [ty, state]
}

pub struct Assembly {
    pub processes: Vec<Process>,
    pub positions: Vec<usize>,
    pub declarations: Vec<Decl>,
    pub members: Vec<Vec<usize>>,
    pub groups: Vec<Option<String>>,
    pub helpers: BTreeMap<usize, Vec<Decl>>,
    pub edges: Vec<Vec<Edge>>,
    pub initial: Vec<Option<BTreeSet<String>>>,
}

pub fn assemble(assembly: Assembly) -> Vec<Decl> {
    let Assembly {
        processes,
        positions,
        declarations,
        members,
        groups,
        mut helpers,
        edges,
        initial,
    } = assembly;
    let mut before = BTreeMap::<usize, Vec<Decl>>::new();
    let mut after = BTreeMap::<usize, Vec<Decl>>::new();
    for (position, process) in processes.iter().enumerate() {
        before
            .entry(positions[position])
            .or_default()
            .extend(stage_declarations(
                process,
                &edges[position],
                initial[position].as_ref(),
            ));
        if let (Some(parameter), Some(last)) = (&groups[position], members[position].last()) {
            after.entry(*last).or_default().push(group_action(
                process,
                parameter,
                &members[position],
                &declarations,
            ));
        }
    }
    let count = declarations.len();
    let mut output = Vec::with_capacity(count + 3 * processes.len());
    for (position, declaration) in declarations.into_iter().enumerate() {
        output.extend(before.remove(&position).unwrap_or_default());
        output.extend(helpers.remove(&position).unwrap_or_default());
        output.push(declaration);
        output.extend(after.remove(&position).unwrap_or_default());
    }
    output.extend(before.remove(&count).unwrap_or_default());
    output
}
