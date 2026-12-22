use super::*;

struct Frame {
    parameters: Vec<String>,
    unchanged: Vec<Expr>,
}

fn frame(declaration: &Decl) -> Option<Frame> {
    let (parameters, body) = match &declaration.kind {
        DeclKind::Property(_, body) => (Vec::new(), body),
        DeclKind::Fn(function) => (
            function
                .parameters
                .iter()
                .map(|parameter| parameter.name.clone())
                .collect(),
            &function.body,
        ),
        _ => return None,
    };
    if !body.bindings.is_empty() {
        return None;
    }
    let mut unchanged = Vec::new();
    let mut value = &body.value;
    while let ExprKind::Binary(sign, left, right) = &value.kind
        && sign == "||"
        && frame_key(&value.span)
    {
        unchanged.push((**left).clone());
        value = right;
    }
    (!unchanged.is_empty()).then_some(Frame {
        parameters,
        unchanged,
    })
}

impl FlattenContext<'_, '_> {
    pub(super) fn read_instance_step_invariants(
        &self,
        declarations: &mut [Decl],
        instances: &[DeferredDecl],
    ) -> Result<()> {
        let mut read = BTreeSet::new();
        for declaration in declarations.iter() {
            match &declaration.kind {
                DeclKind::Property(kind, body) if kind == "temporal" || kind == "invariant" => {
                    read.extend(crate::check::scoped::free_names(body));
                }
                DeclKind::Spec {
                    action_constraints, ..
                } => {
                    for clause in action_constraints {
                        let mut visit = |part: &Expr, bound: &crate::check::Bound| {
                            if let Some(name) = crate::check::scoped::free_name(part, bound) {
                                read.insert(name.to_string());
                            }
                            true
                        };
                        let mut bound = crate::check::Bound::default();
                        crate::check::scoped::walk_expr(&clause.value, &mut bound, &mut visit);
                    }
                }
                _ => {}
            }
        }
        let mut frames = BTreeMap::new();
        for body in instances {
            let header = body.header();
            let invariant = match &header.kind {
                DeclKind::Property(kind, _) => kind == "invariant",
                DeclKind::Fn(_) => true,
                _ => false,
            };
            if invariant
                && read.contains(&header.name)
                && let Some(frame) = frame(&body.materialize()?)
            {
                frames.insert(header.name.clone(), frame);
            }
        }
        if frames.is_empty() {
            return Ok(());
        }
        let names = frames.keys().cloned().collect::<BTreeSet<_>>();
        let mut formulas = BTreeMap::<String, Block>::new();
        loop {
            let found = declarations
                .iter()
                .filter(|declaration| !formulas.contains_key(&declaration.name))
                .filter_map(|declaration| match &declaration.kind {
                    DeclKind::Property(kind, body) if kind == "invariant" => {
                        let reads = crate::check::scoped::free_names(body)
                            .iter()
                            .any(|name| names.contains(name) || formulas.contains_key(name));
                        reads.then(|| (declaration.name.clone(), body.clone()))
                    }
                    _ => None,
                })
                .collect::<Vec<_>>();
            if found.is_empty() {
                break;
            }
            formulas.extend(found);
        }
        let angle = |name: &str, arguments: &[Expr], read: &Expr| -> Result<Expr> {
            let error = || read.span.error(STEP_READ_PLACEMENT);
            let frame = frames.get(name).ok_or_else(error)?;
            let (parameters, mut unchanged) = (&frame.parameters, frame.unchanged.clone());
            if parameters.len() != arguments.len() {
                return Err(error());
            }
            let span = read.span.generated("temporal-read");
            let mut used = value_names(unchanged.iter().chain(arguments));
            let mut bindings = Vec::new();
            let mut indexes = Vec::new();
            for (position, (parameter, argument)) in parameters.iter().zip(arguments).enumerate() {
                let fresh = (0..)
                    .map(|count| format!("talia_read_index_{position}_{count}"))
                    .find(|name| !used.contains(name))
                    .expect("an unused name");
                used.insert(fresh.clone());
                for value in &mut unchanged {
                    rename_index(value, parameter, &fresh);
                }
                bindings.push((fresh.clone(), argument.clone()));
                indexes.push(Expr {
                    kind: ExprKind::Name(fresh),
                    span: span.generated(format_args!("index:{position}")),
                });
            }
            let mut value = match &read.kind {
                ExprKind::Call(callee, _) => Expr {
                    kind: ExprKind::Call(callee.clone(), indexes),
                    span: read.span.clone(),
                },
                _ => read.clone(),
            };
            let label = read_label(&read.span);
            for (depth, mut unchanged) in unchanged.into_iter().enumerate().rev() {
                relabel(&mut unchanged, &label);
                let key = span.generated(format_args!("frame:{depth}"));
                value = binary_expr("&&", not_expr(unchanged, &key), value, &key);
            }
            if bindings.is_empty() {
                return Ok(value);
            }
            Ok(block_as_expression(Block {
                bindings,
                value,
                span: span.generated("indexes"),
            }))
        };
        let reads = TemporalReads {
            names: &names,
            angle: &angle,
            formulas: &formulas,
            inside: Default::default(),
            unchanged: None,
            actions: BTreeSet::new(),
            bound: Default::default(),
        };
        for declaration in declarations {
            match &mut declaration.kind {
                DeclKind::Property(kind, body) if kind == "temporal" => reads.property(body)?,
                DeclKind::Property(kind, body) if kind == "invariant" => reads.invariant(body)?,
                DeclKind::Spec {
                    action_constraints, ..
                } => {
                    for clause in action_constraints {
                        reads.action_constraint(&mut clause.value)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}
