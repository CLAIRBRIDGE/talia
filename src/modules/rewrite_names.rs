use super::*;

const MAPPED_CALLEE: &str = "mapped-callee";

const LIFTED_CALLEE: &str = "lifted-callee";

const LIFTED_BODY: &str = "lifted-body";

pub(crate) fn lifted_function(body: &Block) -> Option<&Expr> {
    let lifted = body
        .span
        .node
        .as_deref()
        .is_some_and(|node| node.ends_with(LIFTED_BODY));
    match &body.value.kind {
        ExprKind::Call(callee, _) if lifted => Some(callee),
        _ => None,
    }
}

pub(crate) fn bare_read_callee(callee: &Span) -> bool {
    callee
        .node
        .as_deref()
        .is_some_and(|node| node.ends_with(MAPPED_CALLEE) || node.ends_with(LIFTED_CALLEE))
}

pub(crate) fn lifted_index(owner: &Span, value: &Span) -> bool {
    value.file == owner.file && value.start == owner.start && value.end == owner.end
}

impl Rewriter<'_> {
    pub(super) fn name(&mut self, expression: &mut Expr, bare: bool) -> Result<()> {
        let primed = matches!(expression.kind, ExprKind::Prime(_));
        let (ExprKind::Name(name) | ExprKind::Prime(name)) = &mut expression.kind else {
            unreachable!("a name or a primed name")
        };
        if self.locals.contains(name) {
            if let Some(local) = self.local_name(name) {
                *name = local;
            }
            return Ok(());
        }
        if let Some(replacement) = self.values.get(name) {
            *expression = replacement.clone();
            if primed {
                expression.kind = ExprKind::After(Box::new(expression.clone()));
            }
            return Ok(());
        }
        if primed
            && let Some((root, member)) = name.split_once('.')
            && let Some(symbol) = self.environment.globals.get(root)
            && !self.environment.globals.contains_key(name)
        {
            *name = format!("{}.{member}", symbol.generated);
        } else if name.contains('.') {
            self.qualified_name(name, &expression.span)?;
        } else {
            if !bare {
                self.star_built_in_call(name, &expression.span)?;
            }
            if bare || !self.hidden_built_in_call(name) {
                self.hidden_name(name, &expression.span, || {
                    let kind = if primed { "state" } else { "name" };
                    format!("unknown {kind} {name}")
                })?;
            }
            self.global_name(name);
        }
        let name = name.clone();
        let Some(index) = self.current_index.clone() else {
            if bare && !primed && !self.fairness_target && self.lift.relations.contains(&name) {
                let callee = Expr {
                    kind: ExprKind::Name(name),
                    span: expression.span.generated(MAPPED_CALLEE),
                };
                expression.kind = ExprKind::Call(Box::new(callee), Vec::new());
            }
            return Ok(());
        };
        if self.lift.reads.contains(&name) {
            *expression = Expr {
                kind: ExprKind::Index(
                    Box::new(Expr {
                        kind: if primed {
                            ExprKind::Prime(name)
                        } else {
                            ExprKind::Name(name)
                        },
                        span: expression.span.generated("indexed-state"),
                    }),
                    Box::new(Expr {
                        kind: ExprKind::Name(index.clone()),
                        span: expression.span.generated(&index),
                    }),
                ),
                span: expression.span.clone(),
            };
        } else if bare && !primed && !self.fairness_target && self.lift.calls.contains(&name) {
            *expression = self.bare_call(&name, &index, &expression.span);
        }
        Ok(())
    }

    pub(super) fn lifted_value_line(&self, value: &Expr) -> bool {
        let ExprKind::Name(name) = &value.kind else {
            return false;
        };
        self.current_index.is_some()
            && !self.locals.contains(name)
            && !self.values.contains_key(name)
            && self.environment.globals.get(name).is_some_and(|symbol| {
                self.lift.reads.contains(&symbol.generated)
                    || self.lift.functions.contains_key(&symbol.generated)
            })
    }

    fn bare_call(&self, name: &str, index: &str, span: &Span) -> Expr {
        let read = |kind: ExprKind, label: String| Expr {
            kind,
            span: span.generated(label),
        };
        let mut arguments = vec![read(ExprKind::Name(index.to_string()), index.to_string())];
        let parameters = self.lift.functions.get(name).map(|count| {
            (0..*count)
                .map(|position| Param {
                    name: format!("$lifted_{position}"),
                    annotation: None,
                    span: span.generated(format_args!("lifted-parameter:{position}")),
                })
                .collect::<Vec<_>>()
        });
        for parameter in parameters.iter().flatten() {
            let label = format!("lifted-argument:{}", parameter.name);
            arguments.push(read(ExprKind::Name(parameter.name.clone()), label));
        }
        let callee = read(ExprKind::Name(name.to_string()), LIFTED_CALLEE.into());
        let Some(parameters) = parameters else {
            return Expr {
                kind: ExprKind::Call(Box::new(callee), arguments),
                span: span.clone(),
            };
        };
        let call = read(
            ExprKind::Call(Box::new(callee), arguments),
            "lifted-call".into(),
        );
        Expr {
            kind: ExprKind::Lambda(
                parameters,
                None,
                Box::new(Block {
                    bindings: Vec::new(),
                    value: call,
                    span: span.generated(LIFTED_BODY),
                }),
            ),
            span: span.clone(),
        }
    }
}
