use super::{Rule, declarations, expressions, source::Source};
use crate::ast::*;
use pest::iterators::Pair;

mod next;
pub use next::updates;
use next::*;

pub fn body(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Vec<Stmt>> {
    pair.into_inner()
        .map(|pair| statement(pair, source))
        .collect()
}

pub fn update_body(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Vec<Stmt>> {
    let mut statements = body(pair, source)?;
    fn contains_write(statements: &[Stmt]) -> bool {
        statements.iter().any(|statement| match &statement.kind {
            StmtKind::Write(_) => true,
            StmtKind::Inline(body) | StmtKind::Choose { body, .. } => contains_write(body),
            _ => false,
        })
    }
    let has_writes = statements
        .iter()
        .any(|statement| matches!(statement.kind, StmtKind::Write(_)));
    let direct_calls_only = !statements.is_empty()
        && statements.iter().all(|statement| {
            matches!(statement.kind, StmtKind::Let(..) | StmtKind::Write(_))
                || matches!(
                    &statement.kind,
                    StmtKind::Invoke(Expr {
                        kind: ExprKind::Call(..),
                        ..
                    })
                )
        });
    if contains_write(&statements) && !has_writes {
        return Err(statements
            .iter()
            .find(|statement| matches!(statement.kind, StmtKind::Choose { .. }))
            .unwrap()
            .span
            .error("next is required when an update has require or when"));
    }
    if !has_writes && !direct_calls_only {
        return Ok(statements);
    }
    if statements.iter().any(|statement| {
        matches!(
            statement.kind,
            StmtKind::Require(_)
                | StmtKind::Choose { .. }
                | StmtKind::Inline(_)
                | StmtKind::Next(_)
        )
    }) {
        return Err(statements
            .iter()
            .find(|statement| matches!(statement.kind, StmtKind::Write(_)))
            .unwrap()
            .span
            .error("next is required when an update has require or when"));
    }
    let first_non_let = statements
        .iter()
        .position(|statement| !matches!(statement.kind, StmtKind::Let(..)))
        .unwrap_or(statements.len());
    if statements[first_non_let..]
        .iter()
        .any(|statement| matches!(statement.kind, StmtKind::Let(..)))
    {
        return Err(statements[first_non_let]
            .span
            .error("let lines in a writes-only update must come before its writes"));
    }
    let tail = statements.split_off(first_non_let);
    let mut next = Next {
        updates: Vec::new(),
        authored_updates: Vec::new(),
        fragments: Vec::new(),
        conditional: false,
    };
    let span = tail
        .first()
        .map(|statement| statement.span.clone())
        .unwrap_or_else(|| statements.last().unwrap().span.clone());
    for statement in tail {
        match statement.kind {
            StmtKind::Write(update) => {
                if !update.primed {
                    return Err(update.span.error(
                        "a writes-only update uses primed writes; write the target with ' after its name",
                    ));
                }
                next.updates.push(update);
            }
            StmtKind::Invoke(expression) => next.fragments.push(expression),
            _ => unreachable!("classified writes-only update"),
        }
    }
    statements.push(Stmt {
        kind: StmtKind::Next(Next {
            authored_updates: next.updates.iter().map(authored_write).collect(),
            ..next
        }),
        span,
    });
    Ok(statements)
}

pub fn init_body(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Vec<Stmt>> {
    if pair.as_rule() == Rule::init_call {
        return updates(pair, source, true).map(|updates| {
            updates
                .into_iter()
                .map(|update| Stmt {
                    span: update.span.clone(),
                    kind: StmtKind::Init(update),
                })
                .collect()
        });
    }
    pair.into_inner()
        .map(|pair| match pair.as_rule() {
            Rule::derived_statement => Err(source
                .first_token(pair.as_span())
                .error("derived declarations are top level; inside a block, use let")),
            Rule::init_update => {
                let span = source.first_token(pair.as_span());
                Ok(Stmt {
                    kind: StmtKind::Init(update(pair, source, true)?),
                    span,
                })
            }
            Rule::init_choose => {
                let span = source.first_token(pair.as_span());
                let mut parts = pair.into_inner();
                parts.next();
                let binders = expressions::build_binder_list(parts.next().unwrap(), source)?;
                let body = init_body(parts.next().unwrap(), source)?;
                Ok(Stmt {
                    kind: nested_choices(binders, body, &span),
                    span,
                })
            }
            _ => unreachable!("non-init statement: {:?}", pair.as_rule()),
        })
        .collect()
}

fn statement(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Stmt> {
    let rule = pair.as_rule();
    let span = source.first_token(pair.as_span());
    if rule == Rule::derived_statement {
        return Err(span.error("derived declarations are top level; inside a block, use let"));
    }
    if rule == Rule::when_statement {
        return when_statement(pair, source);
    }
    if rule == Rule::direct_write {
        let update = update(pair.into_inner().next().unwrap(), source, false)?;
        return Ok(Stmt {
            kind: StmtKind::Write(update),
            span,
        });
    }
    let mut parts = pair.into_inner().peekable();
    let kind = if rule == Rule::invocation {
        StmtKind::Invoke(expressions::build(parts.next().unwrap(), source)?.expr)
    } else {
        parts.next();
        match rule {
            Rule::require_statement => {
                StmtKind::Require(expressions::build(parts.next().unwrap(), source)?.expr)
            }
            Rule::assert_statement => {
                let name = parts.next().unwrap();
                StmtKind::Assert {
                    name_span: source.span(name.as_span()),
                    name: name.as_str().into(),
                    condition: declarations::block(parts.next().unwrap(), source)?,
                }
            }
            Rule::let_statement => {
                let name = parts.next().unwrap().as_str().into();
                StmtKind::Let(
                    name,
                    expressions::build(parts.next().unwrap(), source)?.expr,
                )
            }
            Rule::next_statement => StmtKind::Next(next(parts.next().unwrap(), source)?),
            Rule::inline_action => StmtKind::Inline(body(parts.next().unwrap(), source)?),
            Rule::choose_statement => {
                let binders = if parts
                    .peek()
                    .is_some_and(|part| part.as_rule() == Rule::binder_list)
                {
                    Some(expressions::build_binder_list(
                        parts.next().unwrap(),
                        source,
                    )?)
                } else {
                    None
                };
                let body = body(parts.next().unwrap(), source)?;
                if let Some(binders) = binders {
                    nested_choices(binders, body, &span)
                } else {
                    StmtKind::Choose { binder: None, body }
                }
            }
            _ => unreachable!("non-statement rule: {rule:?}"),
        }
    };
    Ok(Stmt { kind, span })
}

fn nested_choices(binders: Vec<Binder>, body: Vec<Stmt>, span: &Span) -> StmtKind {
    let mut body = body;
    let mut binders = binders.into_iter().rev().peekable();
    let mut outer = None;
    while let Some(Binder {
        name,
        span: binder_span,
        pattern,
        domain,
    }) = binders.next()
    {
        let kind = StmtKind::Choose {
            binder: Some((name, pattern, domain, binder_span)),
            body: std::mem::take(&mut body),
        };
        if binders.peek().is_some() {
            body = vec![Stmt {
                kind,
                span: span.clone(),
            }];
        } else {
            outer = Some(kind);
        }
    }
    outer.expect("binder list is nonempty")
}

fn and(left: Expr, right: Expr) -> Expr {
    let span = left.span.through(&right.span);
    Expr {
        kind: ExprKind::Binary("&&".into(), Box::new(left), Box::new(right)),
        span,
    }
}

fn not(expression: Expr) -> Expr {
    let mut expression = expression;
    let span = expression.span.clone();
    let kind = std::mem::replace(&mut expression.kind, ExprKind::Bool(false));
    match kind {
        ExprKind::Binary(operator, left, right) if operator == "in" => Expr {
            span,
            kind: ExprKind::Binary("notin".into(), left, right),
        },
        ExprKind::Parenthesized(inner) if matches!(&inner.kind, ExprKind::Binary(operator, _, _) if operator == "in") =>
        {
            let mut inner = inner;
            let ExprKind::Binary(_, left, right) =
                std::mem::replace(&mut inner.kind, ExprKind::Bool(false))
            else {
                unreachable!()
            };
            Expr {
                span,
                kind: ExprKind::Binary("notin".into(), left, right),
            }
        }
        kind => {
            let expression = Expr {
                kind,
                span: span.clone(),
            };
            Expr {
                span,
                kind: ExprKind::Unary("!".into(), Box::new(expression)),
            }
        }
    }
}

fn when_statement(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Stmt> {
    fn collect(
        pair: Pair<'_, Rule>,
        source: &Source<'_>,
        prior: Vec<Expr>,
        output: &mut Vec<Stmt>,
    ) -> Result<()> {
        let span = source.first_token(pair.as_span());
        let mut parts = pair.into_inner();
        parts.next();
        let condition = expressions::build(parts.next().unwrap(), source)?.expr;
        let branch = body(parts.next().unwrap(), source)?;
        parts.next();
        let otherwise = parts.next().unwrap();
        let mut guard = condition.clone();
        for earlier in &prior {
            guard = and(not(earlier.clone()), guard);
        }
        let mut guarded = vec![Stmt {
            span: guard.span.clone(),
            kind: StmtKind::Require(guard),
        }];
        guarded.extend(branch);
        output.push(Stmt {
            span: span.clone(),
            kind: StmtKind::Inline(guarded),
        });
        let mut prior = prior;
        prior.push(condition);
        if otherwise.as_rule() == Rule::when_statement {
            collect(otherwise, source, prior, output)?;
        } else {
            let mut guard = not(prior[0].clone());
            for earlier in &prior[1..] {
                guard = and(guard, not(earlier.clone()));
            }
            let mut guarded = vec![Stmt {
                span: guard.span.clone(),
                kind: StmtKind::Require(guard),
            }];
            guarded.extend(body(otherwise, source)?);
            output.push(Stmt {
                span,
                kind: StmtKind::Inline(guarded),
            });
        }
        Ok(())
    }
    let span = source.first_token(pair.as_span());
    let mut alternatives = Vec::new();
    collect(pair, source, Vec::new(), &mut alternatives)?;
    Ok(Stmt {
        span,
        kind: StmtKind::Choose {
            binder: None,
            body: alternatives,
        },
    })
}
