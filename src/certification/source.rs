mod expressions;
use expressions::{block_issues, call_name, expression_issues, type_name, value_issues};
mod statements;
use statements::statement_issues;
mod packet;
pub use packet::packet;

use super::{ir::*, scalar_isle};
use crate::{
    ast::{Block, Decl, DeclKind, Expr, ExprKind, Next, Span, Stmt, StmtKind, TypeSyntax, Update},
    check::{self, Checked},
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoverageIssue {
    pub span: Span,
    pub construct: String,
}

fn issue(issues: &mut Vec<CoverageIssue>, span: &Span, construct: impl Into<String>) {
    issues.push(CoverageIssue {
        span: span.clone(),
        construct: construct.into(),
    });
}

pub fn coverage(declarations: &[Decl]) -> Vec<CoverageIssue> {
    let state_names = declarations
        .iter()
        .filter_map(|declaration| {
            matches!(declaration.kind, DeclKind::State { .. }).then_some(declaration.name.clone())
        })
        .collect::<std::collections::BTreeSet<_>>();
    let mut issues = Vec::new();
    if state_names.is_empty() {
        let span = declarations
            .first()
            .map(|declaration| declaration.span.clone())
            .unwrap_or(Span {
                file: "<input>".into(),
                line: 1,
                column: 1,
                start: 0,
                end: 0,
                node: None,
            });
        issue(&mut issues, &span, "model without scalar state");
    }
    let mut specs = 0;
    for declaration in declarations {
        if crate::modules::type_only_parameter_check(declaration) {
            continue;
        }
        for expectation in &declaration.expectations {
            issue(
                &mut issues,
                &expectation.span,
                "checking expectation annotation",
            );
        }
        for allowance in &declaration.allowances {
            issue(
                &mut issues,
                &allowance.span,
                "checking allowance annotation",
            );
        }
        match &declaration.kind {
            DeclKind::State { domain, annotation } => {
                if let Some(domain) = domain {
                    issue(
                        &mut issues,
                        &declaration.span,
                        format!("fixed-domain state `{}`", declaration.name),
                    );
                    expression_issues(domain, &mut issues);
                }
                if let Some(annotation) = annotation
                    && annotation.range.is_some()
                {
                    issue(
                        &mut issues,
                        &annotation.span,
                        format!("declared range on state `{}`", declaration.name),
                    );
                } else if let Some(annotation) = annotation
                    && !matches!(annotation.name.as_str(), "Int" | "Bool")
                {
                    issue(
                        &mut issues,
                        &annotation.span,
                        format!("non-scalar state type `{}`", type_name(annotation)),
                    );
                }
            }
            DeclKind::Init(statements) => {
                for statement in statements {
                    statement_issues(statement, &state_names, true, false, &mut issues);
                }
            }
            DeclKind::Step(statements) => {
                let direct = matches!(
                    statements.as_slice(),
                    [Stmt {
                        kind: StmtKind::Next(_),
                        ..
                    }]
                );
                if !direct {
                    issue(
                        &mut issues,
                        &declaration.span,
                        "step body other than one direct `next`",
                    );
                }
                for statement in statements {
                    statement_issues(statement, &state_names, false, direct, &mut issues);
                }
            }
            DeclKind::Spec {
                alias,
                body,
                fairness: clauses,
                ..
            } => {
                specs += 1;
                if let Ok(fairness) = check::validate_spec(body.as_ref(), alias.as_deref(), clauses)
                {
                    for fairness in fairness {
                        issue(
                            &mut issues,
                            fairness.span,
                            match fairness.kind {
                                check::FairnessKind::Weak => "weak fairness conjunct",
                                check::FairnessKind::Strong => "strong fairness conjunct",
                            },
                        );
                    }
                }
            }
            DeclKind::Enum(_) => issue(
                &mut issues,
                &declaration.span,
                format!("enum declaration `{}`", declaration.name),
            ),
            DeclKind::Record { .. } | DeclKind::Message(_) => issue(
                &mut issues,
                &declaration.span,
                format!("record declaration `{}`", declaration.name),
            ),
            DeclKind::Param(_) => issue(
                &mut issues,
                &declaration.span,
                format!("parameter declaration `{}`", declaration.name),
            ),
            DeclKind::Const(expression, _) => {
                issue(
                    &mut issues,
                    &declaration.span,
                    format!("constant declaration `{}`", declaration.name),
                );
                expression_issues(expression, &mut issues);
            }
            DeclKind::Derived(expression) => {
                issue(
                    &mut issues,
                    &declaration.span,
                    format!("derived declaration `{}`", declaration.name),
                );
                expression_issues(expression, &mut issues);
            }
            DeclKind::Fn(function) => {
                issue(
                    &mut issues,
                    &declaration.span,
                    format!("helper function declaration `{}`", declaration.name),
                );
                if let Some(requires) = &function.requires {
                    expression_issues(requires, &mut issues);
                }
                if let Some(decreases) = &function.decreases {
                    expression_issues(decreases, &mut issues);
                }
                block_issues(&function.body, &mut issues);
            }
            DeclKind::Action(_, body) => {
                issue(
                    &mut issues,
                    &declaration.span,
                    format!("named action declaration `{}`", declaration.name),
                );
                for statement in body {
                    statement_issues(statement, &state_names, false, false, &mut issues);
                }
            }
            DeclKind::Update(_, body) => {
                issue(
                    &mut issues,
                    &declaration.span,
                    format!("update-fragment declaration `{}`", declaration.name),
                );
                for statement in body {
                    statement_issues(statement, &state_names, false, false, &mut issues);
                }
            }
            DeclKind::Branch(_, body) => {
                issue(
                    &mut issues,
                    &declaration.span,
                    format!("branch declaration `{}`", declaration.name),
                );
                for statement in body {
                    statement_issues(statement, &state_names, false, false, &mut issues);
                }
            }
            DeclKind::Property(kind, body) => {
                issue(
                    &mut issues,
                    &declaration.span,
                    if kind == "invariant" && check::block_reads_after(body) {
                        "step invariant".into()
                    } else {
                        format!("{kind} property declaration `{}`", declaration.name)
                    },
                );
                block_issues(body, &mut issues);
            }
            DeclKind::Assume(body) => {
                issue(
                    &mut issues,
                    &declaration.span,
                    format!("assumption declaration `{}`", declaration.name),
                );
                block_issues(body, &mut issues);
            }
            DeclKind::Scenario { values, .. } => {
                issue(
                    &mut issues,
                    &declaration.span,
                    format!("scenario declaration `{}`", declaration.name),
                );
                for (_, value) in values {
                    expression_issues(value, &mut issues);
                }
            }
        }
    }
    if specs != 1 {
        let span = declarations
            .first()
            .map(|declaration| declaration.span.clone())
            .unwrap_or(Span {
                file: "<input>".into(),
                line: 1,
                column: 1,
                start: 0,
                end: 0,
                node: None,
            });
        issue(
            &mut issues,
            &span,
            format!("{specs} execution specs (exactly one is required)"),
        );
    }
    issues
}
