use crate::ast::{Decl, DeclKind, Expr, ExprKind, Next, Span, Stmt, StmtKind};
use crate::structure::{self, Source, Write};
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CardItem {
    Takes(Takes),
    Let(String, Source),
    Requires(Source),
    Runs(Source),
    Write(CardWrite),
    Branch(String, Vec<CardItem>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Takes {
    pub text: String,
    pub binder: Source,
    pub from: Source,
    pub pattern: &'static str,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CardWrite {
    pub target: String,
    pub operator: String,
    pub value: String,
    pub via: Option<String>,
    pub write: Write,
}

impl CardItem {
    pub fn text(&self) -> String {
        match self {
            CardItem::Takes(takes) => takes.text.clone(),
            CardItem::Let(name, value) => format!("{name} = {}", value.source),
            CardItem::Requires(condition) => condition.source.clone(),
            CardItem::Runs(call) => call.source.clone(),
            CardItem::Write(write) => write.value.clone(),
            CardItem::Branch(label, _) => label.clone(),
        }
    }
}

pub fn action_card(source: &[Decl], action: &str) -> Vec<CardItem> {
    let Some(body) = source
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Action(_, body) | DeclKind::Branch(_, body) if declaration.name == action => {
                Some(body)
            }
            _ => None,
        })
    else {
        return Vec::new();
    };
    let mut items = Vec::new();
    statements(source, body, None, &mut BTreeSet::new(), &mut items);
    items
}

fn statements(
    source: &[Decl],
    body: &[Stmt],
    via: Option<&str>,
    visiting: &mut BTreeSet<String>,
    items: &mut Vec<CardItem>,
) {
    for statement in body {
        match &statement.kind {
            StmtKind::Require(condition) => items.push(CardItem::Requires(Source::of(condition))),
            StmtKind::Assert { .. } => {}
            StmtKind::Let(name, value) => {
                items.push(CardItem::Let(name.clone(), Source::of(value)))
            }
            StmtKind::Invoke(expression) => items.push(CardItem::Runs(Source::of(expression))),
            StmtKind::Inline(body) => statements(source, body, via, visiting, items),
            StmtKind::Choose {
                binder: Some((name, pattern, domain, _)),
                body,
            } => {
                let from = Source::of(domain);
                let binder = structure::binder_text(name, pattern.as_ref());
                let (text, kind) = match pattern {
                    Some(crate::ast::Pattern::Constructor { .. }) => {
                        (format!("{binder} from {}", from.source), "constructor")
                    }
                    Some(crate::ast::Pattern::Tuple(_)) => {
                        (format!("{binder} in {}", from.source), "tuple")
                    }
                    _ => (format!("{name} in {}", from.source), "name"),
                };
                items.push(CardItem::Takes(Takes {
                    text,
                    binder: Source {
                        span: binder_span(&statement.span, domain),
                        source: if kind == "name" { name.clone() } else { binder },
                    },
                    from,
                    pattern: kind,
                }));
                statements(source, body, via, visiting, items);
            }
            StmtKind::Choose { binder: None, body } => {
                let labels = structure::when_labels(statement, body);
                for (index, branch) in body.iter().enumerate() {
                    let label = labels
                        .as_ref()
                        .and_then(|labels| labels.get(index).cloned().flatten());
                    let branch_body = match &branch.kind {
                        StmtKind::Inline(body) => body.as_slice(),
                        _ => std::slice::from_ref(branch),
                    };
                    let branch_body = if label.is_some()
                        && matches!(
                            branch_body.first().map(|s| &s.kind),
                            Some(StmtKind::Require(_))
                        ) {
                        &branch_body[1..]
                    } else {
                        branch_body
                    };
                    let mut inner = Vec::new();
                    statements(source, branch_body, via, visiting, &mut inner);
                    items.push(CardItem::Branch(
                        label.unwrap_or_else(|| format!("alternative {}", index + 1)),
                        inner,
                    ));
                }
            }
            StmtKind::Next(next) => writes(source, next, via, visiting, items),
            StmtKind::Write(update) => items.push(CardItem::Write(write(update, false, via))),
            StmtKind::Init(_) => {}
        }
    }
}

fn writes(
    source: &[Decl],
    next: &Next,
    via: Option<&str>,
    visiting: &mut BTreeSet<String>,
    items: &mut Vec<CardItem>,
) {
    for update in &next.updates {
        items.push(CardItem::Write(write(update, next.conditional, via)));
    }
    for fragment in &next.fragments {
        let ExprKind::Call(callee, _) = &fragment.unparenthesized().kind else {
            continue;
        };
        let ExprKind::Name(name) = &callee.unparenthesized().kind else {
            continue;
        };
        let Some(body) = source
            .iter()
            .find_map(|declaration| match &declaration.kind {
                DeclKind::Update(_, body) if &declaration.name == name => Some(body),
                _ => None,
            })
        else {
            continue;
        };
        if !visiting.insert(name.clone()) {
            continue;
        }
        let mut inner = Vec::new();
        statements(source, body, Some(name), visiting, &mut inner);
        items.extend(
            inner
                .into_iter()
                .filter(|item| matches!(item, CardItem::Write(_))),
        );
        visiting.remove(name);
    }
}

fn write(update: &crate::ast::Update, conditional: bool, via: Option<&str>) -> CardWrite {
    let write = structure::write_item(update, conditional, via);
    let value = if write.operator == "adds" {
        write.value.source.clone()
    } else {
        let (_, assignment) = structure::write_pair(update, conditional);
        assignment
            .split_once(" = ")
            .map(|(_, value)| value.replacen(" if ", "  if ", 1))
            .unwrap_or_else(|| write.value.source.clone())
    };
    CardWrite {
        target: write.target.clone(),
        operator: write.operator.clone(),
        value,
        via: write.via.clone(),
        write,
    }
}

fn binder_span(statement: &Span, domain: &Expr) -> Span {
    const KEYWORD: usize = "choose ".len();
    const IN: usize = " in ".len();
    if domain.span.start < statement.start + KEYWORD + IN {
        return statement.clone();
    }
    Span {
        file: statement.file.clone(),
        line: statement.line,
        column: statement.column + KEYWORD,
        start: statement.start + KEYWORD,
        end: domain.span.start - IN,
        node: None,
    }
}
