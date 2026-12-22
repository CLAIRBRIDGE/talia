use crate::ast::{Decl, DeclKind, Expr, ExprKind, Next, Span, Stmt, StmtKind, Update};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

mod expressions;
mod writes;
pub use expressions::{binder_text, expression_text};
use writes::*;
#[allow(unused_imports)]
pub(crate) use writes::{primed, union_added, write_item, write_pair};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct DeltaGroup {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub via: Option<String>,
    pub writes: Vec<String>,
    #[serde(skip)]
    pub assignments: Vec<String>,
    #[serde(skip)]
    pub items: Vec<Write>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Source {
    pub source: String,
    pub span: Span,
}

impl Source {
    pub fn of(expression: &Expr) -> Self {
        Source {
            source: expression_text(expression),
            span: expression.span.clone(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Write {
    pub target: String,
    pub operator: String,
    pub value: Source,
    pub via: Option<String>,
    pub condition: Option<Source>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Edge {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub condition: Option<String>,
    #[serde(skip)]
    pub condition_span: Option<Span>,
    pub delta: Vec<DeltaGroup>,
    pub next: Span,
}

pub(crate) struct Index {
    actions: BTreeMap<String, Vec<Edge>>,
    spans: BTreeMap<(String, usize, usize), Edge>,
}
impl Index {
    pub(crate) fn new(declarations: &[Decl]) -> Self {
        let updates = update_bodies(declarations);
        let mut result = Self {
            actions: BTreeMap::new(),
            spans: BTreeMap::new(),
        };
        for declaration in declarations {
            let body = match &declaration.kind {
                DeclKind::Action(_, body)
                | DeclKind::Branch(_, body)
                | DeclKind::Update(_, body)
                | DeclKind::Step(body) => body,
                _ => continue,
            };
            let edges = edges_in_body(body, None, &updates);
            for edge in &edges {
                result
                    .spans
                    .entry((edge.next.file.clone(), edge.next.start, edge.next.end))
                    .or_insert_with(|| edge.clone());
            }
            if matches!(
                declaration.kind,
                DeclKind::Action(..) | DeclKind::Branch(..)
            ) {
                result
                    .actions
                    .entry(declaration.name.clone())
                    .or_insert(edges);
            }
        }
        result
    }
    pub(crate) fn edge_at(&self, next: &Span) -> Option<&Edge> {
        self.spans.get(&(next.file.clone(), next.start, next.end))
    }
    pub(crate) fn action_edges(&self, name: &str) -> &[Edge] {
        self.actions.get(name).map_or(&[], Vec::as_slice)
    }
}

pub fn action_edges(declarations: &[Decl], action: &str) -> Vec<Edge> {
    let updates = update_bodies(declarations);
    declarations
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Action(_, body) | DeclKind::Branch(_, body) if declaration.name == action => {
                Some(edges_in_body(body, None, &updates))
            }
            _ => None,
        })
        .unwrap_or_default()
}

pub fn edge_at(declarations: &[Decl], next: &Span) -> Option<Edge> {
    let updates = update_bodies(declarations);
    declarations
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Action(_, body) | DeclKind::Branch(_, body) | DeclKind::Update(_, body) => {
                edges_in_body(body, None, &updates)
                    .into_iter()
                    .find(|edge| same_span(&edge.next, next))
            }
            _ => None,
        })
}

pub fn change_via(edge: &Edge, path: &str) -> Option<String> {
    let root = path.split('[').next().unwrap_or(path);
    let mut labels = edge
        .delta
        .iter()
        .filter(|group| group.writes.iter().any(|write| write_root(write) == root))
        .map(|group| group.via.clone())
        .collect::<BTreeSet<_>>();
    (labels.len() == 1)
        .then(|| labels.pop_first().flatten())
        .flatten()
}

pub fn edge_label(condition: Option<&str>) -> String {
    condition
        .map(|condition| format!("[{condition}]"))
        .unwrap_or_else(|| "[always]".into())
}

pub fn delta_text(delta: &[DeltaGroup]) -> String {
    if delta.is_empty() {
        return "Δ (no writes)".into();
    }
    delta
        .iter()
        .map(|group| {
            let via = group
                .via
                .as_ref()
                .map(|name| format!(" via {name}"))
                .unwrap_or_default();
            format!("Δ {}{via}", group.writes.join(", "))
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn update_bodies(declarations: &[Decl]) -> BTreeMap<&str, &[Stmt]> {
    declarations
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::Update(_, body) => Some((declaration.name.as_str(), body.as_slice())),
            _ => None,
        })
        .collect()
}

fn edges_in_body(
    body: &[Stmt],
    condition: Option<(String, Span)>,
    updates: &BTreeMap<&str, &[Stmt]>,
) -> Vec<Edge> {
    let Some(selection) = body.iter().find(|statement| {
        !matches!(
            statement.kind,
            StmtKind::Require(_) | StmtKind::Assert { .. } | StmtKind::Let(..)
        )
    }) else {
        return Vec::new();
    };
    match &selection.kind {
        StmtKind::Next(next) => vec![Edge {
            condition: condition.as_ref().map(|(text, _)| text.clone()),
            condition_span: condition.map(|(_, span)| span),
            delta: delta(next, updates),
            next: selection.span.clone(),
        }],
        StmtKind::Inline(body) => edges_in_body(body, condition, updates),
        StmtKind::Choose { binder: None, body } => {
            let branch_labels = when_label_sources(selection, body);
            body.iter()
                .enumerate()
                .flat_map(|(index, branch)| match &branch.kind {
                    StmtKind::Inline(branch) => edges_in_body(
                        branch,
                        branch_labels
                            .as_ref()
                            .and_then(|labels| labels.get(index).cloned())
                            .flatten()
                            .or_else(|| condition.clone()),
                        updates,
                    ),
                    _ => edges_in_body(std::slice::from_ref(branch), condition.clone(), updates),
                })
                .collect()
        }
        StmtKind::Choose {
            binder: Some(_),
            body,
        } => edges_in_body(body, condition, updates),
        StmtKind::Invoke(_) => Vec::new(),
        StmtKind::Require(_)
        | StmtKind::Assert { .. }
        | StmtKind::Let(..)
        | StmtKind::Init(_)
        | StmtKind::Write(_) => Vec::new(),
    }
}

pub(crate) fn when_labels(selection: &Stmt, branches: &[Stmt]) -> Option<Vec<Option<String>>> {
    Some(
        when_label_sources(selection, branches)?
            .into_iter()
            .map(|label| label.map(|(text, _)| text))
            .collect(),
    )
}

pub(crate) fn when_label_sources(
    selection: &Stmt,
    branches: &[Stmt],
) -> Option<Vec<Option<(String, Span)>>> {
    let first = branches.first()?;
    if first.span.start != selection.span.start {
        return None;
    }
    let guards = branches
        .iter()
        .map(|branch| match &branch.kind {
            StmtKind::Inline(body) => body.first().and_then(|statement| match &statement.kind {
                StmtKind::Require(expression) => Some(expression),
                _ => None,
            }),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let mut prior = Vec::<String>::new();
    let mut labels = Vec::new();
    for (index, guard) in guards.iter().enumerate() {
        let spanned = and_terms(guard);
        let terms = spanned
            .iter()
            .map(|(text, _)| text.clone())
            .collect::<Vec<_>>();
        let expected_prefix = prior
            .iter()
            .map(|condition| {
                condition.split_once(" in ").map_or_else(
                    || format!("!({condition})"),
                    |(left, right)| format!("{left} notin {right}"),
                )
            })
            .collect::<Vec<_>>();
        if terms.len() == expected_prefix.len() + 1
            && terms[..expected_prefix.len()] == expected_prefix
        {
            let (condition, span) = spanned.last().unwrap().clone();
            prior.push(condition.clone());
            labels.push(Some((condition, span)));
        } else if index + 1 == guards.len() && terms == expected_prefix && !prior.is_empty() {
            labels.push(Some(("else".into(), guard.span.clone())));
        } else {
            return None;
        }
    }
    Some(labels)
}

fn and_terms(expression: &Expr) -> Vec<(String, Span)> {
    match &expression.unparenthesized().kind {
        ExprKind::Binary(operator, left, right) if operator == "&&" => {
            let mut terms = and_terms(left);
            terms.extend(and_terms(right));
            terms
        }
        ExprKind::Unary(operator, value) if operator == "!" => {
            vec![(
                format!("!({})", expression_text(value)),
                expression.span.clone(),
            )]
        }
        _ => vec![(expression_text(expression), expression.span.clone())],
    }
}

fn same_span(left: &Span, right: &Span) -> bool {
    left.file == right.file && left.start == right.start && left.end == right.end
}
