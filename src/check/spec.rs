mod fairness;
pub(super) use fairness::validate_fairness_choices;
mod constant_cache;
pub(super) use constant_cache::ConstantEvaluator;
mod constants;
pub(super) use constants::constant_value;
mod comprehension;
use comprehension::constant_environments;
mod environments;
use environments::{constant_block, constant_pattern_environment};
mod operations;
pub(super) use operations::constant_set;
#[cfg(feature = "native")]
mod probe;
use operations::{binary_value, builtin_value, display_expression};
#[cfg(feature = "native")]
pub use probe::evaluate_constant;

use super::{Checked, call_name};

use crate::ast::*;

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FairnessKind {
    Weak,
    Strong,
}

#[derive(Clone, Copy, Debug)]
pub struct Fairness<'a> {
    pub kind: FairnessKind,
    pub target: &'a Expr,
    pub variables: Option<&'a [SpannedName]>,
    pub span: &'a Span,
}

pub fn validate_spec<'a>(
    body: Option<&'a Block>,
    alias: Option<&str>,
    clauses: &'a [FairnessClause],
) -> Result<Vec<Fairness<'a>>> {
    if let Some(body) = body {
        return Err(body.span.error(
            "written spec formulas were removed; use fair, allow, expect, and run clauses",
        ));
    }
    if alias.is_some() {
        return Err(clauses
            .first()
            .map_or_else(
                || Span {
                    file: "<spec>".into(),
                    line: 1,
                    column: 1,
                    start: 0,
                    end: 0,
                    node: None,
                },
                |clause| clause.span.clone(),
            )
            .error("trace aliases were removed; write a clause-form spec"));
    }
    Ok(clauses
        .iter()
        .map(|clause| Fairness {
            kind: if clause.strong {
                FairnessKind::Strong
            } else {
                FairnessKind::Weak
            },
            target: &clause.target,
            variables: clause.variables.as_deref(),
            span: &clause.span,
        })
        .collect())
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ConstantValue {
    Int(i64),
    Bool(bool),
    String(String),
    Symbol(String),
    Set(BTreeSet<ConstantValue>),
    Range(i64, i64),
    List(Vec<ConstantValue>),
    Tuple(Vec<ConstantValue>),
    Map(BTreeMap<ConstantValue, ConstantValue>),
    Record(String, Vec<(String, ConstantValue)>),
}

#[derive(Clone, Debug)]
pub(super) enum ConstantError {
    State(String),
    Unknown,
}

pub(super) type ConstantEnv = BTreeMap<String, Option<ConstantValue>>;

use super::expression_key;

#[cfg(test)]
mod dag_tests;
