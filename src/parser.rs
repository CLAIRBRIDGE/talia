mod actions;
mod declarations;
mod expressions;
mod process;
mod source;
use crate::ast::{Decl, DeclKind, Expr, ExprKind, Result, Span, Stmt, StmtKind};
use pest::Parser;
use pest_derive::Parser;
use source::Source;
use std::borrow::Cow;

mod module_items;
mod preflight;
mod validation;
use module_items::*;
use preflight::*;
use validation::*;

#[derive(Clone, Debug)]
pub struct Use {
    pub path: String,
    pub namespace: String,
    pub aliased: bool,
    pub selection: UseSelection,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UseSelection {
    Qualified,
    Names(Vec<String>),
    All,
}

#[derive(Clone, Debug)]
pub struct Module {
    pub uses: Vec<Use>,
    pub instances: Vec<Instance>,
    pub declarations: Vec<Decl>,
}

#[derive(Clone, Debug)]
pub struct Instance {
    pub name: String,
    pub name_span: Span,
    pub module: String,
    pub index: Option<(String, Expr)>,
    pub arguments: Vec<(String, Expr)>,
    pub mappings: Vec<(String, Expr)>,
    pub mapped: bool,
    pub span: Span,
}

#[derive(Parser)]
#[grammar = "grammar/talia.pest"]
struct TaliaGrammar;

pub fn parse(file: &str, text: &str) -> Result<Vec<Decl>> {
    Ok(parse_module(file, text)?.declarations)
}

pub fn parse_module(file: &str, text: &str) -> Result<Module> {
    parse_module_inner(file, text)
}

pub fn parse_expression(file: &str, text: &str) -> Result<Expr> {
    let source = Source::new(file, text);
    reject_slash(&source, text)?;
    if let Some(start) = raw_line_break_in_string(text) {
        return Err(source
            .range(start, start + 1)
            .error("string not closed on this line"));
    }
    let normalized = collapse_deep_parentheses(text);
    let mut result = TaliaGrammar::parse(Rule::expression_input, &normalized)
        .map_err(|error| source.diagnostic(error))?;
    let expression = result
        .next()
        .expect("expression input")
        .into_inner()
        .next()
        .expect("expression");
    let expression = expressions::build(expression, &source)?.expr;
    validate_expression(&expression)?;
    Ok(expression)
}

fn parse_module_inner(file: &str, text: &str) -> Result<Module> {
    let source = Source::new(file, text);
    reject_slash(&source, text)?;
    if let Some(start) = raw_line_break_in_string(text) {
        return Err(source
            .range(start, start + 1)
            .error("string not closed on this line"));
    }
    if let Some(start) = collection_after_case_arrow(text) {
        return Err(source
            .range(start, start + 1)
            .error("braces after -> start a block; for a set, write { {1, 2} }"));
    }
    if let Some(start) = collection_after_pipe(text) {
        return Err(source
            .range(start, start + 1)
            .error("braces after | start a block; for a set, write { {1, 2} }"));
    }
    let normalized = collapse_deep_parentheses(text);
    let mut result = TaliaGrammar::parse(Rule::program, &normalized)
        .map_err(|error| source.diagnostic(error))?;
    let mut items = Vec::new();
    let mut uses = Vec::new();
    let mut instances = Vec::new();
    for pair in result.next().expect("program").into_inner() {
        match pair.as_rule() {
            Rule::annotated_declaration => items.push(declarations::declaration(pair, &source)?),
            Rule::use_declaration => uses.push(use_declaration(pair, &source)?),
            Rule::instance_declaration => instances.push(instance_declaration(pair, &source)?),
            _ => {}
        }
    }
    let declarations = process::lower(items)?;
    validate_declarations(&source, &declarations)?;
    Ok(Module {
        uses,
        instances,
        declarations,
    })
}
