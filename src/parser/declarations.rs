use super::{
    Rule, actions, expressions,
    process::{self, Item},
    source::Source,
};
use crate::ast::*;
use pest::iterators::{Pair, Pairs};
use std::iter::Peekable;

mod clauses;
mod types;
use clauses::*;
#[allow(unused_imports)]
pub use types::{block, optional_parameters, optional_type, parameters_with_headers, type_syntax};

type Parts<'a> = Peekable<Pairs<'a, Rule>>;

pub fn declaration(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Item> {
    let mut parts = pair.into_inner().peekable();
    let mut expectations = Vec::new();
    let mut allowances = Vec::new();
    let public = parts
        .peek()
        .is_some_and(|part| part.as_rule() == Rule::kw_pub);
    let public_keyword = public.then(|| parts.next().unwrap());
    let declaration = parts.next().expect("declaration after annotations");
    let rule = declaration.as_rule();
    if rule == Rule::process_declaration {
        return process::declaration(declaration, public, source).map(Item::Process);
    }
    let mut headers = Vec::new();
    let mut parts = declaration.into_inner().peekable();
    let first = parts.next().expect("declaration keyword");
    let (env, keyword) = if first.as_rule() == Rule::kw_env {
        (true, parts.next().expect("declaration keyword after env"))
    } else {
        (false, first)
    };
    let span = source.span(keyword.as_span());
    if public && matches!(rule, Rule::init_declaration | Rule::step_declaration) {
        return Err(source
            .span(public_keyword.unwrap().as_span())
            .error(format!(
                "{} is model-level and has no name, so it cannot be pub",
                keyword.as_str()
            )));
    }
    let (name, name_span) = if matches!(rule, Rule::init_declaration | Rule::step_declaration) {
        (keyword.as_str().into(), span.clone())
    } else {
        let name = parts.next().expect("declaration name");
        (name.as_str().into(), source.span(name.as_span()))
    };
    let type_parameters = if rule == Rule::enum_declaration
        && parts
            .peek()
            .is_some_and(|part| part.as_rule() == Rule::type_parameters)
    {
        parts
            .next()
            .unwrap()
            .into_inner()
            .map(|name| SpannedName {
                name: name.as_str().into(),
                span: source.span(name.as_span()),
            })
            .collect()
    } else {
        Vec::new()
    };
    let kind = match rule {
        Rule::enum_declaration => {
            let constructors = parts.collect::<Vec<_>>();
            let parameterized = constructors
                .iter()
                .filter(|constructor| {
                    (*constructor)
                        .clone()
                        .into_inner()
                        .any(|part| part.as_rule() == Rule::parameters)
                })
                .count();
            if parameterized == 0 {
                DeclKind::Enum(
                    constructors
                        .into_iter()
                        .map(|constructor| constructor.into_inner().next().unwrap().as_str().into())
                        .collect(),
                )
            } else if parameterized == 1 && constructors.len() == 1 {
                let mut fields = constructors
                    .into_iter()
                    .next()
                    .unwrap()
                    .into_inner()
                    .peekable();
                let constructor = fields.next().unwrap().as_str().into();
                let fields = optional_parameters(&mut fields, source)?;
                if fields.is_empty() {
                    return Err(span.error("a record constructor needs at least one field"));
                }
                DeclKind::Record {
                    constructor,
                    fields,
                }
            } else {
                let constructors = constructors
                    .into_iter()
                    .map(|constructor| {
                        let constructor_span = source.span(constructor.as_span());
                        let mut parts = constructor.into_inner().peekable();
                        let name = parts.next().unwrap().as_str().into();
                        let fields = optional_parameters(&mut parts, source)?;
                        Ok(Constructor {
                            name,
                            fields,
                            span: constructor_span,
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                DeclKind::Message(constructors)
            }
        }
        Rule::parameter_declaration => DeclKind::Param(optional_type(&mut parts, source)?),
        Rule::constant_declaration => {
            let annotation = optional_type(&mut parts, source)?;
            DeclKind::Const(
                expressions::build(parts.next().unwrap(), source)?.expr,
                annotation,
            )
        }
        Rule::derived_declaration => {
            if parts
                .peek()
                .is_some_and(|part| part.as_rule() == Rule::parameters)
            {
                let parameters = parts.next().unwrap();
                return Err(source.span(parameters.as_span()).error(
                    "derived declarations have no parameters; write a fn for a parameterized value",
                ));
            }
            DeclKind::Derived(expressions::build(parts.next().unwrap(), source)?.expr)
        }
        Rule::state_declaration => {
            let domain = if parts
                .peek()
                .is_some_and(|part| part.as_rule() == Rule::state_domain)
            {
                let mut domain =
                    expressions::build(parts.next().unwrap().into_inner().next().unwrap(), source)?
                        .expr;
                let kind = std::mem::replace(&mut domain.kind, ExprKind::Bool(false));
                Some(if let ExprKind::Tuple(values) = kind {
                    let binders = values
                        .into_iter()
                        .enumerate()
                        .map(|(position, domain)| Binder {
                            name: format!("$tuple_domain_{position}"),
                            span: domain.span.clone(),
                            pattern: None,
                            domain,
                        })
                        .collect::<Vec<_>>();
                    let value = binders
                        .iter()
                        .map(|binder| Expr {
                            kind: ExprKind::Name(binder.name.clone()),
                            span: domain.span.generated(&binder.name),
                        })
                        .collect();
                    Expr {
                        kind: ExprKind::SetMap {
                            binders,
                            value: Box::new(Expr {
                                kind: ExprKind::Tuple(value),
                                span: domain.span.generated("$tuple_domain"),
                            }),
                            predicate: None,
                        },
                        span: domain.span.clone(),
                    }
                } else {
                    domain.kind = kind;
                    domain
                })
            } else {
                None
            };
            DeclKind::State {
                domain,
                annotation: optional_type(&mut parts, source)?,
            }
        }
        Rule::init_declaration => {
            DeclKind::Init(actions::init_body(parts.next().unwrap(), source)?)
        }
        Rule::function_declaration => {
            let parameters = optional_parameters(&mut parts, source)?;
            let result = optional_type(&mut parts, source)?;
            let requires = if parts
                .peek()
                .is_some_and(|part| part.as_rule() == Rule::function_requires)
            {
                let clause = parts.next().unwrap().into_inner().nth(1).unwrap();
                Some(expressions::build(clause, source)?.expr)
            } else {
                None
            };
            let decreases = if parts
                .peek()
                .is_some_and(|part| part.as_rule() == Rule::function_decreases)
            {
                let clause = parts.next().unwrap().into_inner().nth(1).unwrap();
                Some(expressions::build(clause, source)?.expr)
            } else {
                None
            };
            DeclKind::Fn(Function {
                parameters,
                result,
                requires,
                decreases,
                body: block(parts.next().unwrap(), source)?,
            })
        }
        Rule::action_declaration | Rule::update_declaration => {
            let parameters = if rule == Rule::action_declaration {
                let (parameters, found) = parameters_with_headers(&mut parts, source)?;
                headers = found;
                parameters
            } else {
                optional_parameters(&mut parts, source)?
            };
            let block = parts.next().unwrap();
            let body = if rule == Rule::update_declaration {
                actions::update_body(block, source)?
            } else {
                actions::body(block, source)?
            };
            if rule == Rule::action_declaration {
                DeclKind::Action(parameters, body)
            } else {
                DeclKind::Update(parameters, body)
            }
        }
        Rule::step_declaration => DeclKind::Step(actions::body(parts.next().unwrap(), source)?),
        Rule::assume_declaration => DeclKind::Assume(block(parts.next().unwrap(), source)?),
        Rule::property_declaration => DeclKind::Property(
            keyword.as_str().into(),
            block(parts.next().unwrap(), source)?,
        ),
        Rule::spec_declaration => {
            let contents = parts.next().expect("spec body");
            let mut fairness = Vec::new();
            let mut refinements = Vec::new();
            let mut symmetry = None;
            let mut runs = Vec::new();
            let mut constraints = Vec::new();
            let mut action_constraints = Vec::new();
            let mut view = None;
            let mut checks = Vec::new();
            for clause in contents.into_inner() {
                match clause.as_rule() {
                    Rule::fairness_clause => fairness.push(fairness_clause(clause, source)?),
                    Rule::refinement_clause => {
                        let span = source.span(clause.as_span());
                        let target = clause
                            .into_inner()
                            .find(|part| part.as_rule() == Rule::target_name)
                            .expect("refinement target");
                        refinements.push(RefinementClause {
                            target: SpannedName {
                                name: target.as_str().into(),
                                span: source.span(target.as_span()),
                            },
                            span,
                            instance: None,
                            init: None,
                            step: None,
                            abstract_spec: None,
                            index_domain: None,
                            fairness: Vec::new(),
                            fairness_note: None,
                        });
                    }
                    Rule::symmetric_clause => {
                        if symmetry.is_some() {
                            return Err(source
                                .span(clause.as_span())
                                .error("a spec has only one symmetric clause"));
                        }
                        symmetry = Some(symmetric_clause(clause, source));
                    }
                    Rule::spec_allowance => allowances.push(spec_allowance(clause, source)),
                    Rule::spec_expectation => expectations.push(spec_expectation(clause, source)?),
                    Rule::run_clause => runs.push(run_clause(clause, source)),
                    Rule::constraint_clause => constraints.push(named_spec_clause(clause, source)),
                    Rule::view_clause => {
                        if view.is_some() {
                            return Err(source
                                .span(clause.as_span())
                                .error("a spec has at most one view clause"));
                        }
                        view = Some(named_spec_clause(clause, source));
                    }
                    Rule::action_constraint_clause => {
                        let span = source.span(clause.as_span());
                        let value = clause
                            .into_inner()
                            .find(|part| part.as_rule() == Rule::expression)
                            .expect("action constraint expression");
                        action_constraints.push(ActionConstraintClause {
                            value: expressions::build(value, source)?.expr,
                            span,
                        });
                    }
                    Rule::check_clause => checks.push(check_clause(clause, source)),
                    _ => unreachable!("spec clause: {:?}", clause.as_rule()),
                }
            }
            DeclKind::Spec {
                alias: None,
                body: None,
                fairness,
                refinements,
                symmetry,
                runs,
                constraints,
                action_constraints,
                view,
                checks,
            }
        }
        Rule::scenario_declaration => {
            let mut values = Vec::new();
            for input in parts {
                let mut fields = input.into_inner();
                let name = fields.next().unwrap().as_str().into();
                let value = expressions::build(fields.next().unwrap(), source)?.expr;
                values.push((name, value));
            }
            DeclKind::Scenario { spec: None, values }
        }
        _ => unreachable!("non-declaration rule: {rule:?}"),
    };
    let declaration = Decl {
        name,
        name_span,
        type_parameters,
        kind,
        span,
        public,
        expectations,
        allowances,
        env,
        synthetic_eval: false,
        process: None,
    };
    Ok(Item::Declaration(declaration, headers))
}
