mod enabled_helpers;
use enabled_helpers::{declaration_uses_enabled, enabled_helper};
mod bindings;
mod expressions;
mod guards;
mod statements;
mod values;

use super::{Checked, Type, call_name};

use crate::ast::*;

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Level {
    Constant,
    State,
    Action,
    Temporal,
}

#[derive(Clone)]
struct Value {
    expression: Expr,
    level: Level,
}

fn value_block(expression: Expr, span: &Span) -> Box<Block> {
    Box::new(Block {
        bindings: Vec::new(),
        value: expression,
        span: span.clone(),
    })
}

type Scope = super::scope_map::ScopeMap<Value>;

struct Normalizer<'a> {
    binding_names: BTreeMap<String, String>,
    model: &'a Checked,
    levels: BTreeMap<String, Level>,
    helpers: BTreeMap<String, (&'a [Param], &'a Block)>,
    call_levels: BTreeMap<(String, Vec<Level>), Level>,
    active_helpers: BTreeSet<String>,
    expand_helpers: bool,
    active_guards: BTreeSet<String>,
    guard_declarations: BTreeMap<String, usize>,
    guard_call_spans: BTreeSet<Span>,
    callback_types: Vec<(Span, super::Ty)>,
    serial: usize,
}

pub(super) fn uses_enabled(declarations: &[Decl]) -> bool {
    declarations.iter().any(declaration_uses_enabled)
}

pub fn run(mut model: Checked, uses_enabled: bool) -> Result<Checked> {
    if uses_enabled {
        let generated = model
            .declarations
            .iter()
            .filter_map(enabled_helper)
            .collect::<Vec<_>>();
        let steps = model
            .declarations
            .iter()
            .filter(|d| matches!(d.kind, DeclKind::Step(_)))
            .map(|d| d.name.clone())
            .collect::<BTreeSet<_>>();
        for (target, helper) in generated {
            let index = model.declarations.len();
            model.order.push(index);
            let helper_type = if steps.contains(&target) {
                let result = model.globals[&target];
                model.types.add(Type::Function(Vec::new(), result))
            } else {
                model.globals[&target]
            };
            model.globals.insert(helper.name.clone(), helper_type);
            model.declarations.push(helper);
        }
    }
    let mut n = Normalizer {
        binding_names: BTreeMap::new(),
        model: &model,
        levels: model
            .declarations
            .iter()
            .map(|d| {
                (
                    d.name.clone(),
                    if matches!(d.kind, DeclKind::State { .. }) {
                        Level::State
                    } else {
                        Level::Constant
                    },
                )
            })
            .collect(),
        helpers: model
            .declarations
            .iter()
            .filter_map(|d| match &d.kind {
                DeclKind::Fn(function) => Some((
                    d.name.clone(),
                    (function.parameters.as_slice(), &function.body),
                )),
                _ => None,
            })
            .collect(),
        serial: 0,
        call_levels: BTreeMap::new(),
        active_helpers: BTreeSet::new(),
        expand_helpers: false,
        active_guards: BTreeSet::new(),
        guard_call_spans: BTreeSet::new(),
        callback_types: Vec::new(),
        guard_declarations: model
            .declarations
            .iter()
            .enumerate()
            .map(|(index, declaration)| (declaration.name.clone(), index))
            .collect(),
    };
    let mut declarations = model.declarations.clone();
    for &index in &model.order {
        let d = &mut declarations[index];
        let scope = Scope::new();
        match &mut d.kind {
            DeclKind::Const(e, _) => {
                let v = n.expr(e, &scope)?;
                n.levels.insert(d.name.clone(), v.level);
                *e = v.expression;
            }
            DeclKind::Derived(e) => {
                n.expand_helpers = true;
                let value = n.expr(e, &scope);
                n.expand_helpers = false;
                let v = value?;
                n.levels.insert(d.name.clone(), v.level);
                *e = v.expression;
            }
            DeclKind::State { domain, annotation } => {
                if let Some(e) = domain {
                    let v = n.expr(e, &scope)?;
                    n.data(&v, "map domain")?;
                    *e = v.expression;
                }
                if let Some(a) = annotation {
                    n.type_ranges(a, &scope)?;
                }
            }
            DeclKind::Param(Some(a)) => n.type_ranges(a, &scope)?,
            DeclKind::Fn(function) => {
                for arg in function.parameters.iter_mut() {
                    if let Some(annotation) = &mut arg.annotation {
                        n.type_ranges(annotation, &scope)?;
                    }
                }
                if let Some(annotation) = &mut function.result {
                    n.type_ranges(annotation, &scope)?;
                }
                let env = n.parameters(&mut function.parameters);
                n.active_helpers.insert(d.name.clone());
                if let Some(requires) = &mut function.requires {
                    let value = n.expr(requires, &env)?;
                    n.data(&value, "function requires clause")?;
                    *requires = value.expression;
                }
                if let Some(decreases) = &mut function.decreases {
                    let value = n.expr(decreases, &env)?;
                    n.data(&value, "function decreases clause")?;
                    *decreases = value.expression;
                }
                function.body = n.block(&function.body, &env)?.0;
                n.active_helpers.remove(&d.name);
            }
            DeclKind::Action(args, body)
            | DeclKind::Update(args, body)
            | DeclKind::Branch(args, body) => {
                for arg in args.iter_mut() {
                    if let Some(annotation) = &mut arg.annotation {
                        n.type_ranges(annotation, &scope)?;
                    }
                }
                let env = n.parameters(args);
                n.statements(body, &env, true)?;
            }
            DeclKind::Step(body) => n.statements(body, &scope, true)?,
            DeclKind::Init(body) => n.statements(body, &scope, false)?,
            DeclKind::Assume(body) | DeclKind::Property(_, body) => {
                let (normalized, level) = n.block(body, &scope)?;
                n.levels.insert(d.name.clone(), level);
                *body = normalized;
            }
            DeclKind::Scenario { values, .. } => {
                for (_, e) in values {
                    let v = n.expr(e, &scope)?;
                    n.data(&v, "scenario input")?;
                    *e = v.expression;
                }
            }
            DeclKind::Record { fields, .. } => {
                for field in fields {
                    if let Some(annotation) = &mut field.annotation {
                        n.type_ranges(annotation, &scope)?;
                    }
                }
            }
            DeclKind::Message(constructors) => {
                for constructor in constructors {
                    for field in &mut constructor.fields {
                        if let Some(annotation) = &mut field.annotation {
                            n.type_ranges(annotation, &scope)?;
                        }
                    }
                }
            }
            DeclKind::Spec {
                action_constraints, ..
            } => {
                for clause in action_constraints {
                    clause.value = n.expr(&clause.value, &scope)?.expression;
                }
            }
            DeclKind::Enum(_) | DeclKind::Param(None) => {}
        }
    }
    for declaration in &declarations {
        if let DeclKind::Spec {
            view: Some(clause), ..
        } = &declaration.kind
            && n.levels.get(&clause.target.name) == Some(&Level::Constant)
        {
            return Err(clause.target.span.error(format!(
                "view {} cannot be a constant: a view must read the state, or every state counts as the same state and only the start states are explored",
                clause.target.name
            )));
        }
    }
    let binding_names = std::mem::take(&mut n.binding_names);
    let guard_call_spans = std::mem::take(&mut n.guard_call_spans);
    let callback_types = std::mem::take(&mut n.callback_types);
    let boolean = model.types.add(Type::Bool);
    for span in &guard_call_spans {
        model.source_types.insert(span.clone(), boolean);
    }
    model.guard_calls = guard_call_spans;
    for (span, ty) in callback_types {
        model.source_types.insert(span, ty);
    }
    model.declarations = declarations;
    model.binding_names = binding_names;
    Ok(model)
}

mod call_expression;

#[cfg(test)]
mod guard_tests;
