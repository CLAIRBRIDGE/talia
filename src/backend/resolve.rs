use super::core::*;
use crate::{
    ast,
    check::{Checked, Type, call_name, validate_spec},
    plan,
};

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

type Scope = BTreeMap<String, SymbolId>;

fn update_target(expression: &ast::Expr) -> (&String, Vec<&ast::Expr>) {
    fn collect<'a>(expression: &'a ast::Expr, keys: &mut Vec<&'a ast::Expr>) -> &'a String {
        match &expression.kind {
            ast::ExprKind::Name(name) => name,
            ast::ExprKind::Index(source, key) => {
                let name = collect(source, keys);
                keys.push(key);
                name
            }
            _ => unreachable!("checked update target"),
        }
    }
    let mut keys = Vec::new();
    let name = collect(expression, &mut keys);
    (name, keys)
}

#[derive(Clone)]
enum NextWrapper {
    Guard(ExprId, ast::Span),
    Bound(SymbolId, ExprId, ast::Span),
}
struct Resolver<'a> {
    checked: &'a Checked,
    value_types: std::cell::RefCell<BTreeMap<usize, ValueType>>,
    output: Model,
    globals: Scope,
    marks: Vec<u8>,
    fragments: Vec<Option<(Vec<SymbolId>, ActionId)>>,
    derived: derived::DerivedCache,
    current_declaration: Option<SymbolId>,
    deferred_guards: BTreeMap<SymbolId, Definition>,
    guard_template_requests: BTreeSet<SymbolId>,
    guard_templates: BTreeMap<SymbolId, (Vec<SymbolId>, ExprId)>,
    guard_instances: BTreeMap<(SymbolId, String, Scope), ExprId>,
}

pub fn resolve(checked: &Checked) -> ast::Result<Model> {
    let mut r = Resolver {
        checked,
        output: Model {
            names: checked.names.clone(),
            symbols: vec![],
            expressions: vec![],
            actions: vec![],
            definitions: vec![],
            states: vec![],
            parameters: vec![],
            scenario_integer_max: BTreeMap::new(),
            scenario_integer_min: BTreeMap::new(),
            scenario_list_max: BTreeMap::new(),
            scenario_set_max: BTreeMap::new(),
            scenario_list_capacity: 0,
            scenario_nested_list_max: BTreeMap::new(),
            string_literals: BTreeSet::new(),
            fixed_domains: vec![],
            pattern_choice_domains: BTreeSet::new(),
            ranges: vec![],
            refinements: BTreeMap::new(),
            result_refinements: BTreeMap::new(),
            lambda_results: BTreeMap::new(),
            function_contracts: BTreeMap::new(),
            inlined_requires: BTreeMap::new(),
            recursive_calls: BTreeMap::new(),
            value_calls: BTreeMap::new(),
            update_arguments: BTreeMap::new(),
            records: BTreeMap::new(),
            source_declarations: vec![],
            assertions: checked
                .assertions
                .iter()
                .map(|assertion| Assertion {
                    name: assertion.name.clone(),
                    origin: assertion.span.clone(),
                })
                .collect(),
        },
        globals: Scope::new(),
        marks: vec![0; checked.declarations.len()],
        fragments: vec![None; checked.declarations.len()],
        derived: derived::DerivedCache::new(checked),
        current_declaration: None,
        value_types: Default::default(),
        guard_templates: BTreeMap::new(),
        deferred_guards: BTreeMap::new(),
        guard_template_requests: BTreeSet::new(),
        guard_instances: BTreeMap::new(),
    };
    for d in &checked.declarations {
        let kind = match d.kind {
            ast::DeclKind::State { .. } => SymbolKind::State,
            ast::DeclKind::Derived(_) => SymbolKind::Derived,
            ast::DeclKind::Param(_) => SymbolKind::Parameter,
            ast::DeclKind::Fn(..) => SymbolKind::Function,
            ast::DeclKind::Update(..) => SymbolKind::Local,
            ast::DeclKind::Action(..) | ast::DeclKind::Step(_) => SymbolKind::Action,
            ast::DeclKind::Branch(..) => SymbolKind::Branch,
            ast::DeclKind::Init(_) => SymbolKind::Init,
            ast::DeclKind::Enum(_) => SymbolKind::Enum,
            ast::DeclKind::Record { .. } | ast::DeclKind::Message(_) => SymbolKind::Record,
            ast::DeclKind::Property(..) => SymbolKind::Property,
            ast::DeclKind::Spec { .. } => SymbolKind::Spec,
            ast::DeclKind::Scenario { .. } => SymbolKind::Scenario,
            _ => SymbolKind::Constant,
        };
        let id = SymbolId(r.output.symbols.len());
        r.globals.insert(d.name.clone(), id);
        r.output.source_declarations.push(id);
        if kind == SymbolKind::State {
            r.output.states.push(id);
        }
        if kind == SymbolKind::Parameter {
            r.output.parameters.push(id);
        }
        r.output.symbols.push(Symbol {
            source_name: d.name.clone(),
            generated_name: plan::global_name(d),
            kind,
            ty: None,
            signature: None,
            effect: if kind == SymbolKind::Parameter {
                Effect::parameter(id)
            } else {
                Effect::at(if matches!(d.kind, ast::DeclKind::Update(..)) {
                    Level::Action
                } else {
                    match kind {
                        SymbolKind::State | SymbolKind::Init => Level::State,
                        SymbolKind::Action | SymbolKind::Branch => Level::Action,
                        SymbolKind::Spec => Level::Temporal,
                        _ => Level::Constant,
                    }
                })
            },
            origin: d.span.clone(),
        });
    }
    for declaration in &checked.declarations {
        let ast::DeclKind::Scenario { values, .. } = &declaration.kind else {
            continue;
        };
        for (name, value) in values {
            scenario_strings(value, &mut r.output.string_literals);
            let Some(symbol) = r.globals.get(name).copied() else {
                continue;
            };
            let integer = match &value.kind {
                ast::ExprKind::Int(value) => value.parse::<i128>().ok(),
                ast::ExprKind::Unary(operator, value) if operator == "-" => {
                    let ast::ExprKind::Int(value) = &value.kind else {
                        continue;
                    };
                    value.parse::<i128>().ok().and_then(i128::checked_neg)
                }
                _ => None,
            };
            if let Some(integer) = integer {
                r.output
                    .scenario_integer_max
                    .entry(symbol)
                    .and_modify(|current| *current = (*current).max(integer))
                    .or_insert(integer);
                r.output
                    .scenario_integer_min
                    .entry(symbol)
                    .and_modify(|current| *current = (*current).min(integer))
                    .or_insert(integer);
            }
            if let Some(length) = scenario_list_length(value) {
                r.output
                    .scenario_list_max
                    .entry(symbol)
                    .and_modify(|current| *current = (*current).max(length))
                    .or_insert(length);
            }
            if let Some(size) = scenario_set_size(value) {
                r.output
                    .scenario_set_max
                    .entry(symbol)
                    .and_modify(|current| *current = (*current).max(size))
                    .or_insert(size);
            }
            let nested = scenario_nested_list_capacity(value);
            r.output
                .scenario_nested_list_max
                .entry(symbol)
                .and_modify(|current| *current = (*current).max(nested))
                .or_insert(nested);
            r.output.scenario_list_capacity = r.output.scenario_list_capacity.max(nested);
        }
    }
    for (index, d) in checked.declarations.iter().enumerate() {
        if !matches!(
            d.kind,
            ast::DeclKind::Fn(..)
                | ast::DeclKind::Action(..)
                | ast::DeclKind::Update(..)
                | ast::DeclKind::Branch(..)
                | ast::DeclKind::Scenario { .. }
        ) {
            r.output.symbols[index].ty = Some(r.value_type(checked.globals[&d.name], &d.span)?);
        }
    }
    for (name, record) in &checked.records {
        let owner = r.globals[name];
        let fields: Vec<(String, ValueType)> = record
            .fields
            .iter()
            .map(|(field, ty)| {
                Ok((
                    field.clone(),
                    r.value_type(*ty, &checked.declarations[owner.0].span)?,
                ))
            })
            .collect::<ast::Result<_>>()?;
        let constructors: BTreeMap<String, Vec<(String, ValueType)>> = record
            .constructors
            .iter()
            .map(|(constructor, fields)| {
                Ok((
                    constructor.clone(),
                    fields
                        .iter()
                        .map(|(field, ty)| {
                            Ok((
                                field.clone(),
                                r.value_type(*ty, &checked.declarations[owner.0].span)?,
                            ))
                        })
                        .collect::<ast::Result<Vec<_>>>()?,
                ))
            })
            .collect::<ast::Result<BTreeMap<_, _>>>()?;
        r.output.records.insert(
            owner,
            RecordType {
                constructor: record.constructor.clone(),
                field_refinements: vec![Refinement::None; fields.len()],
                fields,
                constructor_refinements: constructors
                    .iter()
                    .map(|(name, fields)| (name.clone(), vec![Refinement::None; fields.len()]))
                    .collect(),
                constructors,
            },
        );
    }
    for (owner_index, declaration) in checked.declarations.iter().enumerate() {
        let owner = SymbolId(owner_index);
        let constructors: Vec<(&str, &[ast::Param])> = match &declaration.kind {
            ast::DeclKind::Record {
                constructor,
                fields,
            } => vec![(constructor.as_str(), fields.as_slice())],
            ast::DeclKind::Message(constructors) => constructors
                .iter()
                .map(|constructor| (constructor.name.as_str(), constructor.fields.as_slice()))
                .collect(),
            _ => continue,
        };
        for (constructor, fields) in constructors {
            let refinements = fields
                .iter()
                .map(|field| r.refinement(field.annotation.as_ref()))
                .collect::<ast::Result<Vec<_>>>()?;
            let record = r.output.records.get_mut(&owner).unwrap();
            record
                .constructor_refinements
                .insert(constructor.to_string(), refinements.clone());
            if !record.is_message() {
                record.field_refinements = refinements;
            }
        }
    }
    for operator in checked.names.mapped_assert_operators(&checked.declarations) {
        if let Some(&symbol) = r.globals.get(&operator) {
            r.declaration(symbol)?;
        }
    }
    for &index in &checked.order {
        r.declaration(SymbolId(index))?;
    }
    r.prune_actions();
    crate::plan::name_order::check(checked, &r.output)?;
    let arena_strings = r
        .output
        .expressions
        .iter()
        .filter_map(|expression| match &expression.kind {
            ExprKind::Literal(Literal::String(value)) => Some(value.clone()),
            _ => None,
        })
        .collect::<Vec<_>>();
    r.output.string_literals.extend(arena_strings);
    Ok(r.output)
}

mod scenario;
use scenario::scenario_list_length;
use scenario::scenario_nested_list_capacity;
use scenario::scenario_set_size;
use scenario::scenario_strings;
mod types;
use types::collect_type_variables;
mod actions;
mod arena;
mod composition;
mod comprehensions;
mod declarations;
mod derived;
mod expression;
mod fairness;
mod lambdas;
mod next_reads;
mod primes;
mod substitution;
mod update_ranges;
mod updates;

mod call_expression;
mod case_expression;

mod path_index;

mod guards;
#[cfg(test)]
mod type_dag_tests;
