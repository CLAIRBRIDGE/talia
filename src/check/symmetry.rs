mod flow;
mod folds;
mod picks;
use picks::{validate_named_constructors, validate_picks};
pub(super) mod visit;
use visit::{visit_block, visit_declaration, visit_expr};

use super::{Checked, SymmetryScenario, SymmetrySet, Type};

use crate::ast::{
    Binder, Block, Decl, DeclKind, Expr, ExprKind, Pattern, Result, Span, Stmt, StmtKind,
};

use std::collections::{BTreeMap, BTreeSet};

use super::spec::{ConstantEnv, ConstantEvaluator, ConstantValue, constant_set, constant_value};

const GROUP_SIZE_LIMIT: u64 = 5_040;

pub(super) fn validate(model: &mut Checked) -> Result<()> {
    let evaluator = ConstantEvaluator::new(model);
    let mut output = Vec::new();
    let specs = model
        .declarations
        .iter()
        .filter_map(|declaration| match &declaration.kind {
            DeclKind::Spec {
                symmetry: Some(clause),
                runs,
                view,
                ..
            } => Some((declaration, clause, runs, view)),
            _ => None,
        })
        .collect::<Vec<_>>();
    let parameter_picks = if !specs.is_empty() {
        picks::pick_parameter_dependencies(model)
    } else {
        Default::default()
    };
    for (spec, clause, runs, view) in specs {
        if let Some(view) = view {
            return Err(view.span.error(
                "view and symmetric cannot be used in one spec: with both, the result depends on the order in which states are found",
            ));
        }
        if clause.sets.is_empty() {
            return Err(clause.span.error("symmetric must name at least one set"));
        }
        let mut named = BTreeSet::new();
        for set in &clause.sets {
            if !named.insert(set.name.as_str()) {
                return Err(set
                    .span
                    .error(format!("duplicate symmetric set {}", set.name)));
            }
        }
        let selected = runs
            .iter()
            .flat_map(|run| run.scenarios.iter().map(|scenario| scenario.name.as_str()))
            .collect::<BTreeSet<_>>();
        let scenarios = model
            .declarations
            .iter()
            .filter(|candidate| match &candidate.kind {
                DeclKind::Scenario {
                    spec: Some(owner), ..
                } => owner == &spec.name,
                DeclKind::Scenario { spec: None, .. } => {
                    selected.is_empty() || selected.contains(candidate.name.as_str())
                }
                _ => false,
            })
            .collect::<Vec<_>>();
        if scenarios.is_empty() {
            validate_scenario(
                model,
                &evaluator,
                &parameter_picks,
                spec,
                clause,
                &spec.name,
                &[],
                &mut output,
            )?;
        } else {
            for scenario in scenarios {
                let DeclKind::Scenario { values, .. } = &scenario.kind else {
                    unreachable!()
                };
                validate_scenario(
                    model,
                    &evaluator,
                    &parameter_picks,
                    spec,
                    clause,
                    &scenario.name,
                    values,
                    &mut output,
                )?;
            }
        }
    }
    model.symmetries = output;
    Ok(())
}

fn validate_scenario(
    model: &Checked,
    evaluator: &ConstantEvaluator<'_>,
    parameter_picks: &BTreeMap<String, BTreeMap<usize, String>>,
    spec: &Decl,
    clause: &crate::ast::SymmetryClause,
    scenario: &str,
    inputs: &[(String, Expr)],
    output: &mut Vec<SymmetryScenario>,
) -> Result<()> {
    let mut environment = ConstantEnv::new();
    for (name, value) in inputs {
        let evaluated = constant_value(value, evaluator, &environment, &mut BTreeSet::new())
            .map_err(|_| {
                value
                    .span
                    .error("symmetric set is not a compile-time value")
            })?;
        environment.insert(name.clone(), Some(evaluated));
    }
    let mut sets = Vec::new();
    let mut members = BTreeSet::new();
    let mut group_size = 1u64;
    let mut group_size_decimal = "1".to_string();
    for named in &clause.sets {
        let Some(declaration) = model
            .declarations
            .iter()
            .find(|declaration| declaration.name == named.name)
        else {
            return Err(named
                .span
                .error(format!("unknown symmetric set {}", named.name)));
        };
        if !matches!(declaration.kind, DeclKind::Const(..) | DeclKind::Param(_)) {
            return Err(named.span.error(format!(
                "symmetric {} must be a const or param set of enum constructors",
                named.name
            )));
        }
        let ty = model.globals[&named.name];
        let Type::Set(element) = model.types.get(ty) else {
            return Err(named.span.error(format!(
                "symmetric {} must be a set of enum constructors",
                named.name
            )));
        };
        let Type::Enum(enum_name) = model.types.get(*element) else {
            return Err(named.span.error(format!(
                "symmetric {} must contain fieldless constructors of one enum",
                named.name
            )));
        };
        let expression = Expr {
            kind: ExprKind::Name(named.name.clone()),
            span: named.span.clone(),
        };
        let value = constant_value(&expression, evaluator, &environment, &mut BTreeSet::new())
            .map_err(|_| {
                named.span.error(format!(
                    "symmetric {} is not a compile-time set",
                    named.name
                ))
            })?;
        let values = constant_set(value).map_err(|_| {
            named
                .span
                .error(format!("symmetric {} is not a finite set", named.name))
        })?;
        let declared = &model.enums[enum_name];
        let mut constructors = Vec::new();
        for value in values {
            let ConstantValue::Symbol(constructor) = value else {
                return Err(named.span.error(format!(
                    "symmetric {} must contain only constructors of {enum_name}",
                    named.name
                )));
            };
            if !declared.contains(&constructor) {
                return Err(named.span.error(format!(
                    "symmetric {} contains {constructor}, which is not a constructor of {enum_name}",
                    named.name
                )));
            }
            if !members.insert(constructor.clone()) {
                return Err(named.span.error(format!(
                    "symmetric sets must be disjoint; {constructor} appears more than once"
                )));
            }
            constructors.push(constructor);
        }
        constructors.sort();
        for factor in 2..=constructors.len() {
            group_size = group_size.saturating_mul(factor as u64);
            group_size_decimal = decimal_multiply(&group_size_decimal, factor);
        }
        sets.push(SymmetrySet {
            name: named.name.clone(),
            enum_name: enum_name.clone(),
            constructors,
        });
    }
    if group_size > GROUP_SIZE_LIMIT {
        return Err(clause.span.error(format!(
            "symmetric group has {} permutations, exceeding the limit of {}; remove a set from symmetric or use a smaller scenario",
            with_commas(&group_size_decimal),
            with_commas(&GROUP_SIZE_LIMIT.to_string())
        )));
    }
    for set in &sets {
        validate_named_constructors(model, evaluator, spec, scenario, &environment, set)?;
        validate_picks(model, spec, scenario, set, parameter_picks)?;
    }
    output.push(SymmetryScenario {
        spec: spec.name.clone(),
        scenario: scenario.into(),
        source: clause.span.clone(),
        group_size,
        sets,
    });
    Ok(())
}

fn decimal_multiply(value: &str, factor: usize) -> String {
    let mut carry = 0usize;
    let mut digits = Vec::with_capacity(value.len() + 8);
    for digit in value.bytes().rev() {
        let product = usize::from(digit - b'0') * factor + carry;
        digits.push((product % 10) as u8 + b'0');
        carry = product / 10;
    }
    while carry > 0 {
        digits.push((carry % 10) as u8 + b'0');
        carry /= 10;
    }
    digits.reverse();
    String::from_utf8(digits).expect("decimal digits are UTF-8")
}

fn with_commas(digits: &str) -> String {
    let mut grouped = String::with_capacity(digits.len() + digits.len() / 3);
    for (index, digit) in digits.chars().enumerate() {
        if index > 0 && (digits.len() - index).is_multiple_of(3) {
            grouped.push(',');
        }
        grouped.push(digit);
    }
    grouped
}

fn generators(constructors: &[String]) -> Vec<BTreeMap<String, String>> {
    if constructors.len() < 2 {
        return Vec::new();
    }
    let mut transposition = constructors
        .iter()
        .cloned()
        .map(|value| (value.clone(), value))
        .collect::<BTreeMap<_, _>>();
    transposition.insert(constructors[0].clone(), constructors[1].clone());
    transposition.insert(constructors[1].clone(), constructors[0].clone());
    let cycle = constructors
        .iter()
        .enumerate()
        .map(|(index, value)| {
            (
                value.clone(),
                constructors[(index + 1) % constructors.len()].clone(),
            )
        })
        .collect();
    vec![transposition, cycle]
}

fn permute(value: &ConstantValue, permutation: &BTreeMap<String, String>) -> ConstantValue {
    match value {
        ConstantValue::Symbol(value) => ConstantValue::Symbol(
            permutation
                .get(value)
                .cloned()
                .unwrap_or_else(|| value.clone()),
        ),
        ConstantValue::Set(values) => ConstantValue::Set(
            values
                .iter()
                .map(|value| permute(value, permutation))
                .collect(),
        ),
        ConstantValue::List(values) => ConstantValue::List(
            values
                .iter()
                .map(|value| permute(value, permutation))
                .collect(),
        ),
        ConstantValue::Tuple(values) => ConstantValue::Tuple(
            values
                .iter()
                .map(|value| permute(value, permutation))
                .collect(),
        ),
        ConstantValue::Map(values) => ConstantValue::Map(
            values
                .iter()
                .map(|(key, value)| (permute(key, permutation), permute(value, permutation)))
                .collect(),
        ),
        ConstantValue::Record(constructor, fields) => ConstantValue::Record(
            constructor.clone(),
            fields
                .iter()
                .map(|(name, value)| (name.clone(), permute(value, permutation)))
                .collect(),
        ),
        value => value.clone(),
    }
}

use super::call_name;
