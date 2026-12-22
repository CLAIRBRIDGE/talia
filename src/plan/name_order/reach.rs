use super::*;
use crate::backend::core::{DefinitionKind, ExprId, Refinement, SymbolId, ValueType};

pub(super) fn reachable(model: &core::Model) -> BTreeSet<ExprId> {
    let mut roots = model
        .fixed_domains
        .iter()
        .map(|(_, domain)| *domain)
        .collect::<Vec<_>>();
    for contract in model.function_contracts.values() {
        roots.extend(contract.decreases);
    }
    for requires in model.inlined_requires.values().flatten() {
        roots.push(requires.condition);
    }
    let mut refinements = (model.refinements.values())
        .chain(model.result_refinements.values())
        .chain(model.lambda_results.values())
        .collect::<Vec<_>>();
    for record in model.records.values() {
        refinements.extend(&record.field_refinements);
        refinements.extend(record.constructor_refinements.values().flatten());
    }
    while let Some(refinement) = refinements.pop() {
        match refinement {
            Refinement::None => {}
            Refinement::Range { low, high, .. } => roots.extend([*low, *high]),
            Refinement::Set(value) | Refinement::List(value) => refinements.push(&**value),
            Refinement::Map(key, value) => refinements.extend([&**key, &**value]),
            Refinement::Tuple(values) => refinements.extend(values),
            Refinement::Constructors(values) => refinements.extend(values.values().flatten()),
        }
    }
    let opaque = (model.definitions.iter())
        .filter(|definition| matches!(definition.kind, DefinitionKind::Function { .. }))
        .map(|definition| definition.symbol)
        .filter(|symbol| {
            let name = &model.symbol(*symbol).source_name;
            super::trigger::ORDER_FREE_LIBRARY
                .iter()
                .any(|(free, _)| free == name)
        });
    model.reachable_expressions_from(roots, opaque)
}

pub(super) struct Instances {
    types: BTreeMap<usize, Vec<ValueType>>,
    any: BTreeSet<usize>,
}

impl Instances {
    pub(super) fn types(&self, variable: usize) -> Option<&[ValueType]> {
        if self.any.contains(&variable) {
            return None;
        }
        self.types.get(&variable).map(Vec::as_slice)
    }
}

pub(super) fn instances(model: &core::Model, reachable: &BTreeSet<ExprId>) -> Instances {
    let parameters = (model.definitions.iter())
        .filter_map(|definition| match &definition.kind {
            DefinitionKind::Function { parameters, .. } => {
                Some((definition.symbol, parameters.as_slice()))
            }
            _ => None,
        })
        .collect::<HashMap<SymbolId, &[SymbolId]>>();
    let mut instances = Instances {
        types: BTreeMap::new(),
        any: BTreeSet::new(),
    };
    for id in reachable {
        let (function, arguments) = match &model.expression(*id).kind {
            core::ExprKind::Call(function, arguments) => (function, Some(arguments)),
            core::ExprKind::Operator(function) => (function, None),
            _ => continue,
        };
        let Some(formals) = parameters.get(function) else {
            continue;
        };
        let types = formals
            .iter()
            .filter_map(|formal| model.symbol(*formal).ty.as_ref());
        match arguments {
            Some(arguments) if arguments.len() == formals.len() => {
                for (formal, argument) in types.zip(arguments) {
                    bind(formal, &model.expression(*argument).ty, &mut instances);
                }
            }
            _ => types.for_each(|formal| any_variable(formal, &mut instances)),
        }
    }
    instances
}

fn bind(formal: &ValueType, argument: &ValueType, instances: &mut Instances) {
    match (formal, argument) {
        (ValueType::Variable(variable), _) => {
            let types = instances.types.entry(*variable).or_default();
            if !types.contains(argument) {
                types.push(argument.clone());
            }
        }
        (ValueType::Set(formal), ValueType::Set(argument))
        | (ValueType::List(formal), ValueType::List(argument)) => bind(formal, argument, instances),
        (ValueType::Map(key, value), ValueType::Map(argument_key, argument_value)) => {
            bind(key, argument_key, instances);
            bind(value, argument_value, instances);
        }
        (ValueType::Tuple(formals), ValueType::Tuple(arguments))
            if formals.len() == arguments.len() =>
        {
            for (formal, argument) in formals.iter().zip(arguments.iter()) {
                bind(formal, argument, instances);
            }
        }
        (ValueType::Function(formals, result), ValueType::Function(arguments, argument_result))
            if formals.len() == arguments.len() =>
        {
            for (formal, argument) in formals.iter().zip(arguments.iter()) {
                bind(formal, argument, instances);
            }
            bind(result, argument_result, instances);
        }
        _ => any_variable(formal, instances),
    }
}

fn any_variable(ty: &ValueType, instances: &mut Instances) {
    ty.any(|ty| {
        if let ValueType::Variable(variable) = ty {
            instances.any.insert(*variable);
        }
        false
    });
}
