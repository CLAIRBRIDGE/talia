use std::sync::Arc;
mod expressions_copy;
use crate::backend::core::{
    Definition, DefinitionKind, ExprId, ExprKind, Expression, Model, Symbol, SymbolId, ValueType,
};
use std::collections::{BTreeMap, BTreeSet};

pub fn generics(source: &Model) -> Model {
    let specialized_functions = source
        .symbols
        .iter()
        .enumerate()
        .filter_map(|(index, symbol)| {
            symbol
                .signature
                .as_ref()
                .is_some_and(|signature| {
                    !signature.type_parameters.is_empty()
                        || signature.parameters.iter().any(|parameter| {
                            matches!(source.symbol(*parameter).ty, Some(ValueType::Function(..)))
                        })
                })
                .then_some(SymbolId(index))
        })
        .collect();
    let mut specializer = Specializer {
        source,
        output: source.clone(),
        specialized_functions,
        copies: BTreeMap::new(),
        active: BTreeMap::new(),
        definitions: source
            .definitions
            .iter()
            .map(|definition| (definition.symbol, definition))
            .collect(),
    };
    for index in 0..source.expressions.len() {
        let ExprKind::Call(function, arguments) = &source.expressions[index].kind else {
            continue;
        };
        if !specializer.specialized_functions.contains(function) {
            continue;
        }
        let signature = source.symbol(*function).signature.as_ref().unwrap();
        if signature
            .parameters
            .iter()
            .zip(arguments)
            .any(|(parameter, argument)| {
                matches!(source.symbol(*parameter).ty, Some(ValueType::Function(..)))
                    && !matches!(
                        source.expression(*argument).kind,
                        ExprKind::Operator(_) | ExprKind::Lambda { .. }
                    )
            })
        {
            continue;
        }
        let substitution = call_substitution(
            source,
            *function,
            arguments
                .iter()
                .map(|argument| source.expression(*argument).ty.clone()),
            &source.expressions[index].ty,
        )
        .unwrap_or_default();
        let (copy, arguments) =
            specializer.function(*function, substitution, arguments.clone(), ExprId(index));
        let ExprKind::Call(function, call_arguments) =
            &mut specializer.output.expressions[index].kind
        else {
            unreachable!()
        };
        *function = copy;
        *call_arguments = arguments;
    }
    specializer.output
}

struct Specializer<'a> {
    source: &'a Model,
    definitions: BTreeMap<SymbolId, &'a Definition>,
    output: Model,
    specialized_functions: BTreeSet<SymbolId>,
    copies: BTreeMap<(SymbolId, String), SymbolId>,
    active: BTreeMap<SymbolId, SymbolId>,
}

impl Specializer<'_> {
    fn function(
        &mut self,
        function: SymbolId,
        substitution: BTreeMap<usize, ValueType>,
        arguments: Vec<ExprId>,
        call_site: ExprId,
    ) -> (SymbolId, Vec<ExprId>) {
        let source_signature = self.source.symbol(function).signature.as_ref().unwrap();
        let mut function_bindings = BTreeMap::new();
        let mut data_arguments = Vec::new();
        for (parameter, argument) in source_signature.parameters.iter().zip(arguments) {
            if matches!(
                self.source.symbol(*parameter).ty,
                Some(ValueType::Function(..))
            ) {
                function_bindings.insert(*parameter, argument);
            } else {
                data_arguments.push(argument);
            }
        }
        let key = (
            function,
            format!(
                "{}:{substitution:?}:{:?}",
                call_site.0,
                function_bindings
                    .values()
                    .map(|id| &self.output.expression(*id).kind)
                    .collect::<Vec<_>>()
            ),
        );
        if let Some(copy) = self.copies.get(&key) {
            return (*copy, data_arguments);
        }
        let source_symbol = self.source.symbol(function);
        let mut signature = source_symbol.signature.clone().unwrap();
        signature.result = specialize_type(&signature.result, &substitution);
        signature
            .parameters
            .retain(|parameter| !function_bindings.contains_key(parameter));
        signature.type_parameters.clear();
        let copy = SymbolId(self.output.symbols.len());
        self.output.symbols.push(Symbol {
            source_name: source_symbol.source_name.clone(),
            generated_name: format!("{}__z3_{}", source_symbol.generated_name, copy.0),
            kind: source_symbol.kind,
            ty: source_symbol.ty.clone(),
            signature: Some(signature),
            effect: source_symbol.effect.clone(),
            origin: source_symbol.origin.clone(),
        });
        self.copies.insert(key, copy);
        self.active.insert(function, copy);

        let definition = self
            .definitions
            .get(&function)
            .copied()
            .expect("resolved generic function definition");
        let DefinitionKind::Function { parameters, body } = &definition.kind else {
            unreachable!("generic symbol is a function")
        };
        let body = self.expression(*body, &substitution, &function_bindings);
        let contract = self.source.function_contracts.get(&function).cloned();
        let contract = contract.map(|mut contract| {
            for expression in [&mut contract.requires, &mut contract.decreases]
                .into_iter()
                .flatten()
            {
                *expression = self.expression(*expression, &substitution, &function_bindings);
            }
            contract
        });
        self.active.remove(&function);
        self.output.definitions.push(Definition {
            symbol: copy,
            kind: DefinitionKind::Function {
                parameters: parameters
                    .iter()
                    .copied()
                    .filter(|parameter| !function_bindings.contains_key(parameter))
                    .collect(),
                body,
            },
        });
        if let Some(contract) = contract {
            self.output.function_contracts.insert(copy, contract);
        }
        (copy, data_arguments)
    }
}

fn call_substitution(
    model: &Model,
    function: SymbolId,
    arguments: impl IntoIterator<Item = ValueType>,
    result: &ValueType,
) -> Option<BTreeMap<usize, ValueType>> {
    let signature = model.symbol(function).signature.as_ref()?;
    let mut substitution = BTreeMap::new();
    for (parameter, argument) in signature.parameters.iter().zip(arguments) {
        match_type(
            model.symbol(*parameter).ty.as_ref()?,
            &argument,
            &mut substitution,
        )?;
    }
    match_type(&signature.result, result, &mut substitution)?;
    (!substitution.is_empty()).then_some(substitution)
}

fn match_type(
    template: &ValueType,
    concrete: &ValueType,
    substitution: &mut BTreeMap<usize, ValueType>,
) -> Option<()> {
    match_type_memo(template, concrete, substitution, &mut BTreeSet::new())
}

fn match_type_memo(
    template: &ValueType,
    concrete: &ValueType,
    substitution: &mut BTreeMap<usize, ValueType>,
    seen: &mut BTreeSet<(ValueType, ValueType)>,
) -> Option<()> {
    if !seen.insert((template.clone(), concrete.clone())) {
        return Some(());
    }
    match (template, concrete) {
        (ValueType::Variable(id), concrete) if !contains_variable(concrete) => {
            if substitution
                .insert(*id, concrete.clone())
                .is_some_and(|previous| previous != *concrete)
            {
                return None;
            }
        }
        (ValueType::Int, ValueType::Int)
        | (ValueType::Bool, ValueType::Bool)
        | (ValueType::String, ValueType::String) => {}
        (ValueType::Enum(left), ValueType::Enum(right))
        | (ValueType::Record(left), ValueType::Record(right))
            if left == right => {}
        (ValueType::Set(left), ValueType::Set(right))
        | (ValueType::List(left), ValueType::List(right)) => {
            match_type_memo(left, right, substitution, seen)?;
        }
        (ValueType::Map(left_key, left_value), ValueType::Map(right_key, right_value)) => {
            match_type_memo(left_key, right_key, substitution, seen)?;
            match_type_memo(left_value, right_value, substitution, seen)?;
        }
        (ValueType::Tuple(left), ValueType::Tuple(right)) if left.len() == right.len() => {
            for (left, right) in left.iter().zip(right.iter()) {
                match_type_memo(left, right, substitution, seen)?;
            }
        }
        (
            ValueType::Function(left_args, left_result),
            ValueType::Function(right_args, right_result),
        ) if left_args.len() == right_args.len() => {
            for (left, right) in left_args.iter().zip(right_args.iter()) {
                match_type_memo(left, right, substitution, seen)?;
            }
            match_type_memo(left_result, right_result, substitution, seen)?;
        }
        _ if template == concrete => {}
        _ => return None,
    }
    Some(())
}

fn specialize_type(ty: &ValueType, substitution: &BTreeMap<usize, ValueType>) -> ValueType {
    ty.fold(|node, children: &[ValueType]| match node {
        ValueType::Variable(id) => substitution
            .get(id)
            .cloned()
            .unwrap_or_else(|| node.clone()),
        ValueType::Set(_) => ValueType::Set(Arc::new(children[0].clone())),
        ValueType::List(_) => ValueType::List(Arc::new(children[0].clone())),
        ValueType::Map(..) => {
            ValueType::Map(Arc::new(children[0].clone()), Arc::new(children[1].clone()))
        }
        ValueType::Tuple(_) => ValueType::tuple(children.to_vec()),
        ValueType::Function(args, _) => ValueType::function(
            children[..args.len()].to_vec(),
            Arc::new(children[args.len()].clone()),
        ),
        _ => node.clone(),
    })
}

pub(super) fn contains_variable(ty: &ValueType) -> bool {
    !ty.complete()
}
