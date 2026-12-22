use super::*;

pub(super) fn smt_value_type(ty: &ValueType) -> bool {
    !ty.any(|node| {
        matches!(
            node,
            ValueType::Variable(_) | ValueType::String | ValueType::Function(..)
        )
    })
}

pub(super) fn sort(ty: &ValueType) -> Result<String, String> {
    sort_memo(ty, &mut std::collections::BTreeMap::new())
}

fn sort_memo(
    ty: &ValueType,
    memo: &mut std::collections::BTreeMap<ValueType, Result<String, String>>,
) -> Result<String, String> {
    let key = ty.clone();
    if let Some(value) = memo.get(&key) {
        return value.clone();
    }
    let result = (|| match ty {
        ValueType::Int => Ok("Int".into()),
        ValueType::Bool => Ok("Bool".into()),
        ValueType::Enum(owner) => Ok(enum_sort(*owner)),
        ValueType::Record(owner) => Ok(record_sort(*owner)),
        ValueType::Tuple(_) if smt_value_type(ty) => Ok(tuple_sort(ty)),
        ValueType::Set(value) if smt_value_type(value) => {
            Ok(format!("(Array {} Bool)", sort_memo(value, memo)?))
        }
        ValueType::List(value) if smt_value_type(value) => Ok(list_sort(value)),
        ValueType::Map(key, value) if smt_value_type(key) && smt_value_type(value) => {
            Ok(map_sort(key, value))
        }
        ValueType::Function(..) => {
            Err("function values must be specialized before encoding".into())
        }
        _ => Err(format!(
            "not supported on --engine symbolic yet: SMT sort for {ty:?}"
        )),
    })();
    memo.insert(key, result.clone());
    result
}

pub(super) fn state_name(symbol: SymbolId, depth: usize) -> String {
    format!("s_{}@{depth}", symbol.0)
}
pub(super) fn action_name(depth: usize) -> String {
    format!("action@{depth}")
}
pub(super) fn stopped_name(depth: usize) -> String {
    format!("stopped@{depth}")
}
pub(super) fn parameter_name(symbol: SymbolId) -> String {
    format!("p_{}", symbol.0)
}
pub(super) fn enum_sort(owner: SymbolId) -> String {
    format!("Enum_{}", owner.0)
}
pub(super) fn enum_value(owner: SymbolId, variant: &str) -> String {
    format!("E_{}_{}", owner.0, smt_name(variant))
}
pub(super) fn record_sort(owner: SymbolId) -> String {
    format!("Record_{}", owner.0)
}
pub(super) fn record_constructor(owner: SymbolId, constructor: &str) -> String {
    format!("R_{}_{}", owner.0, smt_name(constructor))
}
pub(super) fn record_selector(owner: SymbolId, constructor: &str, field: &str) -> String {
    format!(
        "R_{}_{}_{}",
        owner.0,
        smt_name(constructor),
        smt_name(field)
    )
}
pub(super) fn tuple_sort(ty: &ValueType) -> String {
    format!("Tuple_{}", type_key(ty))
}
pub(super) fn tuple_constructor(ty: &ValueType) -> String {
    format!("T_{}", type_key(ty))
}
pub(super) fn tuple_selector(ty: &ValueType, position: usize) -> String {
    format!("T_{}_{}", type_key(ty), position)
}
pub(super) fn map_sort(key: &ValueType, value: &ValueType) -> String {
    format!("Map_{}_{}", type_key(key), type_key(value))
}
pub(super) fn map_constructor(key: &ValueType, value: &ValueType) -> String {
    format!("M_{}_{}", type_key(key), type_key(value))
}
pub(super) fn map_values_selector(key: &ValueType, value: &ValueType) -> String {
    format!("M_{}_{}_values", type_key(key), type_key(value))
}
pub(super) fn map_domain_selector(key: &ValueType, value: &ValueType) -> String {
    format!("M_{}_{}_domain", type_key(key), type_key(value))
}
pub(super) fn map_size_selector(key: &ValueType, value: &ValueType) -> String {
    format!("M_{}_{}_size", type_key(key), type_key(value))
}
pub(super) fn list_sort(element: &ValueType) -> String {
    format!("List_{}", type_key(element))
}
pub(super) fn list_constructor(element: &ValueType) -> String {
    format!("L_{}", type_key(element))
}
pub(super) fn list_values_selector(element: &ValueType) -> String {
    format!("L_{}_values", type_key(element))
}
pub(super) fn list_length_selector(element: &ValueType) -> String {
    format!("L_{}_length", type_key(element))
}
pub(super) fn type_key(ty: &ValueType) -> String {
    type_key_memo(ty, &mut std::collections::BTreeMap::new())
}

fn type_key_memo(
    ty: &ValueType,
    memo: &mut std::collections::BTreeMap<ValueType, String>,
) -> String {
    let key = ty.clone();
    if let Some(value) = memo.get(&key) {
        return value.clone();
    }
    let result = match ty {
        ValueType::Variable(value) => format!("V{value}"),
        ValueType::Int => "I".into(),
        ValueType::Bool => "B".into(),
        ValueType::String => "S".into(),
        ValueType::Enum(owner) => format!("E{}", owner.0),
        ValueType::Record(owner) => format!("R{}", owner.0),
        ValueType::Set(value) => format!("Set_{}", type_key_memo(value, memo)),
        ValueType::List(value) => format!("List_{}", type_key_memo(value, memo)),
        ValueType::Map(key, value) => format!(
            "Map_{}_{}",
            type_key_memo(key, memo),
            type_key_memo(value, memo)
        ),
        ValueType::Tuple(values) => format!(
            "T{}_{}",
            values.len(),
            values
                .iter()
                .map(|ty| type_key_memo(ty, memo))
                .collect::<Vec<_>>()
                .join("_")
        ),
        ValueType::Function(arguments, result) => format!(
            "Fn_{}_{}",
            arguments
                .iter()
                .map(|ty| type_key_memo(ty, memo))
                .collect::<Vec<_>>()
                .join("_"),
            type_key_memo(result, memo)
        ),
    };
    memo.insert(key, result.clone());
    result
}

pub(super) fn datatype_types(model: &core::Model) -> BTreeMap<String, ValueType> {
    fn collect_memo(
        ty: &ValueType,
        output: &mut BTreeMap<String, ValueType>,
        memo: &mut std::collections::BTreeMap<ValueType, ()>,
    ) {
        let key = ty.clone();
        if let Some(value) = memo.get(&key) {
            return *value;
        }
        (|| {
            if super::specialize::contains_variable(ty) {
                return;
            }
            match ty {
                ValueType::Tuple(values) => {
                    for value in values.iter() {
                        collect_memo(value, output, memo);
                    }
                    output.insert(tuple_sort(ty), ty.clone());
                }
                ValueType::Set(value) => collect_memo(value, output, memo),
                ValueType::List(value) => {
                    collect_memo(value, output, memo);
                    output.insert(list_sort(value), ty.clone());
                }
                ValueType::Map(key, value) => {
                    collect_memo(key, output, memo);
                    collect_memo(value, output, memo);
                    output.insert(map_sort(key, value), ty.clone());
                }
                _ => {}
            }
        })();
        memo.insert(key, ());
    }
    let mut output = BTreeMap::new();
    let mut memo = BTreeMap::new();
    for symbol in &model.symbols {
        if let Some(ty) = &symbol.ty {
            collect_memo(ty, &mut output, &mut memo);
        }
        if let Some(signature) = &symbol.signature {
            collect_memo(&signature.result, &mut output, &mut memo);
        }
    }
    for expression in &model.expressions {
        collect_memo(&expression.ty, &mut output, &mut memo);
    }
    for record in model.records.values() {
        for fields in record.constructors.values() {
            for (_, ty) in fields {
                collect_memo(ty, &mut output, &mut memo);
            }
        }
    }
    output
}
pub(super) fn datatype_dependencies(ty: &ValueType) -> BTreeSet<String> {
    datatype_dependencies_memo(ty, &mut std::collections::BTreeMap::new())
}

fn datatype_dependencies_memo(
    ty: &ValueType,
    memo: &mut std::collections::BTreeMap<ValueType, BTreeSet<String>>,
) -> BTreeSet<String> {
    let key = ty.clone();
    if let Some(value) = memo.get(&key) {
        return value.clone();
    }
    let result = match ty {
        ValueType::Enum(owner) => BTreeSet::from([enum_sort(*owner)]),
        ValueType::Record(owner) => BTreeSet::from([record_sort(*owner)]),
        ValueType::Tuple(_) => BTreeSet::from([tuple_sort(ty)]),
        ValueType::List(element) => {
            let mut dependencies = datatype_dependencies_memo(element, memo);
            dependencies.insert(list_sort(element));
            dependencies
        }
        ValueType::Map(key, value) => {
            let mut dependencies = datatype_dependencies_memo(key, memo);
            dependencies.extend(datatype_dependencies_memo(value, memo));
            dependencies.insert(map_sort(key, value));
            dependencies
        }
        ValueType::Set(element) => datatype_dependencies_memo(element, memo),
        ValueType::Variable(_)
        | ValueType::Int
        | ValueType::Bool
        | ValueType::String
        | ValueType::Function(..) => BTreeSet::new(),
    };
    memo.insert(key, result.clone());
    result
}
pub(super) fn datatype_dependencies_for(types: &[ValueType]) -> BTreeSet<String> {
    types.iter().flat_map(datatype_dependencies).collect()
}
pub(super) fn smt_name(value: &str) -> String {
    value
        .chars()
        .map(|character| {
            if character.is_ascii_alphanumeric() || character == '_' {
                character
            } else {
                '_'
            }
        })
        .collect()
}
