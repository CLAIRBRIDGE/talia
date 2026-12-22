use super::*;

pub(super) fn parameterized_keys(ty: Ty, types: &Types) -> BTreeSet<String> {
    fn visit(ty: Ty, types: &Types, output: &mut BTreeSet<String>, seen: &mut BTreeSet<Ty>) {
        if !seen.insert(types.root(ty)) {
            return;
        }
        match types.get(ty) {
            Type::Parameterized(_, arguments) => {
                output.insert(type_key(ty, types));
                for argument in arguments {
                    visit(*argument, types, output, seen);
                }
            }
            Type::Set(value) | Type::List(value) => visit(*value, types, output, seen),
            Type::Map(key, value) => {
                visit(*key, types, output, seen);
                visit(*value, types, output, seen);
            }
            Type::Tuple(values) => {
                for value in values {
                    visit(*value, types, output, seen);
                }
            }
            Type::Function(arguments, result) => {
                for argument in arguments {
                    visit(*argument, types, output, seen);
                }
                visit(*result, types, output, seen);
            }
            _ => {}
        }
    }
    let mut output = BTreeSet::new();
    visit(ty, types, &mut output, &mut BTreeSet::new());
    output
}

pub(super) fn contains_parameterized(ty: Ty, types: &Types) -> bool {
    types.any_node(ty, |_, node| matches!(node, Type::Parameterized(..)))
}

pub(super) fn function_instance(scheme: Ty, actual: Ty, types: &Types) -> bool {
    function_substitutions(scheme, actual, types).is_some()
}

pub(super) fn function_substitutions(
    scheme: Ty,
    actual: Ty,
    types: &Types,
) -> Option<BTreeMap<String, Ty>> {
    fn fits(scheme: Ty, actual: Ty, types: &Types, variables: &mut BTreeMap<String, Ty>) -> bool {
        match (types.get(scheme), types.get(actual)) {
            (Type::Generic(name), _) => {
                variables
                    .get(name)
                    .is_none_or(|previous| type_key(*previous, types) == type_key(actual, types))
                    && {
                        variables.entry(name.clone()).or_insert(actual);
                        true
                    }
            }
            (Type::Int, Type::Int) | (Type::Bool, Type::Bool) | (Type::String, Type::String) => {
                true
            }
            (Type::Enum(left), Type::Enum(right)) | (Type::Record(left), Type::Record(right)) => {
                left == right
            }
            (Type::Set(left), Type::Set(right)) | (Type::List(left), Type::List(right)) => {
                fits(*left, *right, types, variables)
            }
            (Type::Map(left_key, left_value), Type::Map(right_key, right_value)) => {
                fits(*left_key, *right_key, types, variables)
                    && fits(*left_value, *right_value, types, variables)
            }
            (Type::Tuple(left), Type::Tuple(right)) if left.len() == right.len() => left
                .iter()
                .zip(right)
                .all(|(left, right)| fits(*left, *right, types, variables)),
            (Type::Function(left_args, left_result), Type::Function(right_args, right_result))
                if left_args.len() == right_args.len() =>
            {
                left_args
                    .iter()
                    .zip(right_args)
                    .all(|(left, right)| fits(*left, *right, types, variables))
                    && fits(*left_result, *right_result, types, variables)
            }
            (Type::Parameterized(left_name, left), Type::Parameterized(right_name, right))
                if left_name == right_name && left.len() == right.len() =>
            {
                left.iter()
                    .zip(right)
                    .all(|(left, right)| fits(*left, *right, types, variables))
            }
            _ => false,
        }
    }
    let mut variables = BTreeMap::new();
    fits(scheme, actual, types, &mut variables).then_some(variables)
}

pub(super) fn instantiate_type(
    ty: Ty,
    substitutions: &BTreeMap<String, Ty>,
    types: &mut Types,
) -> Ty {
    types.substitute(ty, substitutions)
}
