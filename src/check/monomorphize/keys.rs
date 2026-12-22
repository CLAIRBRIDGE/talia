use super::*;

pub(super) fn constructor_prefix(name: &str) -> String {
    let mut characters = name.chars();
    let Some(first) = characters.next() else {
        return String::new();
    };
    first.to_ascii_uppercase().to_string() + characters.as_str()
}

pub(super) fn substituted_type_key(
    ty: Ty,
    substitutions: &BTreeMap<String, Ty>,
    types: &Types,
) -> String {
    render_key(ty, Some(substitutions), types)
}
pub(super) fn type_key(ty: Ty, types: &Types) -> String {
    render_key(ty, None, types)
}

fn render_key(ty: Ty, substitutions: Option<&BTreeMap<String, Ty>>, types: &Types) -> String {
    use std::fmt::Write;
    enum Part {
        Type(Ty),
        Close,
    }
    let mut stack = vec![Part::Type(ty)];
    let mut output = String::new();
    while let Some(part) = stack.pop() {
        let Part::Type(ty) = part else {
            output.push(']');
            continue;
        };
        if ty == usize::MAX {
            output.push('[');
            continue;
        }
        let ty = types.root(ty);
        let children: Vec<Ty> = match types.get(ty) {
            Type::Var => {
                write!(output, "V{ty}").unwrap();
                continue;
            }
            Type::Generic(name) => {
                if let Some(ty) = substitutions.and_then(|s| s.get(name)) {
                    stack.push(Part::Type(*ty));
                    continue;
                }
                write!(output, "G{}:{name}", name.len()).unwrap();
                continue;
            }
            Type::Int => {
                output.push('I');
                continue;
            }
            Type::Bool => {
                output.push('B');
                continue;
            }
            Type::String => {
                output.push('S');
                continue;
            }
            Type::Enum(name) => {
                write!(output, "E{}:{name}", name.len()).unwrap();
                continue;
            }
            Type::Record(name) => {
                write!(output, "R{}:{name}", name.len()).unwrap();
                continue;
            }
            Type::Set(value) => {
                output.push_str("Set1");
                vec![*value]
            }
            Type::List(value) => {
                output.push_str("List1");
                vec![*value]
            }
            Type::Map(key, value) => {
                output.push_str("Map2");
                vec![*key, *value]
            }
            Type::Tuple(values) => {
                write!(output, "Tuple{}", values.len()).unwrap();
                values.clone()
            }
            Type::Function(arguments, result) => {
                write!(output, "Fn{}", arguments.len()).unwrap();
                arguments.iter().copied().chain([*result]).collect()
            }
            Type::Parameterized(name, arguments) => {
                write!(output, "P{}:{name}:{}", name.len(), arguments.len()).unwrap();
                arguments.clone()
            }
            Type::Link(_) => unreachable!(),
        };
        for child in children.into_iter().rev() {
            stack.push(Part::Close);
            stack.push(Part::Type(child));
            stack.push(Part::Type(usize::MAX));
        }
    }
    output
}

pub(super) fn written_type(ty: Ty, checked: &Checked) -> String {
    match checked.types.get(ty) {
        Type::Enum(name) | Type::Record(name) => checked.names.display(name).into(),
        Type::Parameterized(name, arguments) => format!(
            "{}({})",
            checked.names.display(name),
            arguments
                .iter()
                .map(|argument| written_type(*argument, checked))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Type::Set(value) => format!("Set({})", written_type(*value, checked)),
        Type::List(value) => format!("List({})", written_type(*value, checked)),
        Type::Map(key, value) => format!(
            "Map({}, {})",
            written_type(*key, checked),
            written_type(*value, checked)
        ),
        Type::Tuple(values) => format!(
            "({})",
            values
                .iter()
                .map(|value| written_type(*value, checked))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        _ => checked.types.show(ty),
    }
}

pub(super) fn syntax_key(
    syntax: &TypeSyntax,
    checked: &Checked,
    generic: &BTreeMap<String, Decl>,
) -> String {
    let arguments = syntax
        .args
        .iter()
        .map(|argument| syntax_key(argument, checked, generic))
        .collect::<Vec<_>>();
    match syntax.name.as_str() {
        "Int" => "I".into(),
        "Bool" => "B".into(),
        "String" => "S".into(),
        "Set" => format!("Set1[{}]", arguments[0]),
        "List" => format!("List1[{}]", arguments[0]),
        "Map" => format!("Map2[{}][{}]", arguments[0], arguments[1]),
        "$Tuple" => format!(
            "Tuple{}{}",
            arguments.len(),
            arguments
                .iter()
                .map(|argument| format!("[{argument}]"))
                .collect::<String>()
        ),
        name if generic.contains_key(name) => format!(
            "P{}:{name}:{}{}",
            name.len(),
            arguments.len(),
            arguments
                .iter()
                .map(|argument| format!("[{argument}]"))
                .collect::<String>()
        ),
        name if checked.enums.contains_key(name) => format!("E{}:{name}", name.len()),
        name if checked.records.contains_key(name) => format!("R{}:{name}", name.len()),
        name => format!("G{}:{name}", name.len()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn cost_nested_type_key_keeps_exact_delimiters() {
        let mut types = Types::default();
        let mut ty = types.add(Type::Int);
        for _ in 0..20_000 {
            ty = types.add(Type::List(ty));
        }
        assert_eq!(
            type_key(ty, &types),
            format!("{}I{}", "List1[".repeat(20_000), "]".repeat(20_000))
        );
    }
}
