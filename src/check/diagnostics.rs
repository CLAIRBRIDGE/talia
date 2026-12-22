use super::*;

pub(super) fn join_or(values: &[&str]) -> String {
    match values {
        [] => "its constructors".into(),
        [one] => (*one).into(),
        [one, two] => format!("{one} or {two}"),
        _ => format!(
            "{}, or {}",
            values[..values.len() - 1].join(", "),
            values[values.len() - 1]
        ),
    }
}

pub(super) fn expression_label(expression: &Expr) -> String {
    match &expression.kind {
        ExprKind::Name(name) => name.clone(),
        _ => "this value".into(),
    }
}

pub(super) fn unprefixed_kinds(name: &str) -> Option<&'static [&'static str]> {
    match name {
        "range" | "div" | "mod" | "pow" | "abs" => Some(&["integer"]),
        "contains" | "is_empty" => Some(&["set", "list"]),
        "insert" => Some(&["set", "map"]),
        "union" | "intersect" | "difference" | "is_subset" | "subsets" => Some(&["set"]),
        "remove" => Some(&["set"]),
        "filter" => Some(&["set", "list"]),
        "map" => Some(&["set", "list", "option"]),
        "append" | "concat" | "first" | "rest" | "length" | "is_prefix" | "is_strict_prefix"
        | "remove_at" | "remove_all" | "to_set" | "index_of" | "rotate" | "rotations"
        | "lex_leq" => Some(&["list"]),
        "longest_common_prefix" | "permutations" | "bounded" | "from_keys" | "to_list" => {
            Some(&["set"])
        }
        "unwrap_or" | "has_value" => Some(&["option"]),
        "max" | "min" => Some(&["set", "list"]),
        "keys" => Some(&["map"]),
        "size" => Some(&["set", "map"]),
        _ => None,
    }
}

pub(super) fn kind_phrase(kinds: &[&str]) -> String {
    let phrase = |kind: &str| {
        format!(
            "{} {kind}",
            if matches!(kind, "integer" | "option") {
                "an"
            } else {
                "a"
            }
        )
    };
    match kinds {
        [one] => phrase(one),
        [one, two] => format!("{} or {}", phrase(one), phrase(two)),
        [one, two, three] => {
            format!("{}, {}, or {}", phrase(one), phrase(two), phrase(three))
        }
        _ => kinds.join(" or "),
    }
}

pub(super) fn unprefixed_builtin(name: &str, ty: &Type) -> Option<&'static str> {
    match (name, ty) {
        ("range", Type::Int) => Some("set.range"),
        ("div", Type::Int) => Some("int.div"),
        ("mod", Type::Int) => Some("int.mod"),
        ("pow", Type::Int) => Some("int.pow"),
        ("abs", Type::Int) => Some("int.abs"),
        ("contains", Type::Set(_)) => Some("set.contains"),
        ("contains", Type::List(_)) => Some("list.contains"),
        ("is_empty", Type::Set(_)) => Some("set.is_empty"),
        ("is_empty", Type::List(_)) => Some("list.is_empty"),
        ("insert", Type::Set(_)) => Some("set.insert"),
        ("insert", Type::Map(_, _)) => Some("map.insert"),
        ("union", Type::Set(_)) => Some("set.union"),
        ("intersect", Type::Set(_)) => Some("set.intersect"),
        ("difference", Type::Set(_)) => Some("set.difference"),
        ("remove", Type::Set(_)) => Some("set.remove"),
        ("is_subset", Type::Set(_)) => Some("set.is_subset"),
        ("filter", Type::Set(_)) => Some("set.filter"),
        ("filter", Type::List(_)) => Some("list.filter"),
        ("map", Type::Set(_)) => Some("set.map"),
        ("map", Type::List(_)) => Some("list.map"),
        ("map", Type::Parameterized(owner, _)) if owner == "Option" => Some("option.map"),
        ("subsets", Type::Set(_)) => Some("set.subsets"),
        ("size", Type::Set(_)) => Some("set.size"),
        ("size", Type::Map(_, _)) => Some("map.size"),
        ("append", Type::List(_)) => Some("list.append"),
        ("concat", Type::List(_)) => Some("list.concat"),
        ("first", Type::List(_)) => Some("list.first"),
        ("rest", Type::List(_)) => Some("list.rest"),
        ("length", Type::List(_)) => Some("list.length"),
        ("is_prefix", Type::List(_)) => Some("list.is_prefix"),
        ("is_strict_prefix", Type::List(_)) => Some("list.is_strict_prefix"),
        ("remove_at", Type::List(_)) => Some("list.remove_at"),
        ("remove_all", Type::List(_)) => Some("list.remove_all"),
        ("longest_common_prefix", Type::Set(_)) => Some("list.longest_common_prefix"),
        ("to_set", Type::List(_)) => Some("list.to_set"),
        ("index_of", Type::List(_)) => Some("list.index_of"),
        ("rotate", Type::List(_)) => Some("list.rotate"),
        ("rotations", Type::List(_)) => Some("list.rotations"),
        ("lex_leq", Type::List(_)) => Some("list.lex_leq"),
        ("permutations", Type::Set(_)) => Some("list.permutations"),
        ("bounded", Type::Set(_)) => Some("list.bounded"),
        ("from_keys", Type::Set(_)) => Some("map.from_keys"),
        ("to_list", Type::Set(_)) => Some("set.to_list"),
        ("unwrap_or", Type::Parameterized(owner, _)) if owner == "Option" => {
            Some("option.unwrap_or")
        }
        ("has_value", Type::Parameterized(owner, _)) if owner == "Option" => {
            Some("option.has_value")
        }
        ("max", Type::Set(_)) => Some("set.max"),
        ("max", Type::List(_)) => Some("list.max"),
        ("min", Type::Set(_)) => Some("set.min"),
        ("min", Type::List(_)) => Some("list.min"),
        ("keys", Type::Map(_, _)) => Some("map.keys"),
        _ => None,
    }
}

pub(super) fn wrong_selector_message(name: &str, selector: &str, actual: &str) -> String {
    let mut message = format!(
        "{name} needs {}; {selector} is {actual}",
        kind_phrase(unprefixed_kinds(name).unwrap())
    );
    if name == "size" && actual.starts_with("List(") {
        message.push_str("; use length(list) or .size");
    }
    message
}

pub(crate) fn namespace_builtin(name: &str) -> bool {
    name.contains('.') && (builtin_arity(name).is_some() || matches!(name, "set.of" | "list.of"))
}

pub(crate) fn bare_builtin_call(name: &str) -> bool {
    unprefixed_kinds(name).is_some() || matches!(name, "min" | "max" | "all" | "any")
}

pub(super) fn builtin_arity(name: &str) -> Option<usize> {
    match name {
        "all"
        | "any"
        | "set.range"
        | "int.div"
        | "int.mod"
        | "int.pow"
        | "min"
        | "max"
        | "set.contains"
        | "set.insert"
        | "set.union"
        | "set.intersect"
        | "set.difference"
        | "set.remove"
        | "set.is_subset"
        | "set.filter"
        | "set.map"
        | "map.from_keys"
        | "map.sum_on"
        | "list.append"
        | "list.concat"
        | "list.contains"
        | "list.filter"
        | "list.map"
        | "list.is_prefix"
        | "list.is_strict_prefix"
        | "list.remove_at"
        | "list.remove_all"
        | "list.index_of"
        | "list.rotate"
        | "list.lex_leq"
        | "list.bounded" => Some(2),
        "map.insert" => Some(3),
        "int.abs"
        | "map.keys"
        | "map.size"
        | "set.is_empty"
        | "set.size"
        | "set.subsets"
        | "set.pick"
        | "list.first"
        | "list.rest"
        | "list.length"
        | "list.is_empty"
        | "list.longest_common_prefix"
        | "list.to_set"
        | "list.rotations"
        | "list.permutations"
        | "set.to_list"
        | "set.max"
        | "set.min"
        | "list.max"
        | "list.min"
        | "option.has_value" => Some(1),
        "option.unwrap_or" | "option.map" => Some(2),
        "set.empty" | "list.empty" => Some(0),
        "set.of" | "list.of" => None,
        _ => None,
    }
}

pub(super) fn unknown_name(kind: &str, name: &str, valid: &BTreeSet<&str>) -> String {
    let suggestion = valid
        .iter()
        .map(|candidate| (edit_distance(name, candidate), *candidate))
        .min_by_key(|(distance, candidate)| (*distance, *candidate))
        .filter(|(distance, _)| *distance <= 2.max(name.chars().count() / 3));
    suggestion.map_or_else(
        || format!("unknown {kind} {name}"),
        |(_, candidate)| format!("unknown {kind} {name}; did you mean {candidate}?"),
    )
}

pub(super) fn edit_distance(left: &str, right: &str) -> usize {
    let right = right.chars().collect::<Vec<_>>();
    let mut previous = (0..=right.len()).collect::<Vec<_>>();
    for (left_index, left_character) in left.chars().enumerate() {
        let mut current = vec![left_index + 1];
        for (right_index, right_character) in right.iter().enumerate() {
            current.push(
                (current[right_index] + 1)
                    .min(previous[right_index + 1] + 1)
                    .min(previous[right_index] + usize::from(left_character != *right_character)),
            );
        }
        previous = current;
    }
    previous[right.len()]
}
