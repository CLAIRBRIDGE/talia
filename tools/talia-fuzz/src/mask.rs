use crate::generated::harness::normalize;

pub const DOCUMENTED: &[(&str, &str)] = &[
    (
        "the inductive check is not available on Apalache for this type",
        "docs/learn/symbolic-checking.mdx, Inductive invariants",
    ),
    (
        "temporal properties are not checked by the Apalache engine",
        "docs/reference/cli.md",
    ),
    (
        "returned unknown",
        "docs/reference/known-limits.md, Z3 unknown gives ToolError",
    ),
    (
        "a declared value cannot have a recursive type",
        "docs/reference/functions-and-types.md, records that contain themselves",
    ),
    (
        "cannot infer complete record field types",
        "docs/reference/functions-and-types.md, a state of a type that contains itself",
    ),
    (
        "a record that contains itself has none",
        "docs/reference/functions-and-types.md, records that contain themselves",
    ),
    (
        "not supported on the Apalache engine",
        "docs/reference/functions-and-types.md and known-limits.md",
    ),
    (
        "not supported on the symbolic engine",
        "docs/reference/functions-and-types.md and known-limits.md",
    ),
];

pub fn documented(cause: &str) -> Option<&'static str> {
    DOCUMENTED
        .iter()
        .find(|(text, _)| cause.contains(text))
        .map(|(_, page)| *page)
}

fn is_name_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

const GENERATED_INFIXES: &[&str] = &["RefinementRange"];

pub const LANGUAGE_WORDS: &[&str] = &[
    "abs",
    "action",
    "all",
    "allow",
    "always",
    "and",
    "any",
    "append",
    "as",
    "assert",
    "Bool",
    "case",
    "check",
    "choose",
    "const",
    "constraint",
    "contains",
    "Deadlock",
    "decreases",
    "else",
    "enum",
    "env",
    "eventually",
    "expect",
    "fair",
    "False",
    "first",
    "fn",
    "for",
    "get",
    "Holds",
    "if",
    "in",
    "init",
    "insert",
    "inst",
    "Int",
    "invariant",
    "is_empty",
    "keys",
    "leads_to",
    "length",
    "let",
    "List",
    "list",
    "Map",
    "map",
    "maps",
    "max",
    "min",
    "next",
    "None",
    "not",
    "notin",
    "option",
    "or",
    "param",
    "pick",
    "pub",
    "reach",
    "record",
    "refines",
    "remove",
    "require",
    "requires",
    "rest",
    "run",
    "scenario",
    "Set",
    "set",
    "size",
    "Some",
    "spec",
    "state",
    "step",
    "strong",
    "subsets",
    "symmetric",
    "talia",
    "temporal",
    "then",
    "to_list",
    "True",
    "type",
    "unchanged",
    "unreachable",
    "update",
    "use",
    "values",
    "view",
    "weak",
    "when",
    "with",
];

pub fn names_of(files: &[(String, String)]) -> Vec<String> {
    let mut names = std::collections::BTreeSet::new();
    for (path, text) in files {
        names.insert(path.trim_end_matches(".tal").to_string());
        for word in text.split(|c: char| !is_name_char(c)) {
            let starts_as_name = word.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_');
            if starts_as_name && !LANGUAGE_WORDS.contains(&word) {
                names.insert(word.to_string());
            }
        }
    }
    names.into_iter().collect()
}

pub fn mask(message: &str, names: &[String]) -> String {
    let mut sorted: Vec<&String> = names.iter().collect();
    sorted.sort_by_key(|n| std::cmp::Reverse(n.len()));
    let mask_word = |word: &str| -> String {
        if let Some(infix) = GENERATED_INFIXES
            .iter()
            .find(|infix| word.contains(**infix))
        {
            return format!("X{infix}X");
        }
        let parts: Vec<String> = word
            .split("__")
            .map(|part| {
                if sorted.iter().any(|n| n.eq_ignore_ascii_case(part)) {
                    return "X".to_string();
                }
                for name in &sorted {
                    if let Some(front) = part.strip_suffix(name.as_str())
                        && front.ends_with('_')
                    {
                        return format!("{front}X");
                    }
                    let head = part.get(..name.len()).unwrap_or("");
                    let rest = &part[head.len()..];
                    if head.eq_ignore_ascii_case(name)
                        && rest.starts_with(|c: char| c.is_ascii_uppercase())
                    {
                        return format!("X{rest}");
                    }
                }
                part.to_string()
            })
            .collect();
        parts.join("__")
    };
    let mut out = String::new();
    let mut word = String::new();
    for c in message.chars() {
        if is_name_char(c) {
            word.push(c);
        } else {
            out.push_str(&mask_word(&word));
            word.clear();
            out.push(c);
        }
    }
    out.push_str(&mask_word(&word));
    let mut text = normalize(&out);
    for (long, short) in [("X.X", "X"), ("X[N]", "X"), ("X, X", "X"), ("X X", "X")] {
        while text.contains(long) {
            text = text.replace(long, short);
        }
    }
    text
}

pub fn hidden_name(message: &str, files: &[(String, String)]) -> Option<String> {
    let known = |word: &str| files.iter().any(|(_, text)| text.contains(word));
    message
        .split(|c: char| !(is_name_char(c) || c == '.'))
        .map(|word| word.trim_matches('.'))
        .filter(|word| !word.ends_with(".tal"))
        .flat_map(|word| word.split('.'))
        .find(|word| {
            let programmatic = word.contains('_')
                || word.chars().skip(1).any(|c| c.is_ascii_uppercase())
                    && word.chars().any(|c| c.is_ascii_lowercase());
            programmatic && !known(word)
        })
        .map(str::to_string)
}
