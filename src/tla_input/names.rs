use crate::check::{to_pascal_case, to_snake_case};
use std::collections::HashSet;

const RESERVED: &[&str] = &[
    "action",
    "always",
    "assume",
    "assert",
    "case",
    "choose",
    "const",
    "derived",
    "decreases",
    "env",
    "eventually",
    "fair",
    "fn",
    "for",
    "use",
    "as",
    "pub",
    "if",
    "in",
    "init",
    "inst",
    "invariant",
    "let",
    "notin",
    "else",
    "next",
    "param",
    "reach",
    "refines",
    "require",
    "requires",
    "scenario",
    "spec",
    "state",
    "step",
    "symmetric",
    "temporal",
    "type",
    "update",
    "when",
    "all",
    "any",
    "pick",
    "enabled",
    "process",
    "tracks",
    "start",
    "expect",
    "allow",
    "strong",
    "on",
    "run",
    "constraint",
    "view",
    "check",
    "maps",
    "union",
    "intersect",
    "subseteq",
    "minus",
    "div",
    "mod",
    "min",
    "max",
    "abs",
    "pow",
    "range",
    "length",
    "size",
    "keys",
    "contains",
    "insert",
    "remove",
    "filter",
    "map",
    "set",
    "list",
    "int",
    "option",
    "first",
    "rest",
    "append",
    "concat",
    "subsets",
    "main",
    "unreachable",
];

const RESERVED_TYPES: &[&str] = &[
    "Int", "Bool", "String", "Set", "Map", "List", "Option", "Some", "None", "True", "False", "Nat",
];

#[derive(Default)]
pub struct Names {
    used: HashSet<String>,
    issued: HashSet<String>,
    types: HashSet<String>,
}

fn spelled(tla: &str) -> String {
    if tla
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '!')
    {
        return tla.replace('!', "_");
    }
    let mut words = vec!["op".to_string()];
    for c in tla.chars() {
        let word = match c {
            '\\' => continue,
            c if c.is_ascii_alphanumeric() => {
                if let Some(last) = words.last_mut().filter(|word| *word != "op")
                    && last.chars().all(|c| c.is_ascii_alphanumeric())
                    && !SYMBOLS.contains(&last.as_str())
                {
                    last.push(c);
                    continue;
                }
                c.to_string()
            }
            '+' => "plus".into(),
            '-' => "minus".into(),
            '*' => "star".into(),
            '/' => "slash".into(),
            '%' => "percent".into(),
            '&' => "and".into(),
            '|' => "bar".into(),
            '^' => "hat".into(),
            '<' => "lt".into(),
            '>' => "gt".into(),
            '=' => "eq".into(),
            '.' => "dot".into(),
            ':' => "colon".into(),
            '~' => "tilde".into(),
            '#' => "hash".into(),
            '$' => "dollar".into(),
            '@' => "at".into(),
            '!' => "bang".into(),
            '?' => "query".into(),
            _ => continue,
        };
        words.push(word);
    }
    words.join("_")
}

const SYMBOLS: &[&str] = &[
    "plus", "minus", "star", "slash", "percent", "and", "bar", "hat", "lt", "gt", "eq", "dot",
    "colon", "tilde", "hash", "dollar", "at", "bang", "query",
];

pub fn snake(tla: &str) -> String {
    if tla == super::types::SHAPE {
        return "record_shape".into();
    }
    let mut name = to_snake_case(&spelled(tla));
    while name.contains("__") {
        name = name.replace("__", "_");
    }
    if !name.starts_with(|c: char| c.is_ascii_lowercase()) {
        name = format!("n{name}");
    }
    if RESERVED.contains(&name.as_str()) {
        name = if name.ends_with('_') {
            format!("{name}x")
        } else {
            format!("{name}_")
        };
    }
    name
}

pub fn pascal(tla: &str) -> String {
    let mut name = to_pascal_case(tla);
    if !name.starts_with(|c: char| c.is_ascii_uppercase()) {
        name = format!("V{name}");
    }
    if RESERVED_TYPES.contains(&name.as_str()) {
        name.push_str("Value");
    }
    name
}

impl Names {
    pub fn value(&mut self, tla: &str, scope: &[String]) -> String {
        let base = snake(tla);
        let mut name = base.clone();
        let mut counter = 1;
        while self.used.contains(&name) || scope.contains(&name) || self.issued.contains(&name) {
            counter += 1;
            let separator = if base.ends_with('_') { "" } else { "_" };
            name = format!("{base}{separator}{counter}");
        }
        self.issued.insert(name.clone());
        name
    }

    pub fn global(&mut self, tla: &str) -> String {
        let name = self.value(tla, &[]);
        self.used.insert(name.clone());
        name
    }

    pub fn type_name(&mut self, base: &str) -> String {
        let base = pascal(base);
        let mut name = base.clone();
        let mut counter = 1;
        while self.types.contains(&name) {
            counter += 1;
            name = format!("{base}{counter}");
        }
        self.types.insert(name.clone());
        name
    }

    pub fn constructor(&mut self, name: &str) -> bool {
        self.types.insert(name.to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn talia_words_and_collisions() {
        let mut names = Names::default();
        assert_eq!(names.global("Next"), "next_");
        assert_eq!(names.global("DNA"), "dna");
        assert_eq!(names.global("dna"), "dna_2");
        assert_eq!(names.global("TypeOK"), "type_ok");
        assert_eq!(names.global("unreachable"), "unreachable_");
        assert_eq!(names.value("dna", &["dna_3".into()]), "dna_4");
        assert_eq!(pascal("p1"), "P1");
        assert_eq!(pascal("None"), "NoneValue");
    }
}
